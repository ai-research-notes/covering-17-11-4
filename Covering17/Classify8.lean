module

public import Covering17.Spec8
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-
The local degree-eight classification.

A counterexample has a lexicographically greatest representative under permutations
of rows and columns. Its 16 columns are descending three-element masks. The
prefix search tracks all masks still compatible with the earlier triples, and
adjacent rows tied throughout the prefix must remain in order when they separate.

For a subset S of rows, the remaining columns have to meet S a total of
6 * |S| minus the prefix contribution. If every available mask below a threshold
meets S at most u times and that bound is too low, the next column cannot be
below that threshold. This includes complete cuts at threshold 256.

The final section checks the search in small pieces. Each piece can only invoke
already proved closed subtrees. All bit tables and proof traces are checked against
their semantic specifications in the kernel.
-/

/- Bit masks and their inverse on the eight selected rows. -/
namespace Link8
abbrev Row := Fin 8
def decode (m : Nat) : Finset Row := Finset.univ.filter fun i => m.testBit i.val
def encode (s : Finset Row) : Nat := ∑ i ∈ s, 2^i.val
def wt (m : Nat) : Nat := (decode m).card
def relabel (p : Equiv.Perm Row) (m : Nat) : Nat :=
  encode ((decode m).map p.toEmbedding)
def readTable (l : List Nat) : A :=
  fun i => decode (l[i.val]?.getD 0)
def Concl (a : A) : Prop :=
  ∃ (k : Fin 3) (p : Equiv.Perm Col) (q : Equiv.Perm (Fin 8)),
    ∀ i, (a (p i)).map q.toEmbedding = model k i
def Best (l : List Nat) : Prop :=
  ∀ z, l.Perm z → ∀ p : Equiv.Perm Row, ¬ List.Lex (· < ·) l (z.map (relabel p))
def Aligned (l : List Nat) : Prop :=
  ∀ (xs : List Nat) (m : Nat) (ys : List Nat), l = xs ++ m :: ys →
    ∀ i : Nat, i < 7 →
    (∀ n ∈ xs, n.testBit i = n.testBit (i+1)) →
    m.testBit i = true → m.testBit (i+1) = true
structure Candidate (l : List Nat) : Prop where
  len : l.length = 16
  bound : ∀ n ∈ l, n < 256
  cap : ∀ n ∈ l, wt n = 3
  rows : ∀ i : Nat, i < 8 → l.countP (fun n => n.testBit i) = 6
  three : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ||| b ||| c ≠ 255
  order : l.Pairwise (· ≥ ·)
  aligned : Aligned l
  best : Best l
  bad : ¬ Concl (readTable l)

@[simp] theorem mem_decode {i : Row} {m : Nat} :
    i ∈ decode m ↔ m.testBit i.val = true := by
  simp [decode]

private theorem bitsOfEncode (s : Finset Row) :
    (encode s).bitIndices = (s.map Fin.valEmbedding).sort (· ≤ ·) := by
  let t := s.map Fin.valEmbedding
  have hs : encode s = ((t.sort (· ≤ ·)).map (fun i : Nat => 2^i)).sum := by
    rw [← List.sum_toFinset _ (Finset.sortedLT_sort t).nodup]
    have ht : (t.sort (· ≤ ·)).toFinset = t := by ext; simp
    rw [ht]
    unfold t
    rw [Finset.sum_map]
    rfl
  rw [hs]
  exact Nat.bitIndices_sum_map_two_pow (Finset.sortedLT_sort t)

theorem testBit_encode (s : Finset Row) (i : Row) :
    (encode s).testBit i.val = true ↔ i ∈ s := by
  rw [← Nat.mem_bitIndices, bitsOfEncode, Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    exact (Fin.ext he : a = i) ▸ ha
  · exact fun hi => ⟨i,hi,rfl⟩

theorem encode_lt (s : Finset Row) : encode s < 256 := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
    (n := 8) (x := encode s) (Nat.le_of_not_lt hn)
  rw [← Nat.mem_bitIndices, bitsOfEncode, Finset.mem_sort, Finset.mem_map] at hi'
  obtain ⟨j, _, rfl⟩ := hi'
  exact Nat.not_le_of_gt j.isLt hi

@[simp] theorem decode_encode (s : Finset Row) : decode (encode s) = s := by
  ext i
  rw [mem_decode, testBit_encode]

theorem encode_decode {m : Nat} (h : m < 256) : encode (decode m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [Bool.eq_iff_iff]
    exact (testBit_encode _ ⟨i, hi⟩).trans mem_decode
  · have hp : 256 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (i:=8) (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encode_lt _) hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h hp)]

@[simp] theorem relabel_wt (p : Equiv.Perm Row) (m : Nat) : wt (relabel p m) = wt m := by
  simp [wt, relabel]

end Link8

/- Reindexing the 16 columns by any permutation and the rows by any bijection preserves counterexamples. -/
namespace Link8.Normalize

def move (a : A) (p : Equiv.Perm Row) (q : Equiv.Perm Col) : A :=
  fun i => (a (q i)).map p.toEmbedding

@[simp] theorem card_move (a : A) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (i : Col) :
    (move a p q i).card = (a (q i)).card := Finset.card_map _

theorem good_move (a : A) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (h : Good a) :
    Good (move a p q) := by
  constructor
  · intro i
    rw [card_move]
    exact h.wt _
  · intro j
    rw [← h.rows (p.symm j)]
    apply Finset.card_bij' (fun i _ => q i) (fun i _ => q.symm i)
    all_goals simp [move, Finset.mem_map_equiv]
  · intro i j k he
    apply h.three (q i) (q j) (q k)
    apply Finset.map_injective p.toEmbedding
    rw [Finset.map_union, Finset.map_union, Finset.map_univ_equiv]
    exact he

theorem concl_move (a : A) (p : Equiv.Perm Row) (q : Equiv.Perm Col)
    (h : Concl (move a p q)) : Concl a := by
  obtain ⟨k, f, g, eq⟩ := h
  refine ⟨k, f.trans q, p.trans g, ?_⟩
  intro i
  have hi := eq i
  unfold move at hi
  rw [Finset.map_map] at hi
  exact hi

def masks (a : A) : List Nat := List.ofFn (fun i => encode (a i))

private theorem reorder {f : Col → Nat} {l : List Nat} (h : (List.ofFn f).Perm l) :
    ∃ q : Equiv.Perm Col, l = List.ofFn (fun i => f (q i)) := by
  have hh : ∃ u : List Col, l = u.map f ∧ u.Perm (List.finRange 16) := by
    have ht := congrFun (congrFun (List.eq_map_comp_perm f) l) (List.finRange 16)
    rw [List.ofFn_eq_map] at h
    exact Eq.mpr ht h.symm
  obtain ⟨u, rfl, hu⟩ := hh
  have hn : u.Nodup := hu.nodup_iff.mpr (List.nodup_finRange 16)
  have hl : u.length = 16 := by simpa using hu.length_eq
  let g : Col → Col := fun i => u.get (Fin.cast hl.symm i)
  have hg : List.ofFn g = u := (List.ofFn_congr hl u.get).symm.trans (List.ofFn_get _)
  have hgi : Function.Injective g := List.nodup_ofFn.mp (hg.symm ▸ hn)
  have hgb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,rfl⟩
  refine ⟨Equiv.ofBijective g hgb, ?_⟩
  exact (congrArg (List.map f) hg.symm).trans List.map_ofFn

theorem masks_move (a : A) (p : Equiv.Perm Row) {l : List Nat}
    (h : (masks a).Perm l) : ∃ q : Equiv.Perm Col, masks (move a p q) = l.map (relabel p) := by
  obtain ⟨q,rfl⟩ := reorder h
  refine ⟨q, ?_⟩
  simp only [masks, move,List.map_ofFn,Function.comp_def,relabel,decode_encode]

end Link8.Normalize

/- Take the lexicographically greatest counterexample, with arbitrary row and column permutations. -/
namespace Link8.Normalize

private theorem maximise {α : Type} [Fintype α] (P : α → Prop)
    (f : α → List Nat) (x : α) (h : P x) : ∃ y, P y ∧ ∀ z, P z → f z ≤ f y := by
  classical
  let s := Finset.univ.filter P
  have hn : s.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image s f hn
  exact ⟨y,(Finset.mem_filter.mp hy).2,fun z hz => hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩

theorem maximal_exists (a : A) (ha : Good a) (hb : ¬ Concl a) :
    ∃ b : A, Good b ∧ ¬ Concl b ∧ Best (masks b) := by
  obtain ⟨b,⟨hg,hc⟩,maxb⟩ := maximise (fun t => Good t ∧ ¬ Concl t)
    (fun t => masks t) a ⟨ha,hb⟩
  refine ⟨b,hg,hc,?_⟩
  intro z hz p
  obtain ⟨q,he⟩ := masks_move b p hz
  rw [← he]
  exact not_lt_of_ge (maxb _ ⟨good_move b p q hg, hc ∘ concl_move b p q⟩)

private theorem descending {l : List Nat}
    (h : ∀ z, l.Perm z → ¬ List.Lex (· < ·) l z) : l.Pairwise (· ≥ ·) := by
  induction l with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro y hy
      obtain ⟨u,v,rfl⟩ := List.append_of_mem hy
      have hp : (x :: (u ++ y :: v)).Perm (y :: x :: (u ++ v)) :=
        ((List.perm_middle (a := y) (l₁ := u) (l₂ := v)).cons x).trans (List.Perm.swap y x _)
      exact Nat.le_of_not_lt (fun hl => h _ hp (.rel hl))
    · apply ih
      intro z hz hle
      exact h _ (hz.cons x) (.cons hle)

theorem Best.sorted {l : List Nat} (h : Best l) (hb : ∀ n ∈ l, n < 256) :
    l.Pairwise (· ≥ ·) := by
  apply descending
  intro z hz
  have eq : z.map (relabel (Equiv.refl Row)) = z := by
    suffices z.map (relabel (Equiv.refl Row)) = z.map id by simpa using this
    apply List.map_congr_left
    intro m hm
    simp only [relabel,Equiv.refl_toEmbedding,Finset.map_refl,id]
    exact encode_decode (hb _ (hz.mem_iff.mpr hm))
  simpa only [eq] using h z hz (Equiv.refl Row)

private theorem swapSame {a b : Row} {n : Nat} (hn : n < 256)
    (he : n.testBit a.val = n.testBit b.val) :
    relabel (Equiv.swap a b) n = n := by
  have hh : (decode n).map (Equiv.swap a b).toEmbedding = decode n := by
    ext i
    rw [Finset.mem_map_equiv]
    change Equiv.swap a b i ∈ decode n ↔ i ∈ decode n
    by_cases ia : i = a
    · rw [ia, Equiv.swap_apply_left, mem_decode, mem_decode, he]
    by_cases ib : i = b
    · rw [ib, Equiv.swap_apply_right, mem_decode, mem_decode, he]
    rw [Equiv.swap_apply_of_ne_of_ne ia ib]
  rw [relabel, hh, encode_decode hn]

private theorem swapBetter {a b : Row} {n : Nat} (hn : n < 256) (hab : a.val < b.val)
    (ha : n.testBit a.val = true) (hb : n.testBit b.val ≠ true) :
    n < relabel (Equiv.swap a b) n := by
  have hma : a ∈ decode n := mem_decode.mpr ha
  have hmb : b ∉ decode n := fun h => hb (mem_decode.mp h)
  calc
    n = encode (decode n) := (encode_decode hn).symm
    _ < relabel (Equiv.swap a b) n := by
      unfold relabel encode
      rw [Finset.sum_map, ← Finset.insert_erase hma,
          Finset.sum_insert (Finset.notMem_erase _ _),Finset.sum_insert (Finset.notMem_erase _ _)]
      change 2^a.val + _ < 2^(Equiv.swap a b a).val + _
      rw [Equiv.swap_apply_left]
      apply Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) hab)
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨ja,jm⟩ := Finset.mem_erase.mp hj
      have jb : j ≠ b := by rintro rfl; exact hmb jm
      change 2^j.val = 2^(Equiv.swap a b j).val
      rw [Equiv.swap_apply_of_ne_of_ne ja jb]

theorem Best.aligned {l : List Nat} (h : Best l) (hb : ∀ n ∈ l, n < 256) :
    Aligned l := by
  intro xs m ys he i hi hp hm
  let a : Row := ⟨i,by omega⟩
  let b : Row := ⟨i+1,by omega⟩
  by_contra hn
  have pre : xs.map (relabel (Equiv.swap a b)) = xs := by
    suffices xs.map (relabel (Equiv.swap a b)) = xs.map id by simpa using this
    apply List.map_congr_left
    intro n hnx
    exact swapSame (a := a) (b := b) (hb n (by simp [he,hnx])) (hp n hnx)
  have better : m < relabel (Equiv.swap a b) m :=
    swapBetter (a:=a) (b:=b) (hb m (by simp [he])) (Nat.lt_succ_self i) hm hn
  apply h l (List.Perm.refl l) (Equiv.swap a b)
  rw [he, List.map_append,pre,List.map_cons]
  exact List.Lex.append_left _ (.rel better) xs

end Link8.Normalize

namespace Link8

namespace Normalize

theorem read_masks (a : A) : readTable (masks a) = a := by
  funext i
  rw [readTable,masks,List.getElem?_ofFn,dite_eq_left i.isLt]
  exact decode_encode _

private theorem weight_encode (s : Finset Row) : wt (encode s) = s.card := by
  rw [wt, decode_encode]

private theorem mask_rows (a : A) (h : Good a) (i : Nat) (hi : i < 8) :
    (masks a).countP (fun n => n.testBit i) = 6 := by
  rw [masks, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _),
      List.toFinset_filter, List.toFinset_finRange]
  rw [← h.rows ⟨i,hi⟩]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,Function.comp_apply]
  exact testBit_encode _ ⟨i,hi⟩

private theorem mask_three (a : A) (h : Good a) :
    ∀ b ∈ masks a, ∀ c ∈ masks a, ∀ d ∈ masks a, b ||| c ||| d ≠ 255 := by
  intro b hb c hc d hd he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
  apply h.three i j k
  apply Finset.eq_univ_of_forall
  intro r
  have hw : ((encode (a i)) ||| (encode (a j)) ||| (encode (a k))).testBit r.val = true := by
    rw [he, show 255 = 2^8 - 1 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_encode] at hw
  simpa only [Finset.mem_union] using hw

theorem candidate (a : A) (hg : Good a) (hb : ¬ Concl a) (hm : Best (masks a)) :
    Candidate (masks a) := by
  have bounded : ∀ n ∈ masks a, n < 256 := by
    intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    exact encode_lt _
  refine ⟨List.length_ofFn,bounded,?_,mask_rows a hg,mask_three a hg,
    Best.sorted hm bounded,Best.aligned hm bounded,hm,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    rw [weight_encode]
    exact hg.wt _
  · rwa [read_masks]

end Normalize

theorem classification_of_noCandidate (h : ∀ l, Candidate l → False) : Classification := by
  intro a ha
  by_contra hn
  obtain ⟨b,hg,hb,hm⟩ := Normalize.maximal_exists a ha hn
  exact h _ (Normalize.candidate b hg hb hm)

end Link8

namespace Link8

/- The certificate describes one permutation of the eight rows and one permutation
of the prefix columns. Each nibble is little-endian. Row digits are destinations;
column digits are sources. A strict improvement before the end of the prefix
already contradicts extremality, independently of the rest of the matrix. -/
namespace Canonical

def digit (c i : Nat) : Nat := (c >>> (4 * i)) &&& 15

/-- Use the ordinary recursor throughout the kernel computation, avoiding the
extra course-of-values tuples created by equation compilation. -/
def used (c : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun n prev =>
    Nat.lor prev (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight c (Nat.mul 4 n)) 15)))

theorem used_succ (c n : Nat) :
    used c (n+1) = used c n ||| (1 <<< digit c n) := rfl

theorem used_bit (c n k : Nat) :
    (used c n).testBit k = true ↔ ∃ i, i < n ∧ digit c i = k := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [used_succ, Nat.testBit_or, Bool.or_eq_true, ih, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_iff]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨n, Nat.lt_succ_self n, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact .inr h
      · exact .inl ⟨i,hlt,h⟩

theorem has_perm {c n : Nat} (h : used c n = 2^n-1) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (p i).val = digit c i.val := by
  have valid (k : Nat) : k < n ↔ ∃ i, i < n ∧ digit c i = k := by
    rw [← used_bit, h, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  let f (a : Fin n) : Fin n := ⟨digit c a.val, (valid _).mpr ⟨a.val,a.isLt,rfl⟩⟩
  have sur : Function.Surjective f := by
    intro b
    obtain ⟨i, hi, he⟩ := (valid b.val).mp b.isLt
    exact ⟨⟨i,hi⟩,Fin.ext he⟩
  exact ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp sur), fun _ => rfl⟩

def bit (a i : Nat) : Nat := (a >>> i) &&& 1

theorem bit_eq (a i : Nat) :
    bit a i = if a.testBit i then 1 else 0 := by
  rw [bit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

def place (c a i : Nat) : Nat := bit a i <<< digit c i

/-- Move the eight bits in parallel with independent target shifts. -/
def move (c a : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 0) 1) (Nat.land (Nat.shiftRight c 0) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 1) 1) (Nat.land (Nat.shiftRight c 4) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 2) 1) (Nat.land (Nat.shiftRight c 8) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 3) 1) (Nat.land (Nat.shiftRight c 12) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 4) 1) (Nat.land (Nat.shiftRight c 16) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 5) 1) (Nat.land (Nat.shiftRight c 20) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 6) 1) (Nat.land (Nat.shiftRight c 24) 15)) (
    (Nat.shiftLeft (Nat.land (Nat.shiftRight a 7) 1) (Nat.land (Nat.shiftRight c 28) 15)))))))))

theorem move_eq {c : Nat} (p : Equiv.Perm Row)
    (h : ∀ i, (p i).val = digit c i.val) (a : Nat) :
    move c a = relabel p a := by
  have he : relabel p a = ∑ i : Row, place c a i.val := by
    rw [relabel, encode, Finset.sum_map, decode, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    change (if a.testBit i.val then 2^(p i).val else 0) = _
    rw [h, place, Nat.shiftLeft_eq, bit_eq]
    split <;> simp
  rw [he]
  simp only [Row, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl


def readAt : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ rest n => Nat.rec (motive := fun _ => Nat) a (fun j _ => rest j) n)

theorem readAt_get (xs : List Nat) (i : Fin xs.length) :
    readAt xs i.val = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    rcases i with ⟨_|i,hi⟩
    · rfl
    · exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩

def pick (xs : List Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, c => readAt xs (c &&& 15) :: pick xs n (c >>> 4)

theorem pick_eq (xs : List Nat) (n c : Nat) :
    pick xs n c = List.ofFn (fun i : Fin n => readAt xs (digit c i.val)) := by
  induction n generalizing c with
  | zero => simp [pick]
  | succ n ih =>
    rw [pick, ih, List.ofFn_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [Fin.val_succ, digit, digit, ← Nat.shiftRight_add, show 4 + 4 * i.val = 4 * (i.val + 1) by omega]

theorem pick_perm (xs : List Nat) {c : Nat} (h : used c xs.length = 2^xs.length-1) :
    xs.Perm (pick xs xs.length c) := by
  obtain ⟨p, hp⟩ := has_perm h
  rw [pick_eq]
  have he : (fun i => readAt xs (digit c i.val)) = xs.get ∘ p := by
    funext i
    rw [← hp i, readAt_get]
    rfl
  rw [he]
  simpa only [List.ofFn_get] using (p.ofFn_comp_perm xs.get).symm


def length : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ n => Nat.succ n)

theorem length_eq (xs : List Nat) : length xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact congrArg Nat.succ ih

def reverseAux : List Nat → List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id (fun a _ k acc => k (a::acc))

theorem reverseAux_eq (xs ys : List Nat) : reverseAux xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a xs ih =>
    change reverseAux xs (a::ys) = _
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

def improves (r : Nat) (orig : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun a _ rest c =>
    let m := move r (readAt orig (Nat.land c 15))
    Bool.rec (Nat.blt a m) (rest (Nat.shiftRight c 4)) (Nat.beq a m))

theorem improves_lex {r : Nat} (p : Equiv.Perm Row)
    (hp : ∀ i, (p i).val = digit r i.val)
    {orig xs : List Nat} {c : Nat} (h : improves r orig xs c = true) (tail : List Nat) :
    List.Lex (· < ·) (xs ++ tail)
      ((pick orig xs.length c ++ tail).map (relabel p)) := by
  induction xs generalizing c with
  | nil => contradiction
  | cons a xs ih =>
    let b := readAt orig (c &&& 15)
    change Bool.rec (Nat.blt a (move r b)) (improves r orig xs (c >>> 4))
      (a == move r b) = true at h
    rw [move_eq p hp] at h
    rw [List.length_cons, pick, List.cons_append, List.cons_append, List.map_cons]
    cases he : (a == relabel p b) with
    | false =>
      rw [he] at h
      exact .rel (Nat.blt_eq.mp h)
    | true =>
      rw [he] at h
      rw [beq_iff_eq.mp he]
      exact .cons (ih h)

end Canonical

open Canonical in
def canonCheck (rev : List Nat) (cert : Nat) : Bool :=
  let xs := reverseAux rev []
  let c := Nat.shiftRight cert 32
  let n := length rev
  Nat.beq (used cert 8) 255 &&
    Nat.beq (used c n) (Nat.sub (Nat.shiftLeft 1 n) 1) &&
    improves cert xs xs c

open Canonical in
theorem canon_sound {rev : List Nat} {cert : Nat}
    (h : canonCheck rev cert = true) (tail : List Nat) :
    ¬ Best (rev.reverse ++ tail) := by
  let c := cert >>> 32
  let xs := reverseAux rev []
  change (used cert 8 == 255 && used c (length rev) == (1 <<< length rev)-1 &&
    improves cert xs xs c) = true at h
  unfold xs at h
  simp only [Bool.and_eq_true, beq_iff_eq, length_eq, reverseAux_eq, List.append_nil,
    Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨⟨hr,hc⟩,hl⟩ := h
  obtain ⟨p,hp⟩ := has_perm (c := cert) (n := 8) hr
  have hperm := pick_perm rev.reverse (c := c) (by simpa only [List.length_reverse] using hc)
  intro hb
  exact hb _ (hperm.append_right tail) p (improves_lex p hp hl tail)

end Link8

namespace Link8

/- These witnesses map each fully normalised table to a specified representative,
including an explicit bijection of repeated columns. -/
def permOfList (n : Nat) [NeZero n] (l : List Nat) (i : Fin n) : Fin n :=
  Fin.ofNat n (l[i.val]?.getD 0)

def witness (xs : List Nat) (k : Fin 3) (p : Col → Col) (q : Row → Row) : Prop :=
  Function.Injective p ∧ Function.Injective q ∧
  ∀ i j, ((xs[(p i).val]?.getD 0).testBit j.val) = (code k i).testBit (q j).val

private theorem witness_sound {xs : List Nat} {k : Fin 3} {p : Col → Col} {q : Row → Row}
    (h : witness xs k p q) : Concl (readTable xs) := by
  let P := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨h.1,rfl⟩)
  let Q := Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨h.2.1,rfl⟩)
  refine ⟨k,P,Q,?_⟩
  intro i
  ext j
  obtain ⟨r,rfl⟩ := Q.surjective j
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [readTable,mem_decode,model,Finset.mem_filter,Finset.mem_univ,true_and]
  change ((xs[(p i).val]?.getD 0).testBit r.val = true) ↔ (code k i).testBit (q r).val = true
  rw [h.2.2]

def t0 : List Nat := [224, 224, 152, 152, 134, 134, 84, 84, 73, 73, 42, 42, 37, 37, 19, 19]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem t0_ok : Concl (readTable t0) := by
  apply witness_sound (k := 2)
    (p := permOfList 16 [14, 15, 12, 13, 4, 5, 6, 7, 0, 1, 10, 11, 2, 3, 8, 9])
    (q := permOfList 8 [0, 1, 3, 7, 2, 4, 6, 5])
  unfold witness Function.Injective
  decide +kernel

def t1 : List Nat := [224, 224, 208, 208, 140, 140, 76, 76, 50, 50, 49, 49, 11, 11, 7, 7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem t1_ok : Concl (readTable t1) := by
  apply witness_sound (k := 1)
    (p := permOfList 16 [14, 15, 12, 13, 6, 7, 4, 5, 2, 3, 0, 1, 10, 11, 8, 9])
    (q := permOfList 8 [0, 1, 2, 3, 6, 7, 4, 5])
  unfold witness Function.Injective
  decide +kernel

def t2 : List Nat := [224, 224, 208, 208, 176, 176, 112, 112, 14, 14, 13, 13, 11, 11, 7, 7]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem t2_ok : Concl (readTable t2) := by
  apply witness_sound (k := 0)
    (p := permOfList 16 [14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1])
    (q := permOfList 8 [0, 1, 2, 3, 4, 5, 6, 7])
  unfold witness Function.Injective
  decide +kernel

def terminals : List (List Nat) := [t0,t1,t2]

theorem terminal {xs : List Nat} (h : Candidate xs) (hx : xs ∈ terminals) : False := by
  simp only [terminals,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact h.bad t0_ok
  · exact h.bad t1_ok
  · exact h.bad t2_ok

end Link8

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
namespace Link8
namespace Bit
def all : Nat := 2^256-1
def inv (a : Nat) := all ^^^ a
theorem all_true {n : Nat} (h : n < 256) : all.testBit n = true := by
  rw [all, Nat.testBit_two_pow_sub_one, decide_eq_true h]
theorem inv_test {n : Nat} (h : n < 256) (a : Nat) :
    (inv a).testBit n = !a.testBit n := by
  rw [inv,Nat.testBit_xor,all_true h];cases a.testBit n <;> rfl

def tab (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (tab f n) ||| (if f n then 2^n else 0)
theorem tab_test (f : Nat → Bool) (m n : Nat) :
    (tab f n).testBit m = (decide (m < n) && f m) := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab,Nat.testBit_or,ih]
    by_cases h : n = m
    · subst m
      cases f n
      · simp
      · simp
    · have h' : (m < n+1) = (m < n) := propext (by omega)
      cases f n
      · simp [h']
      · simp [h,h']

def row (i : Nat) : Nat :=
  if i == 0 then 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa else
  if i == 1 then 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc else
  if i == 2 then 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 else
  if i == 3 then 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00 else
  if i == 4 then 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000 else
  if i == 5 then 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000 else
  if i == 6 then 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000 else
  if i == 7 then 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000 else
  0

private theorem row_table : ∀ i : Fin 8, row i = tab (fun m => m.testBit i) 256 := by
  decide +kernel

theorem row_test {m i : Nat} (hm : m < 256) (hi : i < 8) :
    (row i).testBit m = m.testBit i := by
  have e : row i = tab (fun n => n.testBit i) 256 := row_table ⟨i,hi⟩
  rw [e, tab_test]
  simp [hm]

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, x => pc i x + if x.testBit i then 1 else 0

def ge : Nat → Nat → Nat → Nat
  | _, _, 0 => all
  | 0, _, _+1 => 0
  | i+1, s, t+1 =>
    if s.testBit i then ge i s (t+1) ||| (row i &&& ge i s t) else ge i s (t+1)
theorem ge_test {m : Nat} (hm : m < 256) (s t i : Nat) (hi : i ≤ 8) :
    (ge i s t).testBit m = true ↔ t ≤ pc i (m &&& s) := by
  induction i generalizing t with
  | zero => cases t <;> simp [ge,pc,all_true hm]
  | succ i ih =>
    cases t with
    | zero => simp [ge,all_true hm]
    | succ t =>
      have h := ih (t+1) (by omega)
      have g := ih t (by omega)
      rw [ge,pc,Nat.testBit_and]
      cases es : s.testBit i <;> cases em : m.testBit i <;>
        simp [em,Nat.testBit_or,Nat.testBit_and,row_test hm (show i < 8 by omega),h,g]
      omega

def eqWt (w : Nat) : Nat := ge 8 255 w &&& inv (ge 8 255 (w+1))
def safe : Nat → Nat → Nat
  | 0,_ => 0
  | i+1,v => if v.testBit i then safe i v else safe i v ||| inv (row i)
def aligned : Nat → Nat → Nat
  | 0,_ => all
  | i+1,sy => if sy.testBit i then
      aligned i sy &&& (inv (row i) ||| row (i+1)) else aligned i sy
private theorem pc_prefix (m i : Nat) (hi : i ≤ 8) :
    pc i m = ((decode m).filter fun j => j.val < i).card := by
  induction i with
  | zero => simp [pc]
  | succ i ih =>
    have lt : i < 8 := by omega
    let k : Row := ⟨i,lt⟩
    rw [pc, ih (by omega)]
    by_cases hb : m.testBit i = true
    · have eq : ((decode m).filter fun j => j.val < i+1) =
          insert k ((decode m).filter fun j => j.val < i) := by
        ext j
        by_cases h : j.val = i
        · have hj : j = k := Fin.ext h
          simp [hj, decode, k, hb]
        · have hj : j ≠ k := fun h' => h (congrArg Fin.val h')
          simp [hj, show (j.val < i+1) ↔ (j.val < i) by omega]
      rw [eq, Finset.card_insert_of_notMem (by simp [k]), ite_eq_left hb]
    · have eq : ((decode m).filter fun j => j.val < i+1) =
          ((decode m).filter fun j => j.val < i) := by
        ext j
        by_cases h : j.val = i
        · simp [decode, h, hb]
        · simp [show (j.val < i+1) ↔ (j.val < i) by omega]
      rw [eq, ite_eq_right hb, Nat.add_zero]

theorem pc_wt (m : Nat) : pc 8 m = wt m := by
  rw [pc_prefix m 8 (by decide), Finset.filter_true_of_mem (fun j _ => j.isLt)]
  rfl

private theorem sum_indicator (l : List Nat) (p : Nat → Bool) :
    (l.map fun n => if p n then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.add_comm]

private theorem balance_prefix {l : List Nat} (h : Candidate l) (s i : Nat) (hi : i ≤ 8) :
    (l.map (fun m => pc i (m &&& s))).sum = 6 * pc i s := by
  induction i with
  | zero => simp [pc]
  | succ i ih =>
    simp only [pc, Nat.testBit_and]
    rw [List.sum_map_add, ih (by omega), sum_indicator l (fun m => m.testBit i && s.testBit i)]
    cases hs : s.testBit i <;> simp [h.rows i (by omega), Nat.mul_add]

theorem balance {l : List Nat} (h : Candidate l) (s : Nat) :
    (l.map (fun m => pc 8 (m &&& s))).sum = 6 * pc 8 s :=
  balance_prefix h s 8 (by decide)

theorem pc_mask (m : Nat) : pc 8 (m &&& 255) = pc 8 m := by
  rw [pc_wt, pc_wt]
  unfold wt
  congr 1
  ext j
  have t : (255 : Nat).testBit j.val = true := by
    change ((2:Nat)^8 - 1).testBit j.val = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt]
  simp [decode, Nat.testBit_and, t]

theorem eqWt_test {n : Nat} (hn : n < 256) (w : Nat) :
    (eqWt w).testBit n = true ↔ wt n = w := by
  rw [eqWt,Nat.testBit_and,inv_test hn,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,ge_test hn _ _ _ (by decide),ge_test hn _ _ _ (by decide),pc_mask,pc_wt]
  omega

theorem safe_ok {n v : Nat} (hn : n < 256) (hv : v < 256) (hd : v ||| n ≠ 255) :
    (safe 8 v).testBit n = true := by
  by_contra bad
  have p : ∀ k, k ≤ 8 → (safe k v).testBit n ≠ true →
      ∀ i < k, (v ||| n).testBit i = true := by
    intro k
    induction k with
    | zero => intro _ _ i hi;omega
    | succ k ih =>
      intro hk hs i hi
      rw [safe] at hs
      split at hs
      next e =>
        by_cases t : i = k
        · subst i;simp [Nat.testBit_or,e]
        · exact ih (by omega) hs _ (by omega)
      next e =>
        rw [Nat.testBit_or,inv_test hn,row_test hn (show k < 8 by omega)] at hs
        simp only [Ne, Bool.or_eq_true,Bool.not_eq_true',not_or] at hs
        by_cases t : i = k
        · subst i;rw [Nat.testBit_or,Bool.or_eq_true];exact .inr (by cases t : n.testBit k <;> simp_all)
        · exact ih (by omega) hs.1 _ (by omega)
  apply hd
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^8-1 : Nat).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 8
  · simp [hi,p 8 le_rfl bad i hi]
  · have hl : 256 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ i by omega)
    simp [hi,Nat.testBit_or,Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hl),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hl)]

/- Four-bit or three-bit input pieces index short tables of 256-bit lanes.
   Only values proved equal to the recursive specification are used below. -/
def wt3 : Nat := 0x100010116000101160116166800010116011616680116166816686880

theorem wt3_eq : wt3 = eqWt 3 := by decide +kernel

def rawSafe (n : Nat) : Nat :=
  ((0x5555555555555555555555555555555555555555555555555555555555555555333333333333333333333333333333333333333333333333333333333333333377777777777777777777777777777777777777777777777777777777777777770f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff55ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff33ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff77ff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff5fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff3fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff7fff >>> (256 * (n % 16))) |||
   (0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffffffffffffffff0000ffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000ffffffffffffffffffffffffffffffffffff00000000ffffffff00000000ffffffffffffffffffffffffffffffffffffffff0000ffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff >>> (256 * (n / 16)))) &&& all

def rawAligned (n : Nat) : Nat :=
  (0xd1010001d1010001d1010001d1010001d1010001d1010001d1010001d1010001f3030003f3030003f3030003f3030003f3030003f3030003f3030003f3030003dd0d000ddd0d000ddd0d000ddd0d000ddd0d000ddd0d000ddd0d000ddd0d000dff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fd1d100d1d1d100d1d1d100d1d1d100d1d1d100d1d1d100d1d1d100d1d1d100d1f3f300f3f3f300f3f3f300f3f3f300f3f3f300f3f3f300f3f3f300f3f3f300f3dddd00dddddd00dddddd00dddddd00dddddd00dddddd00dddddd00dddddd00ddffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffd101d101d101d101d101d101d101d101d101d101d101d101d101d101d101d101f303f303f303f303f303f303f303f303f303f303f303f303f303f303f303f303dd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0ddd0dff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fd1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3ddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff >>> (256 * (n % 16))) &&&
  (0xffffffff0000ffff000000000000ffff0000000000000000000000000000ffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffffffffffff0000ffffffffffff0000ffff0000000000000000ffffffff0000ffffffffffffffffffffffffffffffffffff0000000000000000ffffffffffffffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000ffffffffffffffffffff00000000ffffffffffffffffffffffff00000000ffffffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff >>> (256 * (n / 16))) &&& all

def fastSafe (v : Nat) : Nat := rawSafe (v % 256)

def fastAligned (sy : Nat) : Nat := rawAligned (sy % 128)
def compareN (f g : Nat → Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (f n == g n) && compareN f g n

private theorem compareN_sound {f g : Nat → Nat} {n : Nat}
    (h : compareN f g n = true) {k : Nat} (hk : k < n) : f k = g k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [compareN, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | he
    · exact h.1
    · exact ih h.2 he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem safe_lanes : compareN rawSafe (safe 8) 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem aligned_lanes : compareN rawAligned (aligned 7) 128 = true := by decide +kernel

private theorem lowBits (v n i : Nat) (hi : i < n) :
    (v % 2^n).testBit i = v.testBit i := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem fastSafe_eq (v : Nat) : fastSafe v = safe 8 v := by
  have hp (n : Nat) (hn : n ≤ 8) : safe n (v % 256) = safe n v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [safe,safe, show (v % 256).testBit n = v.testBit n from lowBits v 8 n hn, ih (by omega)]
  exact (compareN_sound safe_lanes (Nat.mod_lt v (by decide))).trans (hp 8 le_rfl)

theorem fastAligned_eq (sy : Nat) : fastAligned sy = aligned 7 sy := by
  have hp (n : Nat) (hn : n ≤ 7) : aligned n (sy % 128) = aligned n sy := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [aligned,aligned, show (sy % 128).testBit n = sy.testBit n from lowBits sy 7 n hn, ih (by omega)]
  exact (compareN_sound aligned_lanes (Nat.mod_lt sy (by decide))).trans (hp 7 le_rfl)

def p8 (m : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 (Nat.shiftLeft (Nat.land m 255) 2)) 15

theorem p8_table : ∀ m : Fin 256, p8 m = pc 8 m := by decide +kernel

theorem p8_ok (m : Nat) : p8 m = pc 8 m := by
  have t := p8_table ⟨m &&& 255, Nat.and_lt_two_pow m (show 255 < 2^8 by decide)⟩
  change p8 (m &&& 255) = pc 8 (m &&& 255) at t
  rw [pc_mask] at t
  unfold p8 at t ⊢
  change (_ >>> (((m &&& 255) &&& 255) <<< 2)) &&& 15 = _ at t
  rw [Nat.and_assoc, show (255 : Nat) &&& 255 = 255 by decide] at t
  exact t
/- For each row set s and u=0,1,2,3 this table marks masks meeting
   at least u+1 rows. Each block holds 16 consecutive row sets. -/
def table (i : Nat) : Nat :=
  if i == 0 then 0x8000800080008000800080008000800080008000800080008000800080008000e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fee8fffefffefffefffefffefffefffefffefffefffefffefffefffefffefffefffe0000000000000000000000000000000000000000000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffcfffc0000000000000000000000000000000000000000000000000000000000000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0fffafffafffafffafffafffafffafffafffafffafffafffafffafffafffafffa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff0fff000000000000000000000000000000000000000000000000000000000000000008800880088008800880088008800880088008800880088008800880088008800ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffeeffee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffccffccffccffccffccffccffccffccffccffccffccffccffcc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00ffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaffaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000000000000000000000000000000000008080808080808080808080808080808080808080808080808080808080808080e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8fefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefefe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafafa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008888888888888888888888888888888888888888888888888888888888888888eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
  if i == 1 then 0xe8808000e8808000e8808000e8808000e8808000e8808000e8808000e8808000fee8e880fee8e880fee8e880fee8e880fee8e880fee8e880fee8e880fee8e880fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffefee8fffffffefffffffefffffffefffffffefffffffefffffffefffffffefffffffec0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fcc0c000fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffcfffffffca0000000a0000000a0000000a0000000a0000000a0000000a0000000a0000000faa0a000faa0a000faa0a000faa0a000faa0a000faa0a000faa0a000faa0a000fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffafaa0fffffffafffffffafffffffafffffffafffffffafffffffafffffffafffffffa0000000000000000000000000000000000000000000000000000000000000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0fffffff0fffffff08800000088000000880000008800000088000000880000008800000088000000ee888800ee888800ee888800ee888800ee888800ee888800ee888800ee888800ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffeeee88ffffffeeffffffeeffffffeeffffffeeffffffeeffffffeeffffffeeffffffee0000000000000000000000000000000000000000000000000000000000000000cc000000cc000000cc000000cc000000cc000000cc000000cc000000cc000000ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffffffccffffffccffffffccffffffccffffffccffffffccffffffccffffffcc0000000000000000000000000000000000000000000000000000000000000000aa000000aa000000aa000000aa000000aa000000aa000000aa000000aa000000ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffaaaa00ffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffffffaaffffffaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff00ffffff008080000080800000808000008080000080800000808000008080000080800000e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080e8e88080fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fefee8e8fffffefefffffefefffffefefffffefefffffefefffffefefffffefefffffefe0000000000000000000000000000000000000000000000000000000000000000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000c0c00000fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfcfffffcfc0000000000000000000000000000000000000000000000000000000000000000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000a0a00000fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fafaa0a0fffffafafffffafafffffafafffffafafffffafafffffafafffffafafffffafa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f0fffff0f000000000000000000000000000000000000000000000000000000000000000008888000088880000888800008888000088880000888800008888000088880000eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888eeee8888ffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeeeffffeeee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000ffffccccffffccccffffccccffffccccffffccccffffccccffffccccffffcccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000ffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaaffffaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000 else
  if i == 2 then 0xe880e88080008000e880e88080008000e880e88080008000e880e88080008000fee8fee8e880e880fee8fee8e880e880fee8fee8e880e880fee8fee8e880e880fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffefffefee8fee8fffffffffffefffefffffffffffefffefffffffffffefffefffffffffffefffec000c00000000000c000c00000000000c000c00000000000c000c00000000000fcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000fcc0fcc0c000c000fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffcfffcfcc0fcc0fffffffffffcfffcfffffffffffcfffcfffffffffffcfffcfffffffffffcfffca000a00000000000a000a00000000000a000a00000000000a000a00000000000faa0faa0a000a000faa0faa0a000a000faa0faa0a000a000faa0faa0a000a000fffafffafaa0faa0fffafffafaa0faa0fffafffafaa0faa0fffafffafaa0faa0fffffffffffafffafffffffffffafffafffffffffffafffafffffffffffafffa0000000000000000000000000000000000000000000000000000000000000000f000f00000000000f000f00000000000f000f00000000000f000f00000000000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fff0fff0f000f000fffffffffff0fff0fffffffffff0fff0fffffffffff0fff0fffffffffff0fff08800880000000000880088000000000088008800000000008800880000000000ee88ee8888008800ee88ee8888008800ee88ee8888008800ee88ee8888008800ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffeeffeeee88ee88ffffffffffeeffeeffffffffffeeffeeffffffffffeeffeeffffffffffeeffee0000000000000000000000000000000000000000000000000000000000000000cc00cc0000000000cc00cc0000000000cc00cc0000000000cc00cc0000000000ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffccffcccc00cc00ffffffffffccffccffffffffffccffccffffffffffccffccffffffffffccffcc0000000000000000000000000000000000000000000000000000000000000000aa00aa0000000000aa00aa0000000000aa00aa0000000000aa00aa0000000000ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffaaffaaaa00aa00ffffffffffaaffaaffffffffffaaffaaffffffffffaaffaaffffffffffaaffaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff0000000000ffffffffff00ff00ffffffffff00ff00ffffffffff00ff00ffffffffff00ff008080808000000000808080800000000080808080000000008080808000000000e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fefefefee8e8e8e8fffffffffefefefefffffffffefefefefffffffffefefefefffffffffefefefe0000000000000000000000000000000000000000000000000000000000000000c0c0c0c000000000c0c0c0c000000000c0c0c0c000000000c0c0c0c000000000fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfcfffffffffcfcfcfc0000000000000000000000000000000000000000000000000000000000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000a0a0a0a000000000fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fafafafaa0a0a0a0fffffffffafafafafffffffffafafafafffffffffafafafafffffffffafafafa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f000000000000000000000000000000000000000000000000000000000000000008888888800000000888888880000000088888888000000008888888800000000eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888ffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cccccccc00000000cccccccc00000000cccccccc00000000cccccccc00000000ffffffffccccccccffffffffccccccccffffffffccccccccffffffffcccccccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaaffffffffaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000 else
  if i == 3 then 0xfee8e880e8808000fee8e880e8808000fee8e880e8808000fee8e880e8808000fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffefee8fee8e880fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffefffefee8fffffffffffffffefffffffffffffffefffffffffffffffefffffffffffffffefcc0c000c0000000fcc0c000c0000000fcc0c000c0000000fcc0c000c0000000fffcfcc0fcc0c000fffcfcc0fcc0c000fffcfcc0fcc0c000fffcfcc0fcc0c000fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffcfffcfcc0fffffffffffffffcfffffffffffffffcfffffffffffffffcfffffffffffffffcfaa0a000a0000000faa0a000a0000000faa0a000a0000000faa0a000a0000000fffafaa0faa0a000fffafaa0faa0a000fffafaa0faa0a000fffafaa0faa0a000fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffafffafaa0fffffffffffffffafffffffffffffffafffffffffffffffafffffffffffffffaf000000000000000f000000000000000f000000000000000f000000000000000fff0f000f0000000fff0f000f0000000fff0f000f0000000fff0f000f0000000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffff0fff0f000fffffffffffffff0fffffffffffffff0fffffffffffffff0fffffffffffffff0ee88880088000000ee88880088000000ee88880088000000ee88880088000000ffeeee88ee888800ffeeee88ee888800ffeeee88ee888800ffeeee88ee888800ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffeeffeeee88ffffffffffffffeeffffffffffffffeeffffffffffffffeeffffffffffffffeecc00000000000000cc00000000000000cc00000000000000cc00000000000000ffcccc00cc000000ffcccc00cc000000ffcccc00cc000000ffcccc00cc000000ffffffccffcccc00ffffffccffcccc00ffffffccffcccc00ffffffccffcccc00ffffffffffffffccffffffffffffffccffffffffffffffccffffffffffffffccaa00000000000000aa00000000000000aa00000000000000aa00000000000000ffaaaa00aa000000ffaaaa00aa000000ffaaaa00aa000000ffaaaa00aa000000ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffaaffaaaa00ffffffffffffffaaffffffffffffffaaffffffffffffffaaffffffffffffffaa0000000000000000000000000000000000000000000000000000000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffff00ff000000ffffffffffffff00ffffffffffffff00ffffffffffffff00ffffffffffffff00e8e8808080800000e8e8808080800000e8e8808080800000e8e8808080800000fefee8e8e8e88080fefee8e8e8e88080fefee8e8e8e88080fefee8e8e8e88080fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffefefefee8e8fffffffffffffefefffffffffffffefefffffffffffffefefffffffffffffefec0c0000000000000c0c0000000000000c0c0000000000000c0c0000000000000fcfcc0c0c0c00000fcfcc0c0c0c00000fcfcc0c0c0c00000fcfcc0c0c0c00000fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffffffffffcfcfffffffffffffcfcfffffffffffffcfcfffffffffffffcfca0a0000000000000a0a0000000000000a0a0000000000000a0a0000000000000fafaa0a0a0a00000fafaa0a0a0a00000fafaa0a0a0a00000fafaa0a0a0a00000fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffafafafaa0a0fffffffffffffafafffffffffffffafafffffffffffffafafffffffffffffafa0000000000000000000000000000000000000000000000000000000000000000f0f0000000000000f0f0000000000000f0f0000000000000f0f0000000000000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffff0f0f0f00000fffffffffffff0f0fffffffffffff0f0fffffffffffff0f0fffffffffffff0f08888000000000000888800000000000088880000000000008888000000000000eeee888888880000eeee888888880000eeee888888880000eeee888888880000ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffeeeeeeee8888ffffffffffffeeeeffffffffffffeeeeffffffffffffeeeeffffffffffffeeee0000000000000000000000000000000000000000000000000000000000000000cccc000000000000cccc000000000000cccc000000000000cccc000000000000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffcccccccc0000ffffffffffffccccffffffffffffccccffffffffffffccccffffffffffffcccc0000000000000000000000000000000000000000000000000000000000000000aaaa000000000000aaaa000000000000aaaa000000000000aaaa000000000000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffaaaaaaaa0000ffffffffffffaaaaffffffffffffaaaaffffffffffffaaaaffffffffffffaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffffffffffff0000ffffffffffff0000ffffffffffff0000ffffffffffff0000 else
  if i == 4 then 0xe880e880e880e8808000800080008000e880e880e880e8808000800080008000fee8fee8fee8fee8e880e880e880e880fee8fee8fee8fee8e880e880e880e880fffefffefffefffefee8fee8fee8fee8fffefffefffefffefee8fee8fee8fee8fffffffffffffffffffefffefffefffefffffffffffffffffffefffefffefffec000c000c000c0000000000000000000c000c000c000c0000000000000000000fcc0fcc0fcc0fcc0c000c000c000c000fcc0fcc0fcc0fcc0c000c000c000c000fffcfffcfffcfffcfcc0fcc0fcc0fcc0fffcfffcfffcfffcfcc0fcc0fcc0fcc0fffffffffffffffffffcfffcfffcfffcfffffffffffffffffffcfffcfffcfffca000a000a000a0000000000000000000a000a000a000a0000000000000000000faa0faa0faa0faa0a000a000a000a000faa0faa0faa0faa0a000a000a000a000fffafffafffafffafaa0faa0faa0faa0fffafffafffafffafaa0faa0faa0faa0fffffffffffffffffffafffafffafffafffffffffffffffffffafffafffafffa0000000000000000000000000000000000000000000000000000000000000000f000f000f000f0000000000000000000f000f000f000f0000000000000000000fff0fff0fff0fff0f000f000f000f000fff0fff0fff0fff0f000f000f000f000fffffffffffffffffff0fff0fff0fff0fffffffffffffffffff0fff0fff0fff08800880088008800000000000000000088008800880088000000000000000000ee88ee88ee88ee888800880088008800ee88ee88ee88ee888800880088008800ffeeffeeffeeffeeee88ee88ee88ee88ffeeffeeffeeffeeee88ee88ee88ee88ffffffffffffffffffeeffeeffeeffeeffffffffffffffffffeeffeeffeeffee0000000000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc000000000000000000cc00cc00cc00cc000000000000000000ffccffccffccffcccc00cc00cc00cc00ffccffccffccffcccc00cc00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffffffffccffccffccffcc0000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa000000000000000000aa00aa00aa00aa000000000000000000ffaaffaaffaaffaaaa00aa00aa00aa00ffaaffaaffaaffaaaa00aa00aa00aa00ffffffffffffffffffaaffaaffaaffaaffffffffffffffffffaaffaaffaaffaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff000000000000000000ff00ff00ff00ff000000000000000000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffff00ff00ff00ff008080808080808080000000000000000080808080808080800000000000000000e8e8e8e8e8e8e8e88080808080808080e8e8e8e8e8e8e8e88080808080808080fefefefefefefefee8e8e8e8e8e8e8e8fefefefefefefefee8e8e8e8e8e8e8e8fffffffffffffffffefefefefefefefefffffffffffffffffefefefefefefefe0000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c00000000000000000c0c0c0c0c0c0c0c00000000000000000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffffcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a00000000000000000a0a0a0a0a0a0a0a00000000000000000fafafafafafafafaa0a0a0a0a0a0a0a0fafafafafafafafaa0a0a0a0a0a0a0a0fffffffffffffffffafafafafafafafafffffffffffffffffafafafafafafafa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f00000000000000000fffffffffffffffff0f0f0f0f0f0f0f0fffffffffffffffff0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000000000000000008888888888888888000000000000000088888888888888880000000000000000eeeeeeeeeeeeeeee8888888888888888eeeeeeeeeeeeeeee8888888888888888ffffffffffffffffeeeeeeeeeeeeeeeeffffffffffffffffeeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cccccccccccccccc0000000000000000cccccccccccccccc0000000000000000ffffffffffffffffccccccccccccccccffffffffffffffffcccccccccccccccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000 else
  if i == 5 then 0xfee8e880fee8e880e8808000e8808000fee8e880fee8e880e8808000e8808000fffefee8fffefee8fee8e880fee8e880fffefee8fffefee8fee8e880fee8e880fffffffefffffffefffefee8fffefee8fffffffefffffffefffefee8fffefee8fffffffffffffffffffffffefffffffefffffffffffffffffffffffefffffffefcc0c000fcc0c000c0000000c0000000fcc0c000fcc0c000c0000000c0000000fffcfcc0fffcfcc0fcc0c000fcc0c000fffcfcc0fffcfcc0fcc0c000fcc0c000fffffffcfffffffcfffcfcc0fffcfcc0fffffffcfffffffcfffcfcc0fffcfcc0fffffffffffffffffffffffcfffffffcfffffffffffffffffffffffcfffffffcfaa0a000faa0a000a0000000a0000000faa0a000faa0a000a0000000a0000000fffafaa0fffafaa0faa0a000faa0a000fffafaa0fffafaa0faa0a000faa0a000fffffffafffffffafffafaa0fffafaa0fffffffafffffffafffafaa0fffafaa0fffffffffffffffffffffffafffffffafffffffffffffffffffffffafffffffaf0000000f00000000000000000000000f0000000f00000000000000000000000fff0f000fff0f000f0000000f0000000fff0f000fff0f000f0000000f0000000fffffff0fffffff0fff0f000fff0f000fffffff0fffffff0fff0f000fff0f000fffffffffffffffffffffff0fffffff0fffffffffffffffffffffff0fffffff0ee888800ee8888008800000088000000ee888800ee8888008800000088000000ffeeee88ffeeee88ee888800ee888800ffeeee88ffeeee88ee888800ee888800ffffffeeffffffeeffeeee88ffeeee88ffffffeeffffffeeffeeee88ffeeee88ffffffffffffffffffffffeeffffffeeffffffffffffffffffffffeeffffffeecc000000cc0000000000000000000000cc000000cc0000000000000000000000ffcccc00ffcccc00cc000000cc000000ffcccc00ffcccc00cc000000cc000000ffffffccffffffccffcccc00ffcccc00ffffffccffffffccffcccc00ffcccc00ffffffffffffffffffffffccffffffccffffffffffffffffffffffccffffffccaa000000aa0000000000000000000000aa000000aa0000000000000000000000ffaaaa00ffaaaa00aa000000aa000000ffaaaa00ffaaaa00aa000000aa000000ffffffaaffffffaaffaaaa00ffaaaa00ffffffaaffffffaaffaaaa00ffaaaa00ffffffffffffffffffffffaaffffffaaffffffffffffffffffffffaaffffffaa0000000000000000000000000000000000000000000000000000000000000000ff000000ff0000000000000000000000ff000000ff0000000000000000000000ffffff00ffffff00ff000000ff000000ffffff00ffffff00ff000000ff000000ffffffffffffffffffffff00ffffff00ffffffffffffffffffffff00ffffff00e8e88080e8e880808080000080800000e8e88080e8e880808080000080800000fefee8e8fefee8e8e8e88080e8e88080fefee8e8fefee8e8e8e88080e8e88080fffffefefffffefefefee8e8fefee8e8fffffefefffffefefefee8e8fefee8e8fffffffffffffffffffffefefffffefefffffffffffffffffffffefefffffefec0c00000c0c000000000000000000000c0c00000c0c000000000000000000000fcfcc0c0fcfcc0c0c0c00000c0c00000fcfcc0c0fcfcc0c0c0c00000c0c00000fffffcfcfffffcfcfcfcc0c0fcfcc0c0fffffcfcfffffcfcfcfcc0c0fcfcc0c0fffffffffffffffffffffcfcfffffcfcfffffffffffffffffffffcfcfffffcfca0a00000a0a000000000000000000000a0a00000a0a000000000000000000000fafaa0a0fafaa0a0a0a00000a0a00000fafaa0a0fafaa0a0a0a00000a0a00000fffffafafffffafafafaa0a0fafaa0a0fffffafafffffafafafaa0a0fafaa0a0fffffffffffffffffffffafafffffafafffffffffffffffffffffafafffffafa0000000000000000000000000000000000000000000000000000000000000000f0f00000f0f000000000000000000000f0f00000f0f000000000000000000000fffff0f0fffff0f0f0f00000f0f00000fffff0f0fffff0f0f0f00000f0f00000fffffffffffffffffffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f08888000088880000000000000000000088880000888800000000000000000000eeee8888eeee88888888000088880000eeee8888eeee88888888000088880000ffffeeeeffffeeeeeeee8888eeee8888ffffeeeeffffeeeeeeee8888eeee8888ffffffffffffffffffffeeeeffffeeeeffffffffffffffffffffeeeeffffeeee0000000000000000000000000000000000000000000000000000000000000000cccc0000cccc00000000000000000000cccc0000cccc00000000000000000000ffffccccffffcccccccc0000cccc0000ffffccccffffcccccccc0000cccc0000ffffffffffffffffffffccccffffccccffffffffffffffffffffccccffffcccc0000000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa00000000000000000000aaaa0000aaaa00000000000000000000ffffaaaaffffaaaaaaaa0000aaaa0000ffffaaaaffffaaaaaaaa0000aaaa0000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaffffaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff00000000000000000000ffff0000ffff00000000000000000000ffffffffffffffffffff0000ffff0000ffffffffffffffffffff0000ffff0000 else
  if i == 6 then 0xfee8fee8e880e880e880e88080008000fee8fee8e880e880e880e88080008000fffefffefee8fee8fee8fee8e880e880fffefffefee8fee8fee8fee8e880e880fffffffffffefffefffefffefee8fee8fffffffffffefffefffefffefee8fee8fffffffffffffffffffffffffffefffefffffffffffffffffffffffffffefffefcc0fcc0c000c000c000c00000000000fcc0fcc0c000c000c000c00000000000fffcfffcfcc0fcc0fcc0fcc0c000c000fffcfffcfcc0fcc0fcc0fcc0c000c000fffffffffffcfffcfffcfffcfcc0fcc0fffffffffffcfffcfffcfffcfcc0fcc0fffffffffffffffffffffffffffcfffcfffffffffffffffffffffffffffcfffcfaa0faa0a000a000a000a00000000000faa0faa0a000a000a000a00000000000fffafffafaa0faa0faa0faa0a000a000fffafffafaa0faa0faa0faa0a000a000fffffffffffafffafffafffafaa0faa0fffffffffffafffafffafffafaa0faa0fffffffffffffffffffffffffffafffafffffffffffffffffffffffffffafffaf000f000000000000000000000000000f000f000000000000000000000000000fff0fff0f000f000f000f00000000000fff0fff0f000f000f000f00000000000fffffffffff0fff0fff0fff0f000f000fffffffffff0fff0fff0fff0f000f000fffffffffffffffffffffffffff0fff0fffffffffffffffffffffffffff0fff0ee88ee88880088008800880000000000ee88ee88880088008800880000000000ffeeffeeee88ee88ee88ee8888008800ffeeffeeee88ee88ee88ee8888008800ffffffffffeeffeeffeeffeeee88ee88ffffffffffeeffeeffeeffeeee88ee88ffffffffffffffffffffffffffeeffeeffffffffffffffffffffffffffeeffeecc00cc00000000000000000000000000cc00cc00000000000000000000000000ffccffcccc00cc00cc00cc0000000000ffccffcccc00cc00cc00cc0000000000ffffffffffccffccffccffcccc00cc00ffffffffffccffccffccffcccc00cc00ffffffffffffffffffffffffffccffccffffffffffffffffffffffffffccffccaa00aa00000000000000000000000000aa00aa00000000000000000000000000ffaaffaaaa00aa00aa00aa0000000000ffaaffaaaa00aa00aa00aa0000000000ffffffffffaaffaaffaaffaaaa00aa00ffffffffffaaffaaffaaffaaaa00aa00ffffffffffffffffffffffffffaaffaaffffffffffffffffffffffffffaaffaa0000000000000000000000000000000000000000000000000000000000000000ff00ff00000000000000000000000000ff00ff00000000000000000000000000ffffffffff00ff00ff00ff0000000000ffffffffff00ff00ff00ff0000000000ffffffffffffffffffffffffff00ff00ffffffffffffffffffffffffff00ff00e8e8e8e8808080808080808000000000e8e8e8e8808080808080808000000000fefefefee8e8e8e8e8e8e8e880808080fefefefee8e8e8e8e8e8e8e880808080fffffffffefefefefefefefee8e8e8e8fffffffffefefefefefefefee8e8e8e8fffffffffffffffffffffffffefefefefffffffffffffffffffffffffefefefec0c0c0c0000000000000000000000000c0c0c0c0000000000000000000000000fcfcfcfcc0c0c0c0c0c0c0c000000000fcfcfcfcc0c0c0c0c0c0c0c000000000fffffffffcfcfcfcfcfcfcfcc0c0c0c0fffffffffcfcfcfcfcfcfcfcc0c0c0c0fffffffffffffffffffffffffcfcfcfcfffffffffffffffffffffffffcfcfcfca0a0a0a0000000000000000000000000a0a0a0a0000000000000000000000000fafafafaa0a0a0a0a0a0a0a000000000fafafafaa0a0a0a0a0a0a0a000000000fffffffffafafafafafafafaa0a0a0a0fffffffffafafafafafafafaa0a0a0a0fffffffffffffffffffffffffafafafafffffffffffffffffffffffffafafafa0000000000000000000000000000000000000000000000000000000000000000f0f0f0f0000000000000000000000000f0f0f0f0000000000000000000000000fffffffff0f0f0f0f0f0f0f000000000fffffffff0f0f0f0f0f0f0f000000000fffffffffffffffffffffffff0f0f0f0fffffffffffffffffffffffff0f0f0f08888888800000000000000000000000088888888000000000000000000000000eeeeeeee888888888888888800000000eeeeeeee888888888888888800000000ffffffffeeeeeeeeeeeeeeee88888888ffffffffeeeeeeeeeeeeeeee88888888ffffffffffffffffffffffffeeeeeeeeffffffffffffffffffffffffeeeeeeee0000000000000000000000000000000000000000000000000000000000000000cccccccc000000000000000000000000cccccccc000000000000000000000000ffffffffcccccccccccccccc00000000ffffffffcccccccccccccccc00000000ffffffffffffffffffffffffccccccccffffffffffffffffffffffffcccccccc0000000000000000000000000000000000000000000000000000000000000000aaaaaaaa000000000000000000000000aaaaaaaa000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00000000ffffffffaaaaaaaaaaaaaaaa00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffffffffffffffffffff00000000ffffffffffffffffffffffff00000000 else
  if i == 7 then 0xfffefee8fee8e880fee8e880e8808000fffefee8fee8e880fee8e880e8808000fffffffefffefee8fffefee8fee8e880fffffffefffefee8fffefee8fee8e880fffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffcfcc0fcc0c000fcc0c000c0000000fffcfcc0fcc0c000fcc0c000c0000000fffffffcfffcfcc0fffcfcc0fcc0c000fffffffcfffcfcc0fffcfcc0fcc0c000fffffffffffffffcfffffffcfffcfcc0fffffffffffffffcfffffffcfffcfcc0fffffffffffffffffffffffffffffffcfffffffffffffffffffffffffffffffcfffafaa0faa0a000faa0a000a0000000fffafaa0faa0a000faa0a000a0000000fffffffafffafaa0fffafaa0faa0a000fffffffafffafaa0fffafaa0faa0a000fffffffffffffffafffffffafffafaa0fffffffffffffffafffffffafffafaa0fffffffffffffffffffffffffffffffafffffffffffffffffffffffffffffffafff0f000f0000000f000000000000000fff0f000f0000000f000000000000000fffffff0fff0f000fff0f000f0000000fffffff0fff0f000fff0f000f0000000fffffffffffffff0fffffff0fff0f000fffffffffffffff0fffffff0fff0f000fffffffffffffffffffffffffffffff0fffffffffffffffffffffffffffffff0ffeeee88ee888800ee88880088000000ffeeee88ee888800ee88880088000000ffffffeeffeeee88ffeeee88ee888800ffffffeeffeeee88ffeeee88ee888800ffffffffffffffeeffffffeeffeeee88ffffffffffffffeeffffffeeffeeee88ffffffffffffffffffffffffffffffeeffffffffffffffffffffffffffffffeeffcccc00cc000000cc00000000000000ffcccc00cc000000cc00000000000000ffffffccffcccc00ffcccc00cc000000ffffffccffcccc00ffcccc00cc000000ffffffffffffffccffffffccffcccc00ffffffffffffffccffffffccffcccc00ffffffffffffffffffffffffffffffccffffffffffffffffffffffffffffffccffaaaa00aa000000aa00000000000000ffaaaa00aa000000aa00000000000000ffffffaaffaaaa00ffaaaa00aa000000ffffffaaffaaaa00ffaaaa00aa000000ffffffffffffffaaffffffaaffaaaa00ffffffffffffffaaffffffaaffaaaa00ffffffffffffffffffffffffffffffaaffffffffffffffffffffffffffffffaaff000000000000000000000000000000ff000000000000000000000000000000ffffff00ff000000ff00000000000000ffffff00ff000000ff00000000000000ffffffffffffff00ffffff00ff000000ffffffffffffff00ffffff00ff000000ffffffffffffffffffffffffffffff00ffffffffffffffffffffffffffffff00fefee8e8e8e88080e8e8808080800000fefee8e8e8e88080e8e8808080800000fffffefefefee8e8fefee8e8e8e88080fffffefefefee8e8fefee8e8e8e88080fffffffffffffefefffffefefefee8e8fffffffffffffefefffffefefefee8e8fffffffffffffffffffffffffffffefefffffffffffffffffffffffffffffefefcfcc0c0c0c00000c0c0000000000000fcfcc0c0c0c00000c0c0000000000000fffffcfcfcfcc0c0fcfcc0c0c0c00000fffffcfcfcfcc0c0fcfcc0c0c0c00000fffffffffffffcfcfffffcfcfcfcc0c0fffffffffffffcfcfffffcfcfcfcc0c0fffffffffffffffffffffffffffffcfcfffffffffffffffffffffffffffffcfcfafaa0a0a0a00000a0a0000000000000fafaa0a0a0a00000a0a0000000000000fffffafafafaa0a0fafaa0a0a0a00000fffffafafafaa0a0fafaa0a0a0a00000fffffffffffffafafffffafafafaa0a0fffffffffffffafafffffafafafaa0a0fffffffffffffffffffffffffffffafafffffffffffffffffffffffffffffafaf0f00000000000000000000000000000f0f00000000000000000000000000000fffff0f0f0f00000f0f0000000000000fffff0f0f0f00000f0f0000000000000fffffffffffff0f0fffff0f0f0f00000fffffffffffff0f0fffff0f0f0f00000fffffffffffffffffffffffffffff0f0fffffffffffffffffffffffffffff0f0eeee8888888800008888000000000000eeee8888888800008888000000000000ffffeeeeeeee8888eeee888888880000ffffeeeeeeee8888eeee888888880000ffffffffffffeeeeffffeeeeeeee8888ffffffffffffeeeeffffeeeeeeee8888ffffffffffffffffffffffffffffeeeeffffffffffffffffffffffffffffeeeecccc0000000000000000000000000000cccc0000000000000000000000000000ffffcccccccc0000cccc000000000000ffffcccccccc0000cccc000000000000ffffffffffffccccffffcccccccc0000ffffffffffffccccffffcccccccc0000ffffffffffffffffffffffffffffccccffffffffffffffffffffffffffffccccaaaa0000000000000000000000000000aaaa0000000000000000000000000000ffffaaaaaaaa0000aaaa000000000000ffffaaaaaaaa0000aaaa000000000000ffffffffffffaaaaffffaaaaaaaa0000ffffffffffffaaaaffffaaaaaaaa0000ffffffffffffffffffffffffffffaaaaffffffffffffffffffffffffffffaaaa0000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000ffffffffffffffffffffffffffff0000ffffffffffffffffffffffffffff0000 else
  if i == 8 then 0xe880e880e880e880e880e880e880e88080008000800080008000800080008000fee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880e880e880e880e880fffefffefffefffefffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8fffffffffffffffffffffffffffffffffffefffefffefffefffefffefffefffec000c000c000c000c000c000c000c00000000000000000000000000000000000fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0c000c000c000c000c000c000c000c000fffcfffcfffcfffcfffcfffcfffcfffcfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fffffffffffffffffffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffca000a000a000a000a000a000a000a00000000000000000000000000000000000faa0faa0faa0faa0faa0faa0faa0faa0a000a000a000a000a000a000a000a000fffafffafffafffafffafffafffafffafaa0faa0faa0faa0faa0faa0faa0faa0fffffffffffffffffffffffffffffffffffafffafffafffafffafffafffafffa0000000000000000000000000000000000000000000000000000000000000000f000f000f000f000f000f000f000f00000000000000000000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000fffffffffffffffffffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff08800880088008800880088008800880000000000000000000000000000000000ee88ee88ee88ee88ee88ee88ee88ee8888008800880088008800880088008800ffeeffeeffeeffeeffeeffeeffeeffeeee88ee88ee88ee88ee88ee88ee88ee88ffffffffffffffffffffffffffffffffffeeffeeffeeffeeffeeffeeffeeffee0000000000000000000000000000000000000000000000000000000000000000cc00cc00cc00cc00cc00cc00cc00cc0000000000000000000000000000000000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffffffffffffffffffffffccffccffccffccffccffccffccffcc0000000000000000000000000000000000000000000000000000000000000000aa00aa00aa00aa00aa00aa00aa00aa0000000000000000000000000000000000ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00ffffffffffffffffffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0000000000000000000000000000000000ffffffffffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff008080808080808080808080808080808000000000000000000000000000000000e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e880808080808080808080808080808080fefefefefefefefefefefefefefefefee8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8fffffffffffffffffffffffffffffffffefefefefefefefefefefefefefefefe0000000000000000000000000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c000000000000000000000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0fffffffffffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc0000000000000000000000000000000000000000000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000000000000000000000000000000fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffffffffffffffffffffffffffffffffafafafafafafafafafafafafafafafa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000fffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000000000000000000000000000000000008888888888888888888888888888888800000000000000000000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffffffffffffffffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cccccccccccccccccccccccccccccccc00000000000000000000000000000000ffffffffffffffffffffffffffffffffcccccccccccccccccccccccccccccccc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00000000000000000000000000000000ffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000 else
  if i == 9 then 0xfee8e880fee8e880fee8e880fee8e880e8808000e8808000e8808000e8808000fffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fee8e880fee8e880fffffffefffffffefffffffefffffffefffefee8fffefee8fffefee8fffefee8fffffffffffffffffffffffffffffffffffffffefffffffefffffffefffffffefcc0c000fcc0c000fcc0c000fcc0c000c0000000c0000000c0000000c0000000fffcfcc0fffcfcc0fffcfcc0fffcfcc0fcc0c000fcc0c000fcc0c000fcc0c000fffffffcfffffffcfffffffcfffffffcfffcfcc0fffcfcc0fffcfcc0fffcfcc0fffffffffffffffffffffffffffffffffffffffcfffffffcfffffffcfffffffcfaa0a000faa0a000faa0a000faa0a000a0000000a0000000a0000000a0000000fffafaa0fffafaa0fffafaa0fffafaa0faa0a000faa0a000faa0a000faa0a000fffffffafffffffafffffffafffffffafffafaa0fffafaa0fffafaa0fffafaa0fffffffffffffffffffffffffffffffffffffffafffffffafffffffafffffffaf0000000f0000000f0000000f000000000000000000000000000000000000000fff0f000fff0f000fff0f000fff0f000f0000000f0000000f0000000f0000000fffffff0fffffff0fffffff0fffffff0fff0f000fff0f000fff0f000fff0f000fffffffffffffffffffffffffffffffffffffff0fffffff0fffffff0fffffff0ee888800ee888800ee888800ee88880088000000880000008800000088000000ffeeee88ffeeee88ffeeee88ffeeee88ee888800ee888800ee888800ee888800ffffffeeffffffeeffffffeeffffffeeffeeee88ffeeee88ffeeee88ffeeee88ffffffffffffffffffffffffffffffffffffffeeffffffeeffffffeeffffffeecc000000cc000000cc000000cc00000000000000000000000000000000000000ffcccc00ffcccc00ffcccc00ffcccc00cc000000cc000000cc000000cc000000ffffffccffffffccffffffccffffffccffcccc00ffcccc00ffcccc00ffcccc00ffffffffffffffffffffffffffffffffffffffccffffffccffffffccffffffccaa000000aa000000aa000000aa00000000000000000000000000000000000000ffaaaa00ffaaaa00ffaaaa00ffaaaa00aa000000aa000000aa000000aa000000ffffffaaffffffaaffffffaaffffffaaffaaaa00ffaaaa00ffaaaa00ffaaaa00ffffffffffffffffffffffffffffffffffffffaaffffffaaffffffaaffffffaa0000000000000000000000000000000000000000000000000000000000000000ff000000ff000000ff000000ff00000000000000000000000000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffffffffffffffffffffffffffffffffffffff00ffffff00ffffff00ffffff00e8e88080e8e88080e8e88080e8e8808080800000808000008080000080800000fefee8e8fefee8e8fefee8e8fefee8e8e8e88080e8e88080e8e88080e8e88080fffffefefffffefefffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8fffffffffffffffffffffffffffffffffffffefefffffefefffffefefffffefec0c00000c0c00000c0c00000c0c0000000000000000000000000000000000000fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0c0c00000c0c00000c0c00000c0c00000fffffcfcfffffcfcfffffcfcfffffcfcfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fffffffffffffffffffffffffffffffffffffcfcfffffcfcfffffcfcfffffcfca0a00000a0a00000a0a00000a0a0000000000000000000000000000000000000fafaa0a0fafaa0a0fafaa0a0fafaa0a0a0a00000a0a00000a0a00000a0a00000fffffafafffffafafffffafafffffafafafaa0a0fafaa0a0fafaa0a0fafaa0a0fffffffffffffffffffffffffffffffffffffafafffffafafffffafafffffafa0000000000000000000000000000000000000000000000000000000000000000f0f00000f0f00000f0f00000f0f0000000000000000000000000000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f00000fffffffffffffffffffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f08888000088880000888800008888000000000000000000000000000000000000eeee8888eeee8888eeee8888eeee888888880000888800008888000088880000ffffeeeeffffeeeeffffeeeeffffeeeeeeee8888eeee8888eeee8888eeee8888ffffffffffffffffffffffffffffffffffffeeeeffffeeeeffffeeeeffffeeee0000000000000000000000000000000000000000000000000000000000000000cccc0000cccc0000cccc0000cccc000000000000000000000000000000000000ffffccccffffccccffffccccffffcccccccc0000cccc0000cccc0000cccc0000ffffffffffffffffffffffffffffffffffffccccffffccccffffccccffffcccc0000000000000000000000000000000000000000000000000000000000000000aaaa0000aaaa0000aaaa0000aaaa000000000000000000000000000000000000ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000ffffffffffffffffffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000ffff0000ffff000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffff0000ffff0000ffff0000ffff0000 else
  if i == 10 then 0xfee8fee8e880e880fee8fee8e880e880e880e88080008000e880e88080008000fffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fee8fee8e880e880fffffffffffefffefffffffffffefffefffefffefee8fee8fffefffefee8fee8fffffffffffffffffffffffffffffffffffffffffffefffefffffffffffefffefcc0fcc0c000c000fcc0fcc0c000c000c000c00000000000c000c00000000000fffcfffcfcc0fcc0fffcfffcfcc0fcc0fcc0fcc0c000c000fcc0fcc0c000c000fffffffffffcfffcfffffffffffcfffcfffcfffcfcc0fcc0fffcfffcfcc0fcc0fffffffffffffffffffffffffffffffffffffffffffcfffcfffffffffffcfffcfaa0faa0a000a000faa0faa0a000a000a000a00000000000a000a00000000000fffafffafaa0faa0fffafffafaa0faa0faa0faa0a000a000faa0faa0a000a000fffffffffffafffafffffffffffafffafffafffafaa0faa0fffafffafaa0faa0fffffffffffffffffffffffffffffffffffffffffffafffafffffffffffafffaf000f00000000000f000f0000000000000000000000000000000000000000000fff0fff0f000f000fff0fff0f000f000f000f00000000000f000f00000000000fffffffffff0fff0fffffffffff0fff0fff0fff0f000f000fff0fff0f000f000fffffffffffffffffffffffffffffffffffffffffff0fff0fffffffffff0fff0ee88ee8888008800ee88ee888800880088008800000000008800880000000000ffeeffeeee88ee88ffeeffeeee88ee88ee88ee8888008800ee88ee8888008800ffffffffffeeffeeffffffffffeeffeeffeeffeeee88ee88ffeeffeeee88ee88ffffffffffffffffffffffffffffffffffffffffffeeffeeffffffffffeeffeecc00cc0000000000cc00cc000000000000000000000000000000000000000000ffccffcccc00cc00ffccffcccc00cc00cc00cc0000000000cc00cc0000000000ffffffffffccffccffffffffffccffccffccffcccc00cc00ffccffcccc00cc00ffffffffffffffffffffffffffffffffffffffffffccffccffffffffffccffccaa00aa0000000000aa00aa000000000000000000000000000000000000000000ffaaffaaaa00aa00ffaaffaaaa00aa00aa00aa0000000000aa00aa0000000000ffffffffffaaffaaffffffffffaaffaaffaaffaaaa00aa00ffaaffaaaa00aa00ffffffffffffffffffffffffffffffffffffffffffaaffaaffffffffffaaffaa0000000000000000000000000000000000000000000000000000000000000000ff00ff0000000000ff00ff000000000000000000000000000000000000000000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000ffffffffffffffffffffffffffffffffffffffffff00ff00ffffffffff00ff00e8e8e8e880808080e8e8e8e88080808080808080000000008080808000000000fefefefee8e8e8e8fefefefee8e8e8e8e8e8e8e880808080e8e8e8e880808080fffffffffefefefefffffffffefefefefefefefee8e8e8e8fefefefee8e8e8e8fffffffffffffffffffffffffffffffffffffffffefefefefffffffffefefefec0c0c0c000000000c0c0c0c00000000000000000000000000000000000000000fcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0c0c0c0c000000000c0c0c0c000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0fffffffffffffffffffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfca0a0a0a000000000a0a0a0a00000000000000000000000000000000000000000fafafafaa0a0a0a0fafafafaa0a0a0a0a0a0a0a000000000a0a0a0a000000000fffffffffafafafafffffffffafafafafafafafaa0a0a0a0fafafafaa0a0a0a0fffffffffffffffffffffffffffffffffffffffffafafafafffffffffafafafa0000000000000000000000000000000000000000000000000000000000000000f0f0f0f000000000f0f0f0f00000000000000000000000000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000fffffffffffffffffffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f08888888800000000888888880000000000000000000000000000000000000000eeeeeeee88888888eeeeeeee8888888888888888000000008888888800000000ffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeee88888888eeeeeeee88888888ffffffffffffffffffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeee0000000000000000000000000000000000000000000000000000000000000000cccccccc00000000cccccccc0000000000000000000000000000000000000000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffffffffffffffffffffffffffffffffffffffffccccccccffffffffcccccccc0000000000000000000000000000000000000000000000000000000000000000aaaaaaaa00000000aaaaaaaa0000000000000000000000000000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff00000000ffffffff00000000 else
  if i == 11 then 0xfffefee8fee8e880fffefee8fee8e880fee8e880e8808000fee8e880e8808000fffffffefffefee8fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fffffffffffffffefffffffffffffffefffffffefffefee8fffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffefffcfcc0fcc0c000fffcfcc0fcc0c000fcc0c000c0000000fcc0c000c0000000fffffffcfffcfcc0fffffffcfffcfcc0fffcfcc0fcc0c000fffcfcc0fcc0c000fffffffffffffffcfffffffffffffffcfffffffcfffcfcc0fffffffcfffcfcc0fffffffffffffffffffffffffffffffffffffffffffffffcfffffffffffffffcfffafaa0faa0a000fffafaa0faa0a000faa0a000a0000000faa0a000a0000000fffffffafffafaa0fffffffafffafaa0fffafaa0faa0a000fffafaa0faa0a000fffffffffffffffafffffffffffffffafffffffafffafaa0fffffffafffafaa0fffffffffffffffffffffffffffffffffffffffffffffffafffffffffffffffafff0f000f0000000fff0f000f0000000f000000000000000f000000000000000fffffff0fff0f000fffffff0fff0f000fff0f000f0000000fff0f000f0000000fffffffffffffff0fffffffffffffff0fffffff0fff0f000fffffff0fff0f000fffffffffffffffffffffffffffffffffffffffffffffff0fffffffffffffff0ffeeee88ee888800ffeeee88ee888800ee88880088000000ee88880088000000ffffffeeffeeee88ffffffeeffeeee88ffeeee88ee888800ffeeee88ee888800ffffffffffffffeeffffffffffffffeeffffffeeffeeee88ffffffeeffeeee88ffffffffffffffffffffffffffffffffffffffffffffffeeffffffffffffffeeffcccc00cc000000ffcccc00cc000000cc00000000000000cc00000000000000ffffffccffcccc00ffffffccffcccc00ffcccc00cc000000ffcccc00cc000000ffffffffffffffccffffffffffffffccffffffccffcccc00ffffffccffcccc00ffffffffffffffffffffffffffffffffffffffffffffffccffffffffffffffccffaaaa00aa000000ffaaaa00aa000000aa00000000000000aa00000000000000ffffffaaffaaaa00ffffffaaffaaaa00ffaaaa00aa000000ffaaaa00aa000000ffffffffffffffaaffffffffffffffaaffffffaaffaaaa00ffffffaaffaaaa00ffffffffffffffffffffffffffffffffffffffffffffffaaffffffffffffffaaff00000000000000ff0000000000000000000000000000000000000000000000ffffff00ff000000ffffff00ff000000ff00000000000000ff00000000000000ffffffffffffff00ffffffffffffff00ffffff00ff000000ffffff00ff000000ffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffffff00fefee8e8e8e88080fefee8e8e8e88080e8e8808080800000e8e8808080800000fffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fefee8e8e8e88080fffffffffffffefefffffffffffffefefffffefefefee8e8fffffefefefee8e8fffffffffffffffffffffffffffffffffffffffffffffefefffffffffffffefefcfcc0c0c0c00000fcfcc0c0c0c00000c0c0000000000000c0c0000000000000fffffcfcfcfcc0c0fffffcfcfcfcc0c0fcfcc0c0c0c00000fcfcc0c0c0c00000fffffffffffffcfcfffffffffffffcfcfffffcfcfcfcc0c0fffffcfcfcfcc0c0fffffffffffffffffffffffffffffffffffffffffffffcfcfffffffffffffcfcfafaa0a0a0a00000fafaa0a0a0a00000a0a0000000000000a0a0000000000000fffffafafafaa0a0fffffafafafaa0a0fafaa0a0a0a00000fafaa0a0a0a00000fffffffffffffafafffffffffffffafafffffafafafaa0a0fffffafafafaa0a0fffffffffffffffffffffffffffffffffffffffffffffafafffffffffffffafaf0f0000000000000f0f000000000000000000000000000000000000000000000fffff0f0f0f00000fffff0f0f0f00000f0f0000000000000f0f0000000000000fffffffffffff0f0fffffffffffff0f0fffff0f0f0f00000fffff0f0f0f00000fffffffffffffffffffffffffffffffffffffffffffff0f0fffffffffffff0f0eeee888888880000eeee88888888000088880000000000008888000000000000ffffeeeeeeee8888ffffeeeeeeee8888eeee888888880000eeee888888880000ffffffffffffeeeeffffffffffffeeeeffffeeeeeeee8888ffffeeeeeeee8888ffffffffffffffffffffffffffffffffffffffffffffeeeeffffffffffffeeeecccc000000000000cccc00000000000000000000000000000000000000000000ffffcccccccc0000ffffcccccccc0000cccc000000000000cccc000000000000ffffffffffffccccffffffffffffccccffffcccccccc0000ffffcccccccc0000ffffffffffffffffffffffffffffffffffffffffffffccccffffffffffffccccaaaa000000000000aaaa00000000000000000000000000000000000000000000ffffaaaaaaaa0000ffffaaaaaaaa0000aaaa000000000000aaaa000000000000ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaa0000ffffaaaaaaaa0000ffffffffffffffffffffffffffffffffffffffffffffaaaaffffffffffffaaaa0000000000000000000000000000000000000000000000000000000000000000ffff000000000000ffff00000000000000000000000000000000000000000000ffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000ffffffffffffffffffffffffffffffffffffffffffff0000ffffffffffff0000 else
  if i == 12 then 0xfee8fee8fee8fee8e880e880e880e880e880e880e880e8808000800080008000fffefffefffefffefee8fee8fee8fee8fee8fee8fee8fee8e880e880e880e880fffffffffffffffffffefffefffefffefffefffefffefffefee8fee8fee8fee8fffffffffffffffffffffffffffffffffffffffffffffffffffefffefffefffefcc0fcc0fcc0fcc0c000c000c000c000c000c000c000c0000000000000000000fffcfffcfffcfffcfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0c000c000c000c000fffffffffffffffffffcfffcfffcfffcfffcfffcfffcfffcfcc0fcc0fcc0fcc0fffffffffffffffffffffffffffffffffffffffffffffffffffcfffcfffcfffcfaa0faa0faa0faa0a000a000a000a000a000a000a000a0000000000000000000fffafffafffafffafaa0faa0faa0faa0faa0faa0faa0faa0a000a000a000a000fffffffffffffffffffafffafffafffafffafffafffafffafaa0faa0faa0faa0fffffffffffffffffffffffffffffffffffffffffffffffffffafffafffafffaf000f000f000f000000000000000000000000000000000000000000000000000fff0fff0fff0fff0f000f000f000f000f000f000f000f0000000000000000000fffffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000fffffffffffffffffffffffffffffffffffffffffffffffffff0fff0fff0fff0ee88ee88ee88ee88880088008800880088008800880088000000000000000000ffeeffeeffeeffeeee88ee88ee88ee88ee88ee88ee88ee888800880088008800ffffffffffffffffffeeffeeffeeffeeffeeffeeffeeffeeee88ee88ee88ee88ffffffffffffffffffffffffffffffffffffffffffffffffffeeffeeffeeffeecc00cc00cc00cc00000000000000000000000000000000000000000000000000ffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc000000000000000000ffffffffffffffffffccffccffccffccffccffccffccffcccc00cc00cc00cc00ffffffffffffffffffffffffffffffffffffffffffffffffffccffccffccffccaa00aa00aa00aa00000000000000000000000000000000000000000000000000ffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa000000000000000000ffffffffffffffffffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00ffffffffffffffffffffffffffffffffffffffffffffffffffaaffaaffaaffaa0000000000000000000000000000000000000000000000000000000000000000ff00ff00ff00ff00000000000000000000000000000000000000000000000000ffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffff00ff00ff00ff00e8e8e8e8e8e8e8e8808080808080808080808080808080800000000000000000fefefefefefefefee8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e88080808080808080fffffffffffffffffefefefefefefefefefefefefefefefee8e8e8e8e8e8e8e8fffffffffffffffffffffffffffffffffffffffffffffffffefefefefefefefec0c0c0c0c0c0c0c0000000000000000000000000000000000000000000000000fcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000000000000fffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0fffffffffffffffffffffffffffffffffffffffffffffffffcfcfcfcfcfcfcfca0a0a0a0a0a0a0a0000000000000000000000000000000000000000000000000fafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a00000000000000000fffffffffffffffffafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0fffffffffffffffffffffffffffffffffffffffffffffffffafafafafafafafa0000000000000000000000000000000000000000000000000000000000000000f0f0f0f0f0f0f0f0000000000000000000000000000000000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000fffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0f0f0f0f08888888888888888000000000000000000000000000000000000000000000000eeeeeeeeeeeeeeee888888888888888888888888888888880000000000000000ffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee8888888888888888ffffffffffffffffffffffffffffffffffffffffffffffffeeeeeeeeeeeeeeee0000000000000000000000000000000000000000000000000000000000000000cccccccccccccccc000000000000000000000000000000000000000000000000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffcccccccccccccccc0000000000000000000000000000000000000000000000000000000000000000aaaaaaaaaaaaaaaa000000000000000000000000000000000000000000000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaaaaaaaaaa00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000 else
  if i == 13 then 0xfffefee8fffefee8fee8e880fee8e880fee8e880fee8e880e8808000e8808000fffffffefffffffefffefee8fffefee8fffefee8fffefee8fee8e880fee8e880fffffffffffffffffffffffefffffffefffffffefffffffefffefee8fffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefffcfcc0fffcfcc0fcc0c000fcc0c000fcc0c000fcc0c000c0000000c0000000fffffffcfffffffcfffcfcc0fffcfcc0fffcfcc0fffcfcc0fcc0c000fcc0c000fffffffffffffffffffffffcfffffffcfffffffcfffffffcfffcfcc0fffcfcc0fffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffcfffafaa0fffafaa0faa0a000faa0a000faa0a000faa0a000a0000000a0000000fffffffafffffffafffafaa0fffafaa0fffafaa0fffafaa0faa0a000faa0a000fffffffffffffffffffffffafffffffafffffffafffffffafffafaa0fffafaa0fffffffffffffffffffffffffffffffffffffffffffffffffffffffafffffffafff0f000fff0f000f0000000f0000000f0000000f00000000000000000000000fffffff0fffffff0fff0f000fff0f000fff0f000fff0f000f0000000f0000000fffffffffffffffffffffff0fffffff0fffffff0fffffff0fff0f000fff0f000fffffffffffffffffffffffffffffffffffffffffffffffffffffff0fffffff0ffeeee88ffeeee88ee888800ee888800ee888800ee8888008800000088000000ffffffeeffffffeeffeeee88ffeeee88ffeeee88ffeeee88ee888800ee888800ffffffffffffffffffffffeeffffffeeffffffeeffffffeeffeeee88ffeeee88ffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffeeffcccc00ffcccc00cc000000cc000000cc000000cc0000000000000000000000ffffffccffffffccffcccc00ffcccc00ffcccc00ffcccc00cc000000cc000000ffffffffffffffffffffffccffffffccffffffccffffffccffcccc00ffcccc00ffffffffffffffffffffffffffffffffffffffffffffffffffffffccffffffccffaaaa00ffaaaa00aa000000aa000000aa000000aa0000000000000000000000ffffffaaffffffaaffaaaa00ffaaaa00ffaaaa00ffaaaa00aa000000aa000000ffffffffffffffffffffffaaffffffaaffffffaaffffffaaffaaaa00ffaaaa00ffffffffffffffffffffffffffffffffffffffffffffffffffffffaaffffffaaff000000ff000000000000000000000000000000000000000000000000000000ffffff00ffffff00ff000000ff000000ff000000ff0000000000000000000000ffffffffffffffffffffff00ffffff00ffffff00ffffff00ff000000ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffff00fefee8e8fefee8e8e8e88080e8e88080e8e88080e8e880808080000080800000fffffefefffffefefefee8e8fefee8e8fefee8e8fefee8e8e8e88080e8e88080fffffffffffffffffffffefefffffefefffffefefffffefefefee8e8fefee8e8fffffffffffffffffffffffffffffffffffffffffffffffffffffefefffffefefcfcc0c0fcfcc0c0c0c00000c0c00000c0c00000c0c000000000000000000000fffffcfcfffffcfcfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0c0c00000c0c00000fffffffffffffffffffffcfcfffffcfcfffffcfcfffffcfcfcfcc0c0fcfcc0c0fffffffffffffffffffffffffffffffffffffffffffffffffffffcfcfffffcfcfafaa0a0fafaa0a0a0a00000a0a00000a0a00000a0a000000000000000000000fffffafafffffafafafaa0a0fafaa0a0fafaa0a0fafaa0a0a0a00000a0a00000fffffffffffffffffffffafafffffafafffffafafffffafafafaa0a0fafaa0a0fffffffffffffffffffffffffffffffffffffffffffffffffffffafafffffafaf0f00000f0f00000000000000000000000000000000000000000000000000000fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f000000000000000000000fffffffffffffffffffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000fffffffffffffffffffffffffffffffffffffffffffffffffffff0f0fffff0f0eeee8888eeee8888888800008888000088880000888800000000000000000000ffffeeeeffffeeeeeeee8888eeee8888eeee8888eeee88888888000088880000ffffffffffffffffffffeeeeffffeeeeffffeeeeffffeeeeeeee8888eeee8888ffffffffffffffffffffffffffffffffffffffffffffffffffffeeeeffffeeeecccc0000cccc0000000000000000000000000000000000000000000000000000ffffccccffffcccccccc0000cccc0000cccc0000cccc00000000000000000000ffffffffffffffffffffccccffffccccffffccccffffcccccccc0000cccc0000ffffffffffffffffffffffffffffffffffffffffffffffffffffccccffffccccaaaa0000aaaa0000000000000000000000000000000000000000000000000000ffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa00000000000000000000ffffffffffffffffffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000ffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaffffaaaa0000000000000000000000000000000000000000000000000000000000000000ffff0000ffff0000000000000000000000000000000000000000000000000000ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffff0000ffff0000 else
  if i == 14 then 0xfffefffefee8fee8fee8fee8e880e880fee8fee8e880e880e880e88080008000fffffffffffefffefffefffefee8fee8fffefffefee8fee8fee8fee8e880e880fffffffffffffffffffffffffffefffefffffffffffefffefffefffefee8fee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffefffcfffcfcc0fcc0fcc0fcc0c000c000fcc0fcc0c000c000c000c00000000000fffffffffffcfffcfffcfffcfcc0fcc0fffcfffcfcc0fcc0fcc0fcc0c000c000fffffffffffffffffffffffffffcfffcfffffffffffcfffcfffcfffcfcc0fcc0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffcfffafffafaa0faa0faa0faa0a000a000faa0faa0a000a000a000a00000000000fffffffffffafffafffafffafaa0faa0fffafffafaa0faa0faa0faa0a000a000fffffffffffffffffffffffffffafffafffffffffffafffafffafffafaa0faa0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafffafff0fff0f000f000f000f00000000000f000f000000000000000000000000000fffffffffff0fff0fff0fff0f000f000fff0fff0f000f000f000f00000000000fffffffffffffffffffffffffff0fff0fffffffffff0fff0fff0fff0f000f000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0fff0ffeeffeeee88ee88ee88ee8888008800ee88ee88880088008800880000000000ffffffffffeeffeeffeeffeeee88ee88ffeeffeeee88ee88ee88ee8888008800ffffffffffffffffffffffffffeeffeeffffffffffeeffeeffeeffeeee88ee88ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffeeffccffcccc00cc00cc00cc0000000000cc00cc00000000000000000000000000ffffffffffccffccffccffcccc00cc00ffccffcccc00cc00cc00cc0000000000ffffffffffffffffffffffffffccffccffffffffffccffccffccffcccc00cc00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccffccffaaffaaaa00aa00aa00aa0000000000aa00aa00000000000000000000000000ffffffffffaaffaaffaaffaaaa00aa00ffaaffaaaa00aa00aa00aa0000000000ffffffffffffffffffffffffffaaffaaffffffffffaaffaaffaaffaaaa00aa00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaffaaff00ff0000000000000000000000000000000000000000000000000000000000ffffffffff00ff00ff00ff0000000000ff00ff00000000000000000000000000ffffffffffffffffffffffffff00ff00ffffffffff00ff00ff00ff0000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ff00fefefefee8e8e8e8e8e8e8e880808080e8e8e8e8808080808080808000000000fffffffffefefefefefefefee8e8e8e8fefefefee8e8e8e8e8e8e8e880808080fffffffffffffffffffffffffefefefefffffffffefefefefefefefee8e8e8e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefefefcfcfcfcc0c0c0c0c0c0c0c000000000c0c0c0c0000000000000000000000000fffffffffcfcfcfcfcfcfcfcc0c0c0c0fcfcfcfcc0c0c0c0c0c0c0c000000000fffffffffffffffffffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcc0c0c0c0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfcfcfcfafafafaa0a0a0a0a0a0a0a000000000a0a0a0a0000000000000000000000000fffffffffafafafafafafafaa0a0a0a0fafafafaa0a0a0a0a0a0a0a000000000fffffffffffffffffffffffffafafafafffffffffafafafafafafafaa0a0a0a0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafafaf0f0f0f000000000000000000000000000000000000000000000000000000000fffffffff0f0f0f0f0f0f0f000000000f0f0f0f0000000000000000000000000fffffffffffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0f0f0eeeeeeee88888888888888880000000088888888000000000000000000000000ffffffffeeeeeeeeeeeeeeee88888888eeeeeeee888888888888888800000000ffffffffffffffffffffffffeeeeeeeeffffffffeeeeeeeeeeeeeeee88888888ffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeeeeeecccccccc00000000000000000000000000000000000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc000000000000000000000000ffffffffffffffffffffffffccccccccffffffffcccccccccccccccc00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffccccccccaaaaaaaa00000000000000000000000000000000000000000000000000000000ffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaaaaa0000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000 else
  if i == 15 then 0xfffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffcfffcfcc0fffcfcc0fcc0c000fffcfcc0fcc0c000fcc0c000c0000000fffffffffffffffcfffffffcfffcfcc0fffffffcfffcfcc0fffcfcc0fcc0c000fffffffffffffffffffffffffffffffcfffffffffffffffcfffffffcfffcfcc0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfffffffafffafaa0fffafaa0faa0a000fffafaa0faa0a000faa0a000a0000000fffffffffffffffafffffffafffafaa0fffffffafffafaa0fffafaa0faa0a000fffffffffffffffffffffffffffffffafffffffffffffffafffffffafffafaa0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafffffff0fff0f000fff0f000f0000000fff0f000f0000000f000000000000000fffffffffffffff0fffffff0fff0f000fffffff0fff0f000fff0f000f0000000fffffffffffffffffffffffffffffff0fffffffffffffff0fffffff0fff0f000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0ffffffeeffeeee88ffeeee88ee888800ffeeee88ee888800ee88880088000000ffffffffffffffeeffffffeeffeeee88ffffffeeffeeee88ffeeee88ee888800ffffffffffffffffffffffffffffffeeffffffffffffffeeffffffeeffeeee88ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeffffffccffcccc00ffcccc00cc000000ffcccc00cc000000cc00000000000000ffffffffffffffccffffffccffcccc00ffffffccffcccc00ffcccc00cc000000ffffffffffffffffffffffffffffffccffffffffffffffccffffffccffcccc00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccffffffaaffaaaa00ffaaaa00aa000000ffaaaa00aa000000aa00000000000000ffffffffffffffaaffffffaaffaaaa00ffffffaaffaaaa00ffaaaa00aa000000ffffffffffffffffffffffffffffffaaffffffffffffffaaffffffaaffaaaa00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaffffff00ff000000ff00000000000000ff000000000000000000000000000000ffffffffffffff00ffffff00ff000000ffffff00ff000000ff00000000000000ffffffffffffffffffffffffffffff00ffffffffffffff00ffffff00ff000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00fffffefefefee8e8fefee8e8e8e88080fefee8e8e8e88080e8e8808080800000fffffffffffffefefffffefefefee8e8fffffefefefee8e8fefee8e8e8e88080fffffffffffffffffffffffffffffefefffffffffffffefefffffefefefee8e8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefefffffcfcfcfcc0c0fcfcc0c0c0c00000fcfcc0c0c0c00000c0c0000000000000fffffffffffffcfcfffffcfcfcfcc0c0fffffcfcfcfcc0c0fcfcc0c0c0c00000fffffffffffffffffffffffffffffcfcfffffffffffffcfcfffffcfcfcfcc0c0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffcfcfffffafafafaa0a0fafaa0a0a0a00000fafaa0a0a0a00000a0a0000000000000fffffffffffffafafffffafafafaa0a0fffffafafafaa0a0fafaa0a0a0a00000fffffffffffffffffffffffffffffafafffffffffffffafafffffafafafaa0a0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafafffff0f0f0f00000f0f0000000000000f0f00000000000000000000000000000fffffffffffff0f0fffff0f0f0f00000fffff0f0f0f00000f0f0000000000000fffffffffffffffffffffffffffff0f0fffffffffffff0f0fffff0f0f0f00000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0f0ffffeeeeeeee8888eeee888888880000eeee8888888800008888000000000000ffffffffffffeeeeffffeeeeeeee8888ffffeeeeeeee8888eeee888888880000ffffffffffffffffffffffffffffeeeeffffffffffffeeeeffffeeeeeeee8888ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeeeeffffcccccccc0000cccc000000000000cccc0000000000000000000000000000ffffffffffffccccffffcccccccc0000ffffcccccccc0000cccc000000000000ffffffffffffffffffffffffffffccccffffffffffffccccffffcccccccc0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffccccffffaaaaaaaa0000aaaa000000000000aaaa0000000000000000000000000000ffffffffffffaaaaffffaaaaaaaa0000ffffaaaaaaaa0000aaaa000000000000ffffffffffffffffffffffffffffaaaaffffffffffffaaaaffffaaaaaaaa0000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffaaaaffff000000000000000000000000000000000000000000000000000000000000ffffffffffff0000ffff000000000000ffff0000000000000000000000000000ffffffffffffffffffffffffffff0000ffffffffffff0000ffff000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000 else
  0

def lookup (s u : Nat) : Nat :=
  Nat.land (Nat.shiftRight (table (Nat.shiftRight s 4))
    (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.land s 15) 2) u) 8)) all

set_option maxHeartbeats 0 in
private theorem lookup_ok : ∀ s : Fin 256, ∀ u : Fin 4, lookup s u = ge 8 s (u.val+1) := by
  decide +kernel

def exceeds (s u : Nat) : Nat :=
  Bool.rec (ge 8 s (u + 1)) (lookup s u) (Nat.blt s 256 && Nat.blt u 4)

theorem exceeds_eq (s u : Nat) : exceeds s u = ge 8 s (u+1) := by
  rw [exceeds]
  cases h : Nat.blt s 256 && Nat.blt u 4
  · rfl
  · rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
    exact lookup_ok ⟨s,h.1⟩ ⟨u,h.2⟩

end Link8.Bit

namespace Link8
open Bit

structure Box where
  rev : List Nat
  dom : Nat
  sy : Nat
  deriving DecidableEq

namespace Box

structure Fits (b : Box) (l : List Nat) : Prop where
  valid : Candidate (b.rev.reverse ++ l)
  allowed : ∀ m ∈ l, b.dom.testBit m = true
  ties : ∀ i, i < 7 → b.sy.testBit i = true →
    ∀ n ∈ b.rev, n.testBit i = n.testBit (i+1)

def Closed (b : Box) : Prop := ∀ l, b.Fits l → False

def root : Box := ⟨[],wt3,127⟩

theorem root_fits {l : List Nat} (h : Candidate l) : root.Fits l := by
  refine ⟨by simpa [root] using h, ?_, by simp [root]⟩
  intro m hm
  rw [root,wt3_eq,eqWt_test (h.bound m hm)]
  exact h.cap m hm

def pool (b : Box) : Nat := Nat.land b.dom (fastAligned b.sy)

theorem pool_hit {b : Box} {m : Nat} {l : List Nat} (h : b.Fits (m::l)) :
    b.pool.testBit m = true := by
  have hm := h.valid.bound m (by simp)
  have ha : ∀ i, i ≤ 7 → (aligned i b.sy).testBit m = true := by
    intro i
    induction i with
    | zero => exact fun _ => all_true hm
    | succ i ih =>
      intro hi
      have hi' : i < 7 := hi
      rw [aligned]
      split
      next hs =>
        rw [Nat.testBit_and,ih (by omega),Nat.testBit_or,inv_test hm,
          row_test hm (show i < 8 by omega),row_test hm (show i+1 < 8 by omega)]
        have u := h.valid.aligned b.rev.reverse m l rfl i hi' (fun n hn =>
          h.ties i hi' hs _ (List.mem_reverse.mp hn))
        cases t : m.testBit i
        · rfl
        · rw [u t];rfl
      next => exact ih (by omega)
  change (b.dom &&& fastAligned b.sy).testBit m = true
  rw [fastAligned_eq,Nat.testBit_and,h.allowed m (by simp),ha 7 le_rfl]
  rfl

def safeList (m : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) all
    (fun a _ rest => Nat.land (fastSafe (Nat.lor a m)) rest)

private theorem safeList_cons (m a : Nat) (l : List Nat) :
    safeList m (a::l) = fastSafe (a ||| m) &&& safeList m l := rfl

def step (b : Box) (m : Nat) : Box :=
  ⟨m::b.rev, Nat.land (Nat.land b.dom (safeList m b.rev))
                (Nat.sub (Nat.shiftLeft 1 (Nat.add m 1)) 1),
    Nat.land b.sy (Nat.xor all (Nat.xor m (Nat.shiftRight m 1)))⟩

theorem step_fit {b : Box} {m : Nat} {l : List Nat} (h : b.Fits (m::l)) :
    (b.step m).Fits l := by
  have hc := h.valid
  have hb : ∀ a ∈ m::l, a < 256 := fun a ha => hc.bound _ (List.mem_append_right _ ha)
  have hm := hb m (by simp)
  have hsub : (m::l).Pairwise (· ≥ ·) := (List.pairwise_append.mp hc.order).2.1
  refine ⟨by simpa [step] using hc,?_,?_⟩
  · intro n hn
    have hn' : n ∈ m::l := .tail _ hn
    have hlt := hb _ hn'
    have hs : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ b.rev) → (safeList m xs).testBit n = true := by
      intro xs hx
      induction xs with
      | nil => exact all_true hlt
      | cons a as ih =>
        rw [safeList_cons,fastSafe_eq,Nat.testBit_and,Bool.and_eq_true]
        refine ⟨?_,ih (fun x hh => hx x (.tail _ hh))⟩
        have ha : a ∈ b.rev.reverse ++ m::l := List.mem_append_left _ (List.mem_reverse.mpr (hx a (by simp)))
        exact safe_ok hlt (Nat.or_lt_two_pow (show a < 2^8 from hc.bound _ ha) (show m < 2^8 from hm))
          (hc.three a ha m (by simp) n (by simp [hn]))
    change (b.dom &&& safeList m b.rev &&& ((1 <<< (m+1))-1)).testBit n = true
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_and,h.allowed n hn',
      hs b.rev (fun _ e => e),Nat.testBit_two_pow_sub_one]
    have hnle := (List.pairwise_cons.mp hsub).1 n hn
    simp [Nat.lt_succ_of_le hnle]
  · intro i hi ht a ha
    change (b.sy &&& inv (m ^^^ (m >>> 1))).testBit i = true at ht
    rw [Nat.testBit_and, inv_test (show i < 256 by omega), Nat.testBit_xor,
      Nat.testBit_shiftRight, Nat.add_comm 1] at ht
    rw [Bool.and_eq_true] at ht
    obtain ⟨h1,h2⟩ := ht
    rcases List.mem_cons.mp ha with rfl|hh
    · cases e : a.testBit i <;> cases f : a.testBit (i+1) <;> simp [e,f] at h2 ⊢
    · exact h.ties i hi h1 a hh

def used (s : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun m _ rest => Nat.add (p8 (Nat.land m s)) rest)

private theorem used_eq (s : Nat) (l : List Nat) :
    used s l = (l.map (fun m => pc 8 (m &&& s))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change p8 (x &&& s) + used s xs = _
    rw [p8_ok,ih,List.map_cons,List.sum_cons]

private theorem quota {u s : Nat} {l : List Nat} (h : ∀ m ∈ l, pc 8 (m &&& s) ≤ u) :
    (l.map (fun m => pc 8 (m &&& s))).sum ≤ u*l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))) (h x (by simp))

/-- If the largest remaining mask were below lo, every remaining mask would
hit at most u rows of s. Together they must reach the prescribed row totals. -/
def canClip (b : Box) (s u lo : Nat) : Bool :=
  Nat.blt (Nat.add (used s b.rev) (Nat.mul u (Nat.sub 16 b.rev.length))) (Nat.mul 6 (p8 s)) &&
    Nat.beq (Nat.land (Nat.land b.dom (exceeds s u)) (Nat.sub (Nat.shiftLeft 1 lo) 1)) 0

theorem clip_sound {b : Box} {m s u lo : Nat} {l : List Nat} (h : b.Fits (m::l))
    (ok : canClip b s u lo = true) : lo ≤ m := by
  change (Nat.blt (used s b.rev + u * (16 - b.rev.length)) (6 * p8 s) &&
    ((b.dom &&& exceeds s u &&& ((1 <<< lo)-1)) == 0)) = true at ok
  rw [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,Nat.shiftLeft_eq,one_mul,p8_ok,exceeds_eq] at ok
  have len := h.valid.len
  rw [List.length_append,List.length_reverse] at len
  have hlen : 16 - b.rev.length = (m::l).length := by omega
  obtain ⟨hdef,hzero⟩ := ok
  rw [hlen] at hdef
  have total := balance h.valid s
  rw [List.map_append,List.sum_append,List.map_reverse,List.sum_reverse,← used_eq] at total
  by_contra bad
  have mx : ∀ x ∈ m::l, x < lo := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hl
    · omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp h.valid.order).2.1).1 x hl
      omega
  have rest : ∀ x ∈ m::l, pc 8 (x &&& s) ≤ u := by
    intro x hx
    by_contra hup
    have he := congrArg (fun d : Nat => d.testBit x) hzero
    have hlt := h.valid.bound x (List.mem_append_right _ hx)
    have geok := (ge_test hlt s (u+1) 8 le_rfl).mpr (show u+1 ≤ pc 8 (x &&& s) by omega)
    simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (mx x hx),
      geok,h.allowed x hx,Nat.zero_testBit] at he
    contradiction
  have hu := quota rest
  omega

end Box
end Link8

namespace Link8.Box
open Bit
set_option maxRecDepth 10000
def kids (visit : Box → Nat → Nat) (b : Box) : Nat → Nat → Nat → Nat
  | 0, q, t => if q == 0 then t else 0
  | n+1, q, t =>
    let m := t &&& 255
    let u := visit (b.step m) (t >>> 8)
    if u == 0 then 0 else kids visit b n (q &&& inv (2^m)) u

theorem kids_sound {visit : Box → Nat → Nat} (ih : ∀ b t, visit b t ≠ 0 → b.Closed)
    (b : Box) (n q t : Nat) (hk : kids visit b n q t ≠ 0)
    (m : Nat) (l : List Nat) (h : b.Fits (m::l)) (e : q.testBit m = true) : False := by
  induction n generalizing q t with
  | zero =>
    rw [kids] at hk
    split at hk
    next hx => simp [beq_iff_eq.mp hx] at e
    next => contradiction
  | succ n hn =>
    rw [kids] at hk
    split at hk
    · contradiction
    next hx =>
      by_cases he : (t &&& 255) = m
      · have hc := ih _ _ (fun eq => hx (beq_iff_eq.mpr eq))
        rw [he] at hc
        exact hc _ (step_fit h)
      apply hn _ _ hk
      have hm : m < 256 := h.valid.bound _ (by simp)
      rw [Nat.testBit_and,inv_test hm,Nat.testBit_two_pow,e]
      simp [he]

def clipped (b : Box) (s u lo : Nat) : Nat :=
  if lo == 0 then b.pool else
  if b.canClip s u lo then b.pool &&& inv ((1 <<< lo)-1) else b.pool

theorem clipped_hit {b : Box} {m : Nat} {l : List Nat} (h : b.Fits (m::l)) (s u lo : Nat) :
    (b.clipped s u lo).testBit m = true := by
  rw [clipped]
  split
  · exact pool_hit h
  split
  next hc =>
    have ok := clip_sound h hc
    have hm := h.valid.bound m (by simp)
    rw [Nat.testBit_and,pool_hit h,inv_test hm,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow_sub_one]
    simp [Nat.not_lt.mpr ok]
  next => exact pool_hit h

/-- A nonzero return is the unused suffix. Zero means verification failed. -/
def scan (outs : List Box) : Nat → Box → Nat → Nat
  | 0,_,_ => 0
  | k+1,b,t =>
    let op := t &&& 7
    let a := t >>> 3
    if op == 0 then
      if b.rev.length < 16 then
        kids (scan outs k) b (a &&& 63)
          (clipped b ((a >>> 6) &&& 255) ((a >>> 14) &&& 3) ((a >>> 16) &&& 255))
          (a >>> 24)
      else 0
    else if op == 1 then
      if b.rev.length < 16 then
        if b.canClip (a &&& 255) ((a >>> 8) &&& 3) 256 then a >>> 10 else 0
      else 0
    else if op == 2 then
      if canonCheck b.rev (a &&& (2^96-1)) then a >>> 96 else 0
    else if op == 3 then
      if b.rev.length == 16 && terminals.contains b.rev.reverse then a else 0
    else if op == 4 then
      if outs[a &&& 4095]? == some b then a >>> 12 else 0
    else 0

private theorem short {b : Box} {l : List Nat} (h : b.Fits l) (hlen : b.rev.length < 16) :
    ∃ m ms, l = m::ms := by
  cases l with
  | nil =>
    have := h.valid.len
    simp at this
    omega
  | cons m ms => exact ⟨m,ms,rfl⟩

theorem scan_sound {outs : List Box} (ho : ∀ b ∈ outs, Closed b) (k : Nat)
    (b : Box) (t : Nat) (hv : scan outs k b t ≠ 0) : Closed b := by
  induction k generalizing b t with
  | zero => exact False.elim (hv rfl)
  | succ k ih =>
    rw [scan] at hv
    split at hv
    · split at hv
      next hne =>
        intro l h
        obtain ⟨m,ms,rfl⟩ := short h hne
        exact kids_sound ih b _ _ _ hv m ms h (clipped_hit h _ _ _)
      next => contradiction
    split at hv
    · split at hv
      next hne =>
        split at hv
        next hc =>
          intro l h
          obtain ⟨m,ms,rfl⟩ := short h hne
          exact Nat.not_lt.mpr (clip_sound h hc) (h.valid.bound _ (by simp))
        next => contradiction
      next => contradiction
    split at hv
    · split at hv
      next hc => exact fun l h => canon_sound hc l h.valid.best
      next => contradiction
    split at hv
    · split at hv
      next hc =>
        intro l h
        simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at hc
        obtain ⟨hlen,hh⟩ := hc
        have len := h.valid.len
        rw [List.length_append,List.length_reverse,hlen] at len
        have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
        apply terminal h.valid
        simpa [hl] using hh
      next => contradiction
    split at hv
    · split at hv
      next hc => exact ho b (List.mem_of_getElem? (beq_iff_eq.mp hc))
      next => contradiction
    contradiction
end Link8.Box

namespace Link8
open Box
namespace Replay
set_option maxRecDepth 20000
set_option maxHeartbeats 0
-- 142 nodes, 4602 bits
def B0 : Box := ⟨[148, 164, 200, 208, 224],0x0000000000000000000000000016166800010116011616680116166016606080,1⟩
theorem H0 : Closed B0 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x40000000000d50805d914c8414a00000000001aa100bb229908292dfcc66fe62b7f30dbf98340cb82065a00000000150dd88419d50c84132212589032b105954424a9416531112950594686ca1a18803054424a9000000003b2298903b29a10824c444a500000002a190843b1ba90b2024686ca2a3050d0c400c2343650d0c402432212589032b0000000000ca68402ec8a6420951092a4000000000c8a6240eca684209311129400000000a86420ec8e642ca091a1b28b0d94343100308c9c14343100f119bf98adfcc4a2261b7f30bbf983414b82065a1112c88496240cac242551092a400000000a86ec204ce86a4209311129489149444a34665151128686200c1311129489149444a3234ec1049444a32e05155828686202422b7f30d0d985dfcc1a125c1032d000000000a86ec420cea86420991092c48516140cac416551092a48515182ca6222529122930594682ca2a3050d0c40242a2125490a2a30994c444a52245260b28d05945460a1a064e0e23910234365151828686200c131112948914900000000762105437254163048d0d945460a1a18806864424b1214585032b0000000000ca68402ec8a6420951092a4851510000000054376102674352104988894a448a480000003439082a1b92a0b1824686ca2a3050d0c400c234365161b28686200c131112949914900000000062105437254163048d0d945560a1a18809086dfcc1c1e5c21b2c8849628acaa212549702988894a000000005437610267435021492889464c4a2a2cea204a9e4a32b050d0c402841c190030 (by decide +kernel)
-- 73 nodes, 2511 bits
def B1 : Box := ⟨[146, 164, 200, 208, 224],0x0000000000000000000000000006166800010116011614680116164816604080,0⟩
theorem H1 : Closed B1 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x80000000001aa100bb22989029200000000003542017645302152200000000008a6240eca68420a3000000000014d0805d914c481456fe6277f30dbf985dfcc1a0c5c1052d08a162430b0a065610a2a28894c020a30105140828600938380205098988604145112988894a424a32b05151554203100000000032298903b29a100a6140cac000000000329a100bb2298902540000000006534201764531204a2000000000c8a6240eca68402930000000001914c481d94d0805252e05196828aac14343101011284986dfcc2efe60d0a2e084964460b1218585092a884952428a8a125311129494ac0e1890c2c2819588acaa2125490a2a20814a4a42860c2819588acaa2125490a2a29094c444a521251a2b28a94943431005098b814a424a32d05155828686201e21400000000014d0805d914c48141c190040 (by decide +kernel)
-- 127 nodes, 3687 bits
def B2 : Box := ⟨[164, 176, 200, 208, 224],0x0000000000000000000000160116166800010116011616680116166816606000,1⟩
theorem H2 : Closed B2 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x800000000010aa183ab211882a400000000002154307564132054400000000008a6402ec8a6420a6000000000014850c1d5908c414a6fe64a0f323bf98cdfcc56fe6250930dbf985dfcc1800000002a1bb10833aa1908270414b42125920d2c48616140cac212551092a48515140ca620a5290928c8494545414a0c48616140cac000000003b229900bb229890254424a9214545032988294a424a32145150c28686201c1c1052d0849640000000054321760576321404c48616140cac212551092a48515140ca620a5290928c8494545414a0c48616140cac0000000003229900bb229890254424a9214545032988294a424a32145150c28686202c24b7f319bf98adfcc36fe60e0d0310466fe62a1731288986dfcc2efe60d052e000000000a86ec240cea684209a1112c882962450b0a06561212a88295240ca620a5290629282946414a1a1a063854414a92065310529483149414a320a50d0c403034222591052c50b96140cac242551052a48194c414a520c5250528c829434340c70a88295240ca620a5290629282946414a1a1880908a00000000005214307564231050dbf983430b842e5a21b2c90e9628acaa2125490529492b406151092a48294a424a321850d0c402841c190048 (by decide +kernel)
-- 99 nodes, 2769 bits
def B3 : Box := ⟨[168, 176, 200, 208, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H3 : Closed B3 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x200000000006a8240eca68420aa000000000008550c1d590c841526fe6637f329bf98cdfcc340e5c2072d08196481cac20655103298849464310070e0000000000ca68240eca684209a1032c8000000000c8a6402ec8a6420961032a88194c424a320c51515050823218805898dfcca6fe64b7f319bf98adfcc36fe60e072e08196840cb221258a072b081954414a9206531052948194645100a0e08196840cb221258a072b081954414a920653105294819464510060b081954414a920653105294819464510101280000000000a68240eca68420a337f30dbf985424b82225a00000000150c85d815d8c90413221258a1b2c30395840caa20a549032988294a424a321451505286868190161032a88295240ca620a5290928c85145424a1a18805864878b0a065510329894ac06185212b08195440ca621251a3b28a86200a161032a88194c424a3214514082868620041150c402c434190030 (by decide +kernel)
-- 126 nodes, 3036 bits
def B4 : Box := ⟨[168, 176, 196, 200, 208, 224],0x0000000000000000000001160116166800010116011616680116166816606000,1⟩
theorem H4 : Closed B4 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcd46fe6937f345bf998dfcca6fe64b7f319bf98adfcc36fe60e072e10396881cb240e58a072b081954414a92065310529484946430a1a064e1032688293240c9620a4a90924c021232340d00c90396281cb0c0e561032a882952418a8a065310529483149424a32145150c2868193840c9a20a4c9062626288a018a072b081954414a92065310529484946430a1a188058700000000006453120765342104d000000000a8ec4260cea648209931f2c50796181cac206551052a48315140ca620a5290629284946428a2a1850d03270819344149920c4c4c511403140e561032a88295240ca620a5290928d079434340c70b081954414a9206531052948494683ca1a188048640000000054321760576321404c50796181cac206551052a48315140ca620a5290629284946428a2a1850d0d03282c206551052a48315140ca620a5290629284946428a2a1850d0c40303140e561032a88295240ca620a5290928d079434340c70b081954414a9206531052948494683ca1a1880a8 (by decide +kernel)
-- 124 nodes, 3424 bits
def B5 : Box := ⟨[162, 176, 196, 200, 208, 224],0x0000000000000000000000060116166800010116011616680116166814484000,0⟩
theorem H5 : Closed B5 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcd141e6877f331bf994dfcc941e6477f319bf98adfcc4a1261b7f30b0e9830000000054763210675432104e000000000a8ec6420cea864209a00000000151d8c8419d50c8413241a58a0d2c282958424aa41a5490c2a28194c414a520c5250928c85145430a1a064e1032688293241898a064b105254831292942530c507961414ac2125520d2a48615140ca620a5290629292848a1490c2a28194c414a520c5250928c85145430a1a188078700000000054763120675342104d000000000a8ec6240cea684209920d2c507961414ac2125520d2a48615140ca620a5290629284946428a2a1850d03270819344149920c4c4c511403141e585052b084954834a9218545032988294a418a4a4a122852430a8a065310529483149424a32145150c28686201c1a00000000019508c41d9508c4132000000002a190bb02bb190a026283cb0a0a561092a906952430a8a0653105294831494942450a48615140ca620a5290629284946428a2a1850d0c40303141e585052b0849540000000054320761573621404a48615140ca620a5290629292848a1490c2a28194c414a520c5250928c85145430a1a1880d8 (by decide +kernel)
-- 146 nodes, 4544 bits
def B6 : Box := ⟨[162, 196, 200, 208, 224],0x0000000000000000000000060116166800010116011616680116166814484880,0⟩
theorem H6 : Closed B6 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1000000000032154075632140545bf9a1dfccc6fe6537f325bf991dfcc66fe62b7f313bf986dfcc2c3a60e0f2e10b96886cb243a58a1d2c282958424aa2185490c2a28894c450a52285251828c8c145430a1a1880d0a10000000000453201764532105300000000000a84620eca84620a537f325bf991dfcc66fe62b7f313bf986dfcc2c3a60c000000001518c8419d50c8413820a5a1092c800000000a8ec6420cea864209890c2c282958424aa41a5490c2a28894c834a52285260d28c8c145834a1a064e103268829324149898c6a6052430a8a22532152948a149cfca32305161d28600938388e460948a14900000000765423107654231048c8c145874a1a18806062430b0a0a561092a8000000000c8a6402ec8a64209490c2a28894c0000000054763102674352104948a149cfca32305161d28600938388e4408d0e945874a1a1880284a450a4c3a5191828a8a1430109898a681845455503092000000000ca84620eca846209195828b0e943431017125bf991dfcc66fe62b7f313bf986dfcc2a1860e0f2e083168428b221858a1e2c282958424aa45a5490c2a29214a450a4c5a5191828a861430109494a581845455904094000000000c8a6402ec8a64029256828cac145430a1a1880a8910000000000543120765342105180000000000a86240eca68420a28000000000150c481d94d08414480000000002a11883b2a118828600000000005423107654231050b0e983430b82285a1182c90e962874b0a0a561092a90e952430a8a22531327c2c41c190060 (by decide +kernel)
-- 145 nodes, 4755 bits
def B7 : Box := ⟨[194, 196, 200, 208, 224],0x0000000000000006000101160116166800010116011616680116166816686880,64⟩
theorem H7 : Closed B7 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x80000000001aa1083b2a18902c2cfce0c1e6c2173510d9a4874d143c68627331159948b4c945c646333191a98a8d8c4c7261a3a30b1e18340c9c2064d1052648313140c9620a4a9062528492642892a1848c8c206860efe6c37f351bf9a4dfcd141e6877f331bf994dfcc941e6477f319bf98adfcc4a1261b7f30bbf983cfcb867e5a33f2c99f96283cb0e7e5633f2a99f95283ca8a065310529483149424a32145150c2868193840c9a20a4c9062628192c4149520c4a50924c83125258b580e19f968cfcb267e58a0f2c39f958cfcaa67e54a0f2a28194c414a520c5250928c85145430a1a064e1032688293241898a064b105254831294249320c49495055c3400000000032a11883b2a11882640000000006534210765431204c5079610000000006543201764532104b0000000000ca84620eca8462095000000000194d0841d950c4812941e545032988294a418a4a125190a28a8614343101e1600000000000a86240eca68420aa00000000001508c41d9508c4152000000000029a1083b2a18902a2878d0efe6637f329bf992878c8efe6337f3150f189dfcc343c6161e3070797085cb44365921d2c50f161418ac2145510c2a50f151448a622852a1e2928c1464697981420000000000a86402ec8a6420a600000000001508c41d9508c414a000000000029a1083b2a18902920000000000543201764532105220000000000a86240eca68420a3000000000014d0841d950c4814500000000002a18903b29a10828900000000005423107654231050c0000000000a84620eca84620a1400000000014d0841d950c48141c190088 (by decide +kernel)
-- 117 nodes, 3767 bits
def B8 : Box := ⟨[176, 200, 208, 224],0x0000000000000000000101160116166800010116011616680116166816686800,3⟩
theorem H8 : Closed B8 := scan_sound (outs := [B2,B3]) (List.forall_mem_cons.mpr ⟨H2,(List.forall_mem_cons.mpr ⟨H3,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x8000000000010a183ab219082b0001950001290000000000010c805d914c8414c0000000000021900bb229908294000000000031054275326410519bf98a85cc4efe61b7f30bbf98340cb8000000002a1bb09033a9a10826840cb220a589122c200000000a86ec240cea68420961032a88295289ca8a065310529483149004a323080606840cb220a58a172c2000000000ca86402ec8a6420961032a88295289ca8a065310529483149004a323080908adfcc36fe6177f30681970444b4206591112c48916140caa43c545032988294a40ca32320c2051519cc30c29095840caa242548000000001950c805d914c84128a06531052948194640ca2a28808086dfcc1c2e5a1032c888962430b0c4e561032a90e952414a520c5250928ca51454510090c51395840caa00000000032a1900bb229908252414a54f251914402441c1900208c00000000003210547432165050dbf985dfcc1a125c1112d088964444b1224586172b10d95440ca62125190a28a0814343100a0d10d964460b1230585092a90e9524a0a8a06531310c0828a8cf228620000000006453210765432014c2000000000ca86402ec8a64209622b2a8000000000ca86402ec8a642094a7a2a28194c424a32145153828686201e2160c8008434190038 (by decide +kernel)
-- 111 nodes, 4029 bits
def B9 : Box := ⟨[164, 200, 208, 224],0x0000000000000000000000160116166800010116011616680116166816606080,1⟩
theorem H9 : Closed B9 := scan_sound (outs := [B1,B0]) (List.forall_mem_cons.mpr ⟨H1,(List.forall_mem_cons.mpr ⟨H0,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x20000000000042860eac64820a900000000000d50841d950c48151000000000010aa183ab082192a1000000000043520176453210531bf994dfcc96fe6477f319bf98adfcc4a1261b7f30bbf9830000000005436210675432104e0819680000000005216430657214304c884962428b0a06561092a884952428a8a22531092948494686ca2a1250d0c405c4a000000000029a1083b2a1890292dfcc8efe6337f315bf989dfcc32146150c30707970418b42145910c2c50f16140cac212551092a485151448a48105191a5e0824a125190a28a861434310141220000000000a86240eca68420a3000000000014d0841d950c4814500000000002a18903b29a10828900000000005214307562143050c0000000000a42860eac42860a1400000000014d0841d950c48141c190060a20000000000034201764532105300032500024900000000000218903b29a10828c0000000000043120765342105140000000000420a86e6a42c80a1a1b30bbf983424b82225a21b2c88c162460b0a065621b2a884952428a8c36531112948914986ca3436515182868620222177f30684970444b42305921d2c48c1614a0aa2125490a2a31594c444a52645252568182a2125490a2a29514c4c9f020a2b814c444a52e05263928c8c145460a1a1880788383200310c00000000006420a8e86420caa0e0c800441c190048 (by decide +kernel)
-- 120 nodes, 5372 bits
def B10 : Box := ⟨[200, 208, 224],0x0000000000000116000101160116166800010116011616680116166816686880,67⟩
theorem H10 : Closed B10 := scan_sound (outs := [B9,B8,B6,B5,B4,B7]) (List.forall_mem_cons.mpr ⟨H9,(List.forall_mem_cons.mpr ⟨H8,(List.forall_mem_cons.mpr ⟨H6,(List.forall_mem_cons.mpr ⟨H5,(List.forall_mem_cons.mpr ⟨H4,(List.forall_mem_cons.mpr ⟨H7,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩)⟩)⟩)⟩) 20 _ 0x10000000000001320765342105900000000000048620eca84620b10016610000000000190aa03ab219082b00049500000000000a84620eca84620a9000e5100000000002a1900bb2299082980000000000542310765423105280000000000a86402ec8a6420a4b7f319bf98adfcc36fe60e0d0310466fe62b7f313bf986dfcc2efe60d052e000000000a8ec6240cea684209a1112c882962450b0800000002a3b189033a9a108258484aa20a549242a28194c414a520c5250528c8294340c9c20a4c906252021232340ca0a28194c414a520c5250528c8294343100d0d088964414b1228584000000019d50c805d914c8412c20a54a1e2a28194c414a520c5250528c8caa10184000000001950c805d914c8412c242551052a4000000000ca86402ec8a6420945032988294a418a4a0a519052868620262280000000001508c41d9508c41436fe60d0c2e10b96886cb243a58a272b1159548b4a920a5290928c8614343100b1070640162c0000000000010c481d94d08415400000000000211883b2a11882a40029440000000000086402ec8a6420a600000000000108c41d9508c414a0000000000021900bb2299082920000000000043120765342105180000000000086240eca68420a280000000000108c41d9508c4143000000000019082a3a190832a8383200110706401a3100065800000000000018903b29a1082a80009480000000000006402ec8a6420a60000000000000c805d914c8414a00000000000018903b29a10828c00000000000210437432165050c00000000006a8420eca86402a177f306000000000a86c420cea864209c000000000150d88419d50c84134230591182c48c1610000000005436210675432104b0941544a0a9250545302989814a4c0a4a305191828a8c1434310101070640042160c8008434190048 (by decide +kernel)
-- 116 nodes, 4944 bits
def B11 : Box := ⟨[168, 208, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H11 : Closed B11 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x10000000000001320756342105500000000000002640eac48620a900000000000090c05d914c8414c0000000000012180bb22990829400000000000431207563421051800000000006420a8e8642ca0a1b7f30bbf9830000000005432610675432104e0000000000a862c40cae684209a1032c8000000000ca84602ec8a6420961032a91994c444a52245251128c89145040a1a1880304c5c0a52e05267928d3d145550a1a1880688583200210d0640082600000000000090c05d9148c414a0000000000012180bb22899029200000000003541207563421051800000000006a8240eac68420a280000000001508c05d9148c41436fe60d032c88496242cb0a06560012a48194c444a52125191328a8a2010189032b0000000000ca84602ec8a4620949032989094a48ca4a225195228a8a200812a7928c8a201020e0d03104600000000001aa0903ab1a09028a000000000035412075634021513bf986dfcc2efe60d052e081968444b2212589212b081954414a920653121294b8149444a32a451514403c436fe6177f30681968444b2212589032b08195440ca620652903292932d8e191092c481954418a8a06531311c0828a065317029494ac0a1880000000019148c05d9148c052c2065500000000019148c05d9148c0528a06531702949114944ca3232c4104996ca32a451514403442800000000029a0903ab1a0902838320051140000000000084602ec8a4620a180000000000c84151d0c8419541c190008838320061280000000000006240eac68420a30000000000008410dd0c859414300000000001aa1083b2a1900a850000000000210543732106545070640042160c8008434190030 (by decide +kernel)
-- 122 nodes, 3682 bits
def B12 : Box := ⟨[146, 148, 152, 224, 224],0x0000000000000000000000000006166800010116011616680116166816684000,32⟩
theorem H12 : Closed B12 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x40000000000d50841d950c4814941e6477f319bf98adfcc4efe61b7f30bbf98383cb82065a1032c882962418b0c1e5620f2a90795283ca8a425312129491149424a32145142028686818c13000000000194d0841d950c4812500000000032299083b2a1900a49424a32145150c28686202c2477f319bf98adfcc4efe61b7f30bbf98340cb82065a1032c8829620000000054327610675432104b111954484a941e545212989094a488a4a125192228a101434340c90a89095283ca8a425312129491149424a3244514202868681941600000000019508c41d9508c412a24254a0f2a29094c484a52445250928c8d370a145212989094a488a4a425191a760824a125196828ab21434310141180000000000a68420eca86240a2b7f313bf986dfcc2efe60d062e081968418b0c4e561222a91395283ca8a425312129491149424a32445156428686201215000000000194d0841d950c4812941e545222989214a488a484051919061428a425312129491149484a32445142028686818c13000000000194d0841d950c481252445242028c8d3b041257028cb4145590a1a1880888900000000005423107654231050c0000000000a84620eca84620a1400000000014d0841d950c48141c190040 (by decide +kernel)
-- 109 nodes, 3911 bits
def B13 : Box := ⟨[148, 152, 224, 224],0x0000000000000000000000000016166800010116011616680116166816686000,33⟩
theorem H13 : Closed B13 := scan_sound (outs := [B12]) (List.forall_mem_cons.mpr ⟨H12,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x80000000000121883b2a118829400092400000000006a8420eca68420a300000000000d50841d94d08414500000000002a11883b2a1188286dfcc18000000002a193082bb190a026289cac44e551212a51394c484a52425191564182c00000000032a11883b2a1188254484a945e545212989094a488a48405191a760824a125196828a8b368e14970298000000000ca68420eca6842092a7928cb21434310091070640082300000000000d50841d94d04814500000000001aa1083b29a010a89dfcc36fe6177f3068297040cb4206591052c490958484aa000000002a193b0833aa10982528b4a8a2253121294909494942450a400000000a864ec20cea84206945212989094a080a4a4ad02051444a624252970292909465c0a2ac850d0c4044436fe6177f3068196840cb2244561212a913952488a8a445312129491149484a3244515642868620141600000000019148c41d9508c052a45a54a0f2a21014c080a524452525681028a425312129491149495a0109292b40a1480000000019148c41d9508c0528c665312129489149444a32445142028686818c13170294911495c0a3234ec10499e4a32e05156428686201c21400000000014d0841d94d048141c1900288a00000000000423107654231050c000000000064a820eca42086a0e0c800441c190030 (by decide +kernel)
-- 61 nodes, 2087 bits
def B14 : Box := ⟨[140, 140, 152, 208, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606800,1⟩
theorem H14 : Closed B14 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6337f315bf986dfcc1a065c000000000150d88419d50c84134206591052c400000000a86ec420cea864209600000000150dd88419d50c8412a242548000000018841cd518c91d4412640e52a0729288946488a2a4850e0727081934348d470950b949444a32445152428686200a1292128d139434310070b000000000a86ec420cea84620951212a400000000c420e6a8c648ea20932232950b949444a32445152428686818a12a1729288946488a2c4e50d0d03142524251a2728686818c151212a4000000000420c6a8c648ea20930000000150c8421d91cc985412542e5251128c91145490a1a1880284a85ca4a225192228b1394343100509490946590a1a188078 (by decide +kernel)
-- 69 nodes, 1739 bits
def B15 : Box := ⟨[138, 148, 152, 208, 224, 224],0x0000000000000000000000000000066800010114011616680116164816486000,0⟩
theorem H15 : Closed B15 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe62b7f313bf986dfcc2efe60d052e08196840cb220a5880000000150dd88419d50c8412c242552252a507951484a62425292229284946484a2a2a0a3852490a8c46531212950b949444a32445152128686818c1312129491149484a324451524286862014161212a800000000a86ec420cea8426094a0f2a29094c484a544e5250928c909454541470a49215189ca62425292229290946469b850a31194c484a542e5251128c91145484a1a1a06304c484a542e5251128c91145484a1a1a06304c484a544e5252128c91145080a1a18801045590a1a188098 (by decide +kernel)
-- 132 nodes, 3606 bits
def B16 : Box := ⟨[140, 152, 208, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606800,1⟩
theorem H16 : Closed B16 := scan_sound (outs := [B14]) (List.forall_mem_cons.mpr ⟨H14,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x4002466fe62a17313bf986dfcc2efe60d032e0000000000a86c420cea864209a1032c882962418b0800000002a1bb10833aa1908258484aa242549222a31194c81ca540e5251128c91145490a1c0e4e103268691a8e12a1729288946488a2a4850d0c401826000000003b2299083b2a189024a85ca4a225192228a9214343100a0b090954484a944e544000000008414d1d9144dd881260000000343a299083b2a189024a85ca4a225192228a921434310050950b949444a32445162728686200c130000000001914c841d950c4812542e5251128cb8145590a1a1880a08adfcc36fe6177f30681970444b4206591052c4909580000000054376210675423104a890952488a8c465311129519949484a34365152128686818c1311129519949484a343651521286868192151212a491151488a62425292229292b408146132988894a4c0a4a425192228a909434310060988894a8cca4a425192228a909434310060988894a5c0a4a4251a7a28ab214343101110dbf98385cb420a58a272b115954484a94565312129492b408151212a513951484a624252924292909465a0a2a2cda38525c0a646a52914292889465c0a2a2cea204a9e4a32c850d0c402841c190020 (by decide +kernel)
-- 107 nodes, 3197 bits
def B17 : Box := ⟨[148, 152, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166816686000,1⟩
theorem H17 : Closed B17 := scan_sound (outs := [B15]) (List.forall_mem_cons.mpr ⟨H15,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x200000000006a8420eca84620a537f32507991dfcc66fe62b7f313bf986dfcc2efe60c00000000150d88419d50c841382065a1032c882962418b0800000002a1bb10833aa190825882caa65e54a0f2a29094c484a52445250928c91145490a1a188048540000000076453210765431204a507951484a62425292229284946488a2a4850d0c40282c000000000329a1083b2a11882540000000006453210765431204a507951484a624252a27292849468aca2c5a50d0c405c496fe6337f315bf986dfcc1a065c1032d081964414b1000000002a1bb10833aa190825882caa24254a232989094a484a304050d0d03182a24254a232989094a484a304050d0d0310262425292128c101434340c70b0000000000ca68420eca84620951212a50994c484a5242518202868681881312129490946080a1a1a06204c484a52425182028686819e23000245000000000029a1083b2a1188286dfcc1a185c1052c5139588acaa45a54a332989094a484a304050d0d0310262425292429290946080a2a2cea204a9e4a32c850d0c402841c190030 (by decide +kernel)
-- 88 nodes, 2580 bits
def B18 : Box := ⟨[152, 152, 208, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H18 : Closed B18 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1000000000021054374365210530000000000020a486e84ca620a50000000000041490dd0994c41466fe61b7f30a849700000000005436210675432104d081964484ac416550000000150e1d88419d504c8129250546232989094a88ca4a425192228a9094340c9620a4a8a9221824a425192228b139434310090a80000000d0ea86420eca8624094a0f2a29094c484a524252525091429456546232988894a8cca4a4251a1b28a909434340c60989094a8d8a4a425192228a9094343100409290946488a2c4e50d0c40242a45c546232988894a488a4a425192228a9094340c9a40e4c8c922041919244404c484a52445252128c8d37081322e29292b406146232988894a8cca4a425192228a909434310060988894a8cca4a425192228a909434310060991b149484a3234ec1049484a3244515642868620041150c4030434190020 (by decide +kernel)
-- 46 nodes, 1142 bits
def B19 : Box := ⟨[134, 148, 168, 208, 224, 224],0x0000000000000000000000000000006800010116011416600116146814686000,0⟩
theorem H19 : Closed B19 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30dbf985dfcc1a125c1032d000000000a86ec420cea84620991092c48516140cac206551052a48194c40ca52065251128c8914545100b0c884962428b0a42561032a88295240ca624252a272928194640ca2a2880405840caa20a549032989094a89ca4a065190328a8a20061250328c819454510040949114940ca3232c41049499ac10928894686ca2a288080 (by decide +kernel)
-- 151 nodes, 3617 bits
def B20 : Box := ⟨[148, 168, 208, 224, 224],0x0000000000000000000000000016166800010116011616600116166816686000,1⟩
theorem H20 : Closed B20 := scan_sound (outs := [B19]) (List.forall_mem_cons.mpr ⟨H19,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x3bf994dfcc96fe6337f315bf986dfcc18000000002a1b10833aa190827040cb4416591092c48195840caa20a549032988194a4992c70c88496281cac206551052a48194c81ca52065191440182c206551052a48194c484a52065191440182c206551052a48194c484a544e5250328c819454510040948894686ca2a28801046451010129bf99283cc8efe6337f315bf989dfcc36fe6177f306000000000a86c420cea864209c1032d084964424b1214586072b081954414a920c545032988294a81ca48025191840202c206551052a48315140ca620a52a27292009464610080b081954414a920c545032988294a89ca480251918400824a12519184054496fe6337f315bf986dfcc1c1a06208cdfcc56fe6277f30dbf985dfcc1a0a5c1032d088964424b140e561032a882952418a8a06532072950394940ca32065151440242c206551052a48315140ca624252a272928194640ca2a2880485840caa20a549062a28194c484a544e5250328c819454510040951394940ca3232c41049444a32a451514404845000486dfcc1a185c21b2c88496289cac20a549032991394a40ca3228802858414a9206532352948a149444a32a4515144010254f251914402441c190030 (by decide +kernel)
-- 90 nodes, 2494 bits
def B21 : Box := ⟨[134, 168, 208, 224, 224],0x0000000000000000000000000000006800010116011416680116146814686800,2⟩
theorem H21 : Closed B21 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30dbf985424b82225a00000000150dd88419d508c4132000000002a1bb10833aa0990262460b0800000002a1bb10833aa118825840caa20a5480000000150dd88419d508c41262225293029288946448a2a2250d032588292a42892a5848c8d032024a4cf20849444a322451554286862018191182c29095840caa2425322729288946448a2a18801849444a34f25150c40182c206552132988894a4c0a4a225191228a889434310060988894a8cca4a225191228a88943431006098b8149444a34f45150c4030436fe6177f30684970444b4436591182c48c16189cac206552332989094a89ca4a225191128a8b3a8812800000001d914c841d950c80524a225191228a101434310080b0819548cca62225291229288946448a282050d0c4018262e05297029288946448a2a3050d0c403c42c190010 (by decide +kernel)
-- 72 nodes, 1702 bits
def B22 : Box := ⟨[148, 152, 176, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166816686000,1⟩
theorem H22 : Closed B22 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f329bf992dfcc66fe62b7f30dbf98381cb82065a1032c88296281cac416552072a50395140ca620a5290629284946428a2a2c9a385240ca620a5290928c8614343100b0e08196840cb220a58a072b10395481ca92065310529484946430a1a1880305481ca940e545032988294a418a4a125190a28a861434310080a48194c414a52125190c28686200e160000000001914c841d9508c412a41a54a0d2a28194c414a520c5250928c851454593470a50795140ca620a5290629284946428a2a1850d0c4020292065310529484946430a1a188088 (by decide +kernel)
-- 140 nodes, 3542 bits
def B23 : Box := ⟨[140, 176, 208, 224, 224],0x0000000000000000000000000000166800010116011616600116166016606880,5⟩
theorem H23 : Closed B23 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f319bf98adfcc1a065c00000000150c9d8415d8d084134206591112c50395840caa40e549032988294a40ca322880305840caa24254a272a28194c414a520c5250328c819454510070a48194c414a52065191440243422258a072b08195481ca920653105294819464510060b081954484a920653105294819464510060b090952488a8a0653105294831494658840a28194c414a520c52514401429206531052948a20142337f315bf989dfcc36fe6177f306819700000000054327610576342104d081964414b1224586072b081954414a940e545032988294a418a48025191840202c206551052a51395140ca620a529062920094646100c0d088964444b1224586172b10f15140ca620a52906292849464610070c30395840caa20a54a072a28194c414a520c5240128c8c2010161032a88295289ca8a065310529483149004a3230804058484aa24254a2b2a28194c40ca52065252561182a00000000032299083b2a18902528b8a8a065310529483149424a323080285140ca620a5290629284946461012115bf98385cb443a58a272b08195489ca920a5290328c8a200a160000000001914c841d95040c92920a52914401841c190018 (by decide +kernel)
-- 104 nodes, 2644 bits
def B24 : Box := ⟨[148, 148, 200, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166016686080,1⟩
theorem H24 : Closed B24 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcca6fe64b7f319bf98adfcc36fe60c000000001518c8419d50c841382065a0000000001518c8419d50c84132212588000000001518c8419d50c8412c4165520b2a50595182ca6242529222928494682ca2a5050e0b270819344149920c4c4c521302941653121295059464a0a1a064e10326881932318cc70989094a82ca34165152828705938388e4408c941434310060a9069528aca8e7e5312129491149424a3456515282870393840c9a20a4c9062626290880e103268829324189898a4260528aca8c465312129491149424a3456515282868193840c9a2064c9032626290941312129491149424a34565152828686201014a132989094a88ca345650d032708193440c9918c66384c484a567e51a1b28a9414340c9c1c47220468aca1a1880204c484a545251a2b28a9414382c9c1c4720838388e4408d159454a0a1a188018468aca1a188088 (by decide +kernel)
-- 58 nodes, 1722 bits
def B25 : Box := ⟨[134, 148, 200, 208, 224, 224],0x0000000000000000000000000000006800010116011616680114146014686080,0⟩
theorem H25 : Closed B25 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30d15985dfcc1a125c1032d0000000000a8c6420cea86420991092c485161484ac000000002a3b190833aa1908254484a92505440000000151d8c8419d50c8412624252922293149468aca2a5050e0b270711c820e0e239102345651528286862012151212a5159510000000054762310675342104988894a488a4e7e51a1b28a9414340c9c1c472204686ca2c5650d0c4018262425292229315946488a2a5050d0a24a4a100410d0c401024c3251a2b28a941434049c1c4720838388e41070711c8811a2b28a9414343100308d159455a0a1a188090 (by decide +kernel)
-- 52 nodes, 1498 bits
def B26 : Box := ⟨[146, 148, 200, 208, 224, 224],0x0000000000000000000000000006166800010116011616680116164016684080,0⟩
theorem H26 : Closed B26 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f325bf991dfcc66fe62b7f313bf986dfcc2efe60c000000001518c8419d50c841382065a1092c884962428b08000000002a3190833aa19082580000000054763210675432104a9069528aca8a425312129491149424a3250515282870393840c9a20a4c9062626290880e103268829324189898a4260528aca8a425312129491149424a325051528286862012150000000001914c841d950c4812945c545212989094a488a4a125192228a8ab2061250928d159458b4a1a1880b8 (by decide +kernel)
-- 119 nodes, 2773 bits
def B27 : Box := ⟨[148, 152, 200, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166016686000,1⟩
theorem H27 : Closed B27 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf994dfcc96fe6337f315bf986dfcc18000000002a3190833aa190827040cb4206591052c50395881caa40e54a072990394a484a324850e0727081934414992064b105254531596152072a50395181ca640e52a0729284946488a2a4850e07270819344149920c4c4c521302940e5320729490946490a1a1a06204c484a52425192428686200e1620b2a90595282ca624252a0b28d1394381c9c2064d1052648192c4149514c565854cbca941e546232989094a488a4a125192228a9214381c9c2064d1052648313131484c0a51194c484a524251a27286868188131212949094689ca1a18803054834a941e5473f2989094a488a4a125192228a9214381c9c2064d1052648313131484c0a50795188ca62425292229284946488a2a4850d0d0318262425292229284946488a2a4850d0c402029426531212949094689ca1a1a06204c484a524251a27286868188131212949094689ca1a188088 (by decide +kernel)
-- 82 nodes, 2498 bits
def B28 : Box := ⟨[134, 164, 200, 208, 224, 224],0x0000000000000000000000000000006800010116011616680114146814606080,0⟩
theorem H28 : Closed B28 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30d0d985dfcc1a125c1112d000000000a8ec6420cea864209900000000151d8c8419d50c84131230585032b000000000a8ec6420cea86420951092a4851510000000054763210675432104988894a448a4c3251a1928a8c14382c9c1c4720838388e4408d0d945460a1a188068640000000054763210675431204c48c16140cac000000002a3b190833aa1890254424a921454545111831230585032b105954424a92145460b2988894a448a4c1651a0b28a8c14340c9c1c4725054424a9214546132988894a448a4e7e51a1b28a8c14340c9c1c472384c444a52245261928d0d945460a1a064e0e239102343651518286862012151092a4851510000000006542310765342104988894a448a4c3251a1928a8c1434049c1c4720838388e41070711c8811a1b28a8c14343100308d0d945460a1a188090 (by decide +kernel)
-- 77 nodes, 1863 bits
def B29 : Box := ⟨[148, 164, 200, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166016606080,1⟩
theorem H29 : Closed B29 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6537f325bf98cdfcc56fe61b7f306000000000a8c6420cea864209c1032d105964424b12065620b2a88495282ca622252a0b28c8c14340c9c2064d10326463198e131112950594682ca2a3050d03270711c8811918286862012191092c48195882caa21254a0b2988894a82ca343650d032708193440c9918c66384c444a541651a0b28a8c14340c9c1c472204686ca1a18803054424a9426531112950994686ca1a064e10326881932318cc70988894acfca34365151828681938388e4408d0d9434310040988894a864a34365151828681938388e4408d0d945460a1a1880184686ca1a188088 (by decide +kernel)
-- 134 nodes, 2988 bits
def B30 : Box := ⟨[148, 176, 200, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166016686000,1⟩
theorem H30 : Closed B30 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcca6fe64b7f319bf98adfcc36fe60e072e08196882cb221258a072b10595481ca940e545032988294a418a4a125190a28a8614381c9c2064d1052648313140c961645a685240ca620a5290928c8614343100b0e08196882cb221258a072b10395481ca92065310529484946430a1a1a06385882caa41654a0b2a28194c414a520c5250928c85145430a1a1a06405240ca620a5290928c861434340c90c88496281cac40e552072a48194c414a52125190c2870393840c9a20a4c9032588292a298acb0a90395281ca8a065310529483149424a32145150c2870393840c9a20a4c906262629098149032988294a424a321850d0c401c2c4165520b2a50595140ca620a5290629284946428a2a1850e07270819344149920c4c4c52130292065310529484946430a1a18803054834a941a545032988294a418a4a125190a28a8614381c9c2064d1052648313131484c0a50795140ca620a5290629284946428a2a1850d0c4020292065310529484946430a1a188088 (by decide +kernel)
-- 123 nodes, 2887 bits
def B31 : Box := ⟨[164, 176, 200, 208, 224, 224],0x0000000000000000000000160116166800010116011616680116166816606000,1⟩
theorem H31 : Closed B31 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6937f345bf998dfcca6fe64b7f319bf98adfcc36fe60e072e10396882cb240e58a072c28195881caa40e54a072a28194c414a520c5250928c85145430a1c0e4e103268829324189898a22806240cac416551092a48194c414a52125190c2868620161c2072d10396481cb1206562072a90395240ca620a5290928c8614381c9c2064d1052648192c41495212498042464681a0192072c50396140cac40e552072a50395140ca620a5290629284946428a2a1850e07270819344149920c4c4c5114031206562072a90395240ca620a5290928c861434340c60a88495240ca620a5290928c8614343100a0d0000000000c64a820eac846209900000000150c9d8415d8c85013141e585032b105954424a9214545032988294a418a4a125190a28a861434340c90a884952428a8a065310529483149424a32145150c286862018189032b105954424a92065310529484946430a1a1a063054424a92065310529484946430a1a1880a0 (by decide +kernel)
-- 82 nodes, 1926 bits
def B32 : Box := ⟨[134, 176, 200, 208, 224, 224],0x0000000000000000000000000000006800010116011614680114146814686800,2⟩
theorem H32 : Closed B32 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30dbf985424b82225a00000000150c9d8415d8c904132212589182c30395882caa21254a272a28194c414a52125190a28a849434340c90b105954424a9416545032988294a424a321451509286868190151092a51715140ca620a5290928c85145424a1a064d105264831250109191a06505140ca620a5290928c85145424a1a18806064878b0a42561212a91395140ca62125190a28a86200c1620b2a88495282ca8a065310529484946428a2a1250e0b27081934414992064b10525455159a151092a51595140ca620a5290928c85145424a1a188040548b8a8a065310928c8d37061450329884946428a2a188060 (by decide +kernel)
-- 61 nodes, 1371 bits
def B33 : Box := ⟨[152, 176, 200, 208, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H33 : Closed B33 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6637f329bf98cdfcc340e5c2072d08196481cac40e55103298849464310070e10396840cb240e562072a88194c424a321880306840cb240e562072a88194c424a321880205881caa40e549032988294a424a321850e0727081934414992064b105254531596152072a50395140ca620a5290629284946428a2a1850e07270819344149920c4c5032588292a4189494a42785240ca620a5290928c861434310060a88194c424a32188058 (by decide +kernel)
-- 102 nodes, 2390 bits
def B34 : Box := ⟨[176, 196, 200, 208, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686000,1⟩
theorem H34 : Closed B34 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f361bf9a8dfcd26fe68b7f331bf994dfcc96fe6337f315bf986dfcc1c0e5c2072d105964cfcb140e5620b2a99f95240ca620a5290928c8614340c9c2064d1052648192c41495212498042464610241c2072d19f964cfcb140e5633f2a99f95240ca620a5290928c8614340c9c2064d1052648192c41495212498042464681a21a000000000194d0841d9508c413267e58a0f2c39f958cfcaa67e54a0f2a28194c414a520c5250928c85145430a1a064e1032688293241898a064b105254831292942530c503958cfcaa67e549032988294a424a321850d0327081934414992064b10325453159816000000000194d0841d9508c412a67e54a0f2a28194c414a520c5250928c85145430a1a064e1032688293241898a064b0b22d34292065310529484946430a1a1880b0 (by decide +kernel)
-- 63 nodes, 1787 bits
def B35 : Box := ⟨[162, 196, 200, 208, 224, 224],0x0000000000000000000000060116166800010116011616680116166814484880,0⟩
theorem H35 : Closed B35 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe68b7f343bf998dfcca6fe64b7f323bf98cdfcc56fe6277f30dbf985874c18000000002b2190833aa19082700000000005643210675432104d0000000000ac86420cea864209933f2c50e961414ac2125533f2a486151444a667e529142939f946460a2c3a50d03270819344149920c4c5032588292a41894a124990924a861232308160c50e961414ac2125533f2a486151444a667e529142939f946460a2c3a50d03270819344149920a4c40125859169a1490c2a28894c0000000006542310765342104948a14900000000065342107654231048c8c145874a1a1880d8 (by decide +kernel)
-- 158 nodes, 4930 bits
def B36 : Box := ⟨[196, 200, 208, 224, 224],0x0000000000000016000101160116166800010116011616680116166816686880,65⟩
theorem H36 : Closed B36 := scan_sound (outs := [B35,B34]) (List.forall_mem_cons.mpr ⟨H35,(List.forall_mem_cons.mpr ⟨H34,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x40000000000d50841d9508c416267e70b3f3839f9b0cfcd467e6933f3450f1a1cfccc67e6533f32517191cfcc667e62a363139f9868e8c2c7860d03270819344149920c4c5032588292a41894a124990a24a8612323081b1840032c00000000001508c41d94d084154000000000029a1083b2a11882a4000945bf998dfcca6fe64b7f319bf98adfcc36fe60c000000001590c8419d50c841380000000002b2190833aa190826840cb220a58a072b19f954cfca967e5333f29490946490a1a064e1032688293240c9620a4a90324c4c911a1633f2a99f952cfca667e5292128d1394340c9c2064d1052648192c40c9514c565854cfca944e5473f2989094a89ca4a425192228a9214340c9c2064d1052648313131484c0a4000000000ca84620eca684209300000000019508c41d94d08412524251a2728686202426000000000014d0841d9508c414a6fe64b7f323bf98cdfcc56fe6277f30dbf9858b4c18000000002b2190833aa1908270414b4212590000000001590c8419d50c84131218584000000001590c8419d50c8412c0000000002b2190833aa1908254cfca945a545212999f94a490a4e7e5192828b1694340c9c2064d1052648313140c961645a68528b4a8a425333f29492149cfca345a5162d2868193840c9a1a46a384a490a4c5a51a3628a9214340c9c20c4c50525486123230808092000000000ca68420eca8462091800000000194d0841d9508c4122c5a50d0c405c4900000000002a11883b29a10828c0000000000542310765342105140000000000a68420eca84620a1a3c30686170450b42305921d2c5139588acaa45a54a332991a94a8e4a347850d0c403041c190068 (by decide +kernel)
-- 131 nodes, 3933 bits
def B37 : Box := ⟨[164, 200, 208, 224, 224],0x0000000000000000000000160116166800010116011616680116166816606080,1⟩
theorem H37 : Closed B37 := scan_sound (outs := [B28,B29]) (List.forall_mem_cons.mpr ⟨H28,(List.forall_mem_cons.mpr ⟨H29,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x2000000000064a820eac64820a937f345bf9a1dfccc6fe6537f325bf991dfcc66fe62b7f313bf986dfcc2efe60c000000001518c8419d50c841380000000002a3190833aa19082680000000003265410657214304c8000000000c8a6420eca8624098a1e2c281958424aa2125490a2a28894c444a52245250928c8c145460a1a1880d8a2dfccc6fe6537f325bf98cdfcc56fe61b7f306000000000a8c6420cea864209c0000000001518c8419d50c84134206591052c48195840caa212549032988894a40ca3228808898001929bf992dfcc8efe6337f315bf989424c36fe6177f306000000000a8c6420cea864209c1052d0849640000000054763210675431204c48616140cac212551092a485151424a62225290928c84945460a1a18805862430b0a065620b2a884952428a8c16531092948494682ca2a1250d032708193440c992064c4c521302a2125490a2a29094c424a521251a2b28a849434310080a884952428a8a4253109294849468aca2a1250d0c4014262225290928d1d145424a1a18801045560a1a1880b0920000000000542310765342105180000000000a84620eca68420a28002436fe60d0c2e08a168460b243a58a2b2a8849528aca622252a2b28c8c1434310060a8849520000000006542310765342104988894a9e4a323050d0c402c41c190048 (by decide +kernel)
-- 123 nodes, 3403 bits
def B38 : Box := ⟨[152, 200, 208, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H38 : Closed B38 := scan_sound (outs := [B27]) (List.forall_mem_cons.mpr ⟨H27,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0xefe6637f329bf98cdfcc30000000002a3190833aa19082700000000005463210675432104d08196481cac40e55207298909464310040b10395481ca940e5320729490946490a1c0e4e1032688293240c9620a4a8a62b2c2a40e54a072a30394c81ca540e5250928c91145490a1c0e4e1032688293241898a064b1052548312929484f0a50394c81ca5242519242868681881320729503949484a3244515242870393840c9a20a4c906262631a921292128c921434310060a8000000000ca84620eca684209312128c8620162600024a00000000002a11883b29a10828cdfcc36fe615092e08896840cb22425620b2a8909524a0a8c46531212959f949484a3244515212870393840c9a20a4c9032588292a2a8ac507081934414992064b10525455159c151212a51595188ca622252a332929094686ca2a4250d0d03182624252a3629290946488a2a4250d032588292a2a488609290946488a2a4250d0c40242a45c544000000019d508c41d94d08412645c5252128c8d37081440000000019508c41d94d08412600000000032a11883b29a108249484a3244514202868620041150c4030434190020 (by decide +kernel)
-- 115 nodes, 3553 bits
def B39 : Box := ⟨[148, 200, 208, 224, 224],0x0000000000000000000000000016166800010116011616680116166016686080,1⟩
theorem H39 : Closed B39 := scan_sound (outs := [B25,B26,B24]) (List.forall_mem_cons.mpr ⟨H25,(List.forall_mem_cons.mpr ⟨H26,(List.forall_mem_cons.mpr ⟨H24,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x2005250006496fe6337f315bf986dfcc1a065c1032d0000000000a8c6420cea86420991092c4000000000a8c6420cea864209600000000151d8c8419d50c8412a24254a132989094a88ca345650d032708193440c9918c66384c484a567e51a1b28a9414340c9c1c47220468aca1a18803054484a900000000032291883b29a10824c484a567e51a1b28a9414340c9c1c472204686ca2c5650d0c400c2325050d0924c4a100410d0c400421a1880788cdfcc56fe6252130dbf985dfcc1a0a5c1032d088964424b10000000002a3190833aa1908258484aa000000002a3b190833aa1890252490a8a425312129491149424a324251514286829384149898a423049424a32425162d286862010149242a200000000a8ec6420cea862049312129491149484a3234dc28510000000006452310765341204989094a000000000645231076534120492909468e8a2a5050d0924c4c100410d0c40082280000000032291883b29a09024343101311400121b7f3068617086cb221258a272b1159548b4a946653121295199464a0a1a1249894200821a1880204c484a52285252128c941454a0a1a1249898200c22a2cea204a9e4a32d050d0c402c41c190030 (by decide +kernel)
-- 111 nodes, 2805 bits
def B40 : Box := ⟨[140, 168, 208, 208, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606800,1⟩
theorem H40 : Closed B40 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf98cdfcc56fe61b7f3068197081cb4000000002a3b190833aa1908264444b140e561032a88295281ca640e5291128c8a14381c9c2064d20726463198e1320729503949444a3224515142870393840c9a1a46a384a444a322850d0c402834000000002a3b190833aa1188264444b1000000002a3b190833aa118825840caa20a54a132990994a444a342e50d0d03102667e52a1729288946448a2a2850d0d03142522251a17286868192191112c50395840caa20a54a072990394a444a342e50e072708193481c9918c66384c81ca540e5251128c89145450a1c0e4e103268691a8e1291128d0b9434310070b081954414a9426532132948894685ca1c0e4e1032690393281c9898c661032318cc70999f94a85ca4a225191228a8a14381c9c2064d0d2351c2522251a17286862008132152950b949444a3224515142870393840c9a1a46a384a85ca4a225191228a8a1434310050948894685ca1a188078 (by decide +kernel)
-- 102 nodes, 2446 bits
def B41 : Box := ⟨[168, 168, 208, 208, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H41 : Closed B41 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f351bf9a4dfccc6fe6537f319bf9860000000005463210675432104e000000000064ca820cae684209a2072c90396281cac206551052a50394c81ca5416519142870393881c9a40e4c9032588292a4249321848c8d03403240e58a072c30395840caa20a549062a30394c81ca540e5250928c89145450a1c0e4e2072690393281c98a064b10525483129424932144949505543140e561032a88295281ca640e5291128c8a1434340c40990394a81ca4a225191228a8a14381c9c40e4d1052650393140c9620a4a906252829264149191a06704a444a322850d0c40243240e561032a90394c444a321880205840caa40e5320729488946450a1c0e4e10326903932318cc70990394a81ca4a225191228a8a14381c9c2064d10526503931318cc909488946450a1a1880204c444a32188068 (by decide +kernel)
-- 93 nodes, 2329 bits
def B42 : Box := ⟨[164, 168, 208, 208, 224, 224],0x0000000000000000000000160116166800010116011616680116166816686000,1⟩
theorem H42 : Closed B42 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf9a4dfcd16fe6637f329bf992dfcc66fe62b7f30dbf9830000000005463210675432104e10396881cb240e589032b081954414a940e5320729505946450a1c0e4e2072690393240c9620a4a90924c861232340d00c90396281cb0a06561032a882952418a8c0e5320729503949424a3224515142870393881c9a40e4ca072626288a0189032b081954414a940e5320729488946450a1a1a06204c444a5222519142868620141a0000000001914c841d9508c4132000000002a3b190833aa109826283cb0a06561032a882952418a8c265311129489149424a32245151428686818c1311129489149424a322451514286862018189032b081954414a9426531112948894685ca1a1a06204c444a522251a172868681881311129488946550a1a1880a0 (by decide +kernel)
-- 101 nodes, 2411 bits
def B43 : Box := ⟨[164, 200, 208, 208, 224, 224],0x0000000000000000000000160116166800010116011616680116166816606080,1⟩
theorem H43 : Closed B43 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6937f345bf998dfcca6fe64b7f319bf98adfcc36fe60c000000001590c8419d50c841380000000002b2190833aa190826882cb267e589032b105954424a967e531112959f946460a1c0e4e1032688293240c9620a4a90924c021232340c707081934414992064b1052548492643091918408064cfcb1436585032b19f954424a92145473f2988894a448a4a1251a1b28a8c14381c9c2064d10526483131314444070819344149920c4c4c51140312065620b2a884952cfca622252b3f28d0d94340c9c2064d1032648192c40c9514c565854424a967e531112959f94686ca1a064e10326881932318cc70988894acfca3436515182870393840c9a20a4c9032588292a4249320c494042464681900e1032688293240c9620a4a90924c851254249191840584686ca1a1880a0 (by decide +kernel)
-- 55 nodes, 1303 bits
def B44 : Box := ⟨[168, 200, 208, 208, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H44 : Closed B44 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6a37f349bf998dfcca6fe6337f30c000000000ac86420cea864209c2072d10396481cac206552072988894681c9c2064d1032588492623080a0d19f964cfcb140e561032a882952cfca667e5291128c8a14381c9c2064d1052648192c41495212498042464681a0192072b08195481ca622251a072708193440c962124988c20202c2065533f2999f94a444a322850e07270819344149918c66384c444a32188068 (by decide +kernel)
-- 52 nodes, 1312 bits
def B45 : Box := ⟨[176, 200, 208, 208, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686800,3⟩
theorem H45 : Closed B45 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcd86fe6a37f349bf998dfcca6fe6337f30d0397081cb440e592072b10395440ca621251a072708193440c962124988c202c3840e5a2072c90395881caa2065310928d0393840c9a2064b10924c4610141a20b2c99f96281cac4165533f2a48194c414a52125190c2870393840c9a20a4c9032588292a4249300848c8d03403200000000032a08193b2299082580000000006541032764532104a88194c424a32188070 (by decide +kernel)
-- 153 nodes, 3961 bits
def B46 : Box := ⟨[176, 208, 208, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686880,7⟩
theorem H46 : Closed B46 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf9b0dfcd46fe6637f3198797081cb440e561032990393840c962064710121c8110d41085b0700000100e00000402c2c08040580000100d0d430101a0000040383a0e040700000407081cb440e561032988620081c2072d10396481cac40e55103298849464310060d0000000000ca82064ec8a6420961032988620102c37f351bf9a4dfccc6fe6537f319bf98681cb840e5a2072c90395840caa2065310928c86200e1c2072d10396481cac20655103298849464310060d10596481cb140e586072b081954414a920c545032988294a418a4a125190a28a8614381c9c40e4d2072650393140c9620a4a906252849264289292a0aa86281cac206551052a48194c414a52125190c286862012192072b08195440ca62125190c40102c206551032988494643100d1500000000000a82064ec8a6420a637f319bf98adfcc1a065c2072d081964444b140e561032a90395281ca8a06531052948314940ca3206516072708193481c992064b0b22d2c2920653105294819464510090d088962838b0c0e561032988294a418a4c0e4e1032588292a418949326448610000000067541032764532104b10695240ca620a52906292829388349919262305240ca620a529062928a200e18800000000195040c9d914c8412c00000000032a08193b22990825240ca620a529144028464190020 (by decide +kernel)
-- 146 nodes, 4146 bits
def B47 : Box := ⟨[168, 208, 208, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H47 : Closed B47 := scan_sound (outs := [B40,B42,B41]) (List.forall_mem_cons.mpr ⟨H40,(List.forall_mem_cons.mpr ⟨H42,(List.forall_mem_cons.mpr ⟨H41,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x400a54000ca4dfccc6fe6537f319bf9860000000005463210675432104e10396840cb240e561032a90394c444a321880306840cb200000000032288193b22990825840caa40e532072948894685ca1c0e4e10326903932318cc70990394a81ca4a225191228a8a14381c9c2064d10526503931318cc90948894685ca1a1880204c444a342e5150c400823218805898dfcca6fe64b7f319bf98adfcc36fe60c000000001518c8419d50c841382065a20b2c88496240cac206551052a48194c40ca52225191440203221258800000000191440c9d9148c412c206551052a48194c484a544e5250328c81945451004094000000000c8a2064ec8a46209191440404a00048cdfcc36fe615092e0889680000000054763210675423104c800000000a8ec6420cea82640989182c200000000a8ec6420cea84620961032a8829520000000054763210675423104988894a8d8a4a225191228a8894340c9620a4a90624a831232340c809288946448a2c2e50d0c40303243c585212b081954484a644e5251128c89145040a1a064d1032588192626080508a86200c161032a90994c444a54665251128c89145444a1c0e4e10326903932328cc307081934404992024b1012548092640c92928402832328cc10646519921311129519949444a32245151128686200c1323629288946448a2a18801849444a3224515182868620041150c4030434190030 (by decide +kernel)
-- 139 nodes, 4193 bits
def B48 : Box := ⟨[140, 208, 208, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606880,5⟩
theorem H48 : Closed B48 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf98cdfcc56fe60d032e0000000000a8c6420cea864209a1112c4000000000a8c6420cea86420961212a50994c84ca526050e132708093240898a024b101254811294048e202469022328210b60e00000201c0000080585810080b0000080626319820c4c633081900000454bb2a19083b2a1900a31318cc10626319840c8c633142667e52a33292889468cca2a6050e0727081934348d420710593440499194660832328cc2068691a8e12a332868620061333f29519949444a3466515302870393840c9a1a46a10384049a2024c8ca33081a1a46a0834348d4709519949444a34665163328686200a129302868292a25080208686200210d0c402c466fe62b7f313bf986dfcc2efe60d032e0000000000a8c6420cea864209a1112c8889620000000005463210675421034c2000000000a8c6420cea86420961212a8909520000000005463210675421034a200000000a8ec6420cea864209333f29519949444a3260515302870393840c9a1a46a10384049a2024c8ca33081a1a46a0834348d4709519949444a34665163328686200c130000000001914c841d950c4812546c5251128c8d3b041251128d199454c0a1a0c4a50924c4c100610d0c400822cea50d0c4050456fe60e172d10e96289cac45a54a332991994a4c0a1a0a4a894200821a1880184c8d4a52285251128c981454c0a1a0c4a50924c4c1008115167510254f850d0c402041c190018 (by decide +kernel)
-- 154 nodes, 4670 bits
def B49 : Box := ⟨[200, 208, 224, 224],0x0000000000000116000101160116166800010116011616680116166816686880,67⟩
theorem H49 : Closed B49 := scan_sound (outs := [B39,B38,B37,B32,B30,B33,B31,B36]) (List.forall_mem_cons.mpr ⟨H39,(List.forall_mem_cons.mpr ⟨H38,(List.forall_mem_cons.mpr ⟨H37,(List.forall_mem_cons.mpr ⟨H32,(List.forall_mem_cons.mpr ⟨H30,(List.forall_mem_cons.mpr ⟨H33,(List.forall_mem_cons.mpr ⟨H31,(List.forall_mem_cons.mpr ⟨H36,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) 20 _ 0x40000000000090c41d94d084164003cc4000000000032541075643210561bf9a8dfcd26fe6637f329bf98cdfcc340e5c2072d10396481cac20655103298849464310070e0000000000c8a4620eca684209a00000000150c9d8415d8c90413240e58a072c30395840caa20a549062a28194c414a520c5250928c85145430a1c0e4e1032688293241898a064b105254831294249320c4949505543140e561032a88295240ca620a5290928c861434310090c90395840caa2065310928c862008161032a88194c424a32188068a800694800b2600124a6fe6337f315bf986dfcc1a065c2072d081964444b140e561032a90395281ca8a06531052948314940ca32065160727081934414992064b1052540092626080d0a48194c414a520651914402434206591112c50395840caa242549032988294a40ca322880305840caa24254a272a28194c414a520c5250328c819454510070a48194c414a520651914403846001c868320071600000000000084620eca68420aa000a52000c980009280000000000084620eca68420a337f30dbf985424b82225a0000000001518c8419d50c84132230585212b0000000000a8c6420cea86420950000000001518c8419d50c409288000000002a3190833aa190824c5c0a48000000019083b2a2a190bb02468e4a2a188010468e4a2a18806886dfcc2efe60d092e08896886cb2230589182c2000000000a8c6420cea864209622b2a8000000000a8c6420cea86240948000000001518c8419d50c40928c6653170294b81498e4a3474515182868620222160c8008434190048 (by decide +kernel)
-- 132 nodes, 4060 bits
def B50 : Box := ⟨[208, 208, 224, 224],0x0000000000010116000101160116166800010116011616680116166816686880,71⟩
theorem H50 : Closed B50 := scan_sound (outs := [B48,B47,B46,B43,B44,B45]) (List.forall_mem_cons.mpr ⟨H48,(List.forall_mem_cons.mpr ⟨H47,(List.forall_mem_cons.mpr ⟨H46,(List.forall_mem_cons.mpr ⟨H43,(List.forall_mem_cons.mpr ⟨H44,(List.forall_mem_cons.mpr ⟨H45,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩)⟩)⟩)⟩) 20 _ 0x10000000000010432764532105a19f9c8cfce267e6c33f3519f9a4cfccc67e6533f3199f98681c9c2064d103258849262308040708193440c962124988c20346467e7133f3859f9b0cfcd467e6933f3459f998cfcca67e64b3f3199f98acfcc367e60d0327081934414992064b105254849264309191840a0c40059600092a000e5200000000002a08193b229908298000000000054103276453210529bf98cdfcc56fe61b7f306819700000000005643210675432104d0000000000ac86420cea86420991112c4000000000ac86420cea86420960000000001590c8419d50c8412a24254b3f2999f94acfca346650e07270819344149918c66183840c9a20a4c8c6331c2667e52a33292889468cca2c6650e0727081934348d4207081934348d470959f9468cca2c6650e07270819344149919466183840c9a20a4c8ca33182347850d052548492625080308686201e2337f30dbf985424b82225a0000000001590c8419d50c8413243c585212b0000000000ac86420cea864209522e2a2000000000ac86420cea86420930000000001590c8419d50c40924e7e51a3928b0393840c9a2064b10924c831252308050708193440c962124990a24a46100a0e0e2390c23472515182868193440c962124990a24a8612323080708a86201a21a0c8024640014b00019500000000000082064ec8a6420a60002464190030 (by decide +kernel)
-- 106 nodes, 2690 bits
def B51 : Box := ⟨[176, 208, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686880,7⟩
theorem H51 : Closed B51 := scan_sound (outs := [B23,B22]) (List.forall_mem_cons.mpr ⟨H23,(List.forall_mem_cons.mpr ⟨H22,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x40000000000090c41d590c8415800000000000121883ab219082a80000000000103254743652105300032537f319bf98adfcc36fe60d032e10396840cb220a58a072b08195481ca940e545032988294a418a4a065190328a8a200e149032988294a40ca322880486840cb220a58a072b081954484a920653105294819464510060b081954484a944e545032988294a418a4a065190328a8a200e149032988294a40ca322880708cdfcc36fe615092e08896840cb240e562072a88194c424a32145150c40142c416551092a48194c414a52125190a28a829434340c70a88194c424a32145150c401c34206591212b09095489ca8a065310928c851454310060b105954424a9416545032988294a424a321451509286862010151092a51595140ca620a5290928c85145424a1a188040548b8a8a0653129680828a065310928c8514543100b10d064008260002464190020 (by decide +kernel)
-- 100 nodes, 3966 bits
def B52 : Box := ⟨[140, 208, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606880,5⟩
theorem H52 : Closed B52 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x4000000000084150dd0c99441466fe62b7f313bf986dfcc2efe60d032e0000000000a86c420cea864209a1112c888962448b08000000002a1b10833aa1908258484aa24254800000000150d88419d50840d2880000000010832a1b190baa024c0000000002106543632175404951b149444a3234ec1049444a34665157028686202822b7f3070b968444b10000000002a1b10833aa19082580000000005436210675421304a51994c8d4a52285251128c98145459d44094b81434310081070640062300000000000d50841d950c481456fe6277f30dbf985dfcc1a065c2172d088964444b1224586172b0000000000a86c420cea8462095000000000150d88419d5084c1290000000002a1b10833aa1081a518cca646a52a3629288946448a2a2850d0c404c44efe61b7f30bbf98340cb82225a1112c8889620000000005436210675421034c290958484aa24254800000000150d88419d50840d28a225311129488949444a32225151128686202421b7f30bbf983448b4222591112c4891610000000005436210675432104b0000000000a86c420cea8462095000000000150d88419d5084c1290000000002a1b10833aa1081a518cca62e052912292889465c0a2ae050d0c404042800000000029a1083b2a189028383200511400000000006a8420eca82064a0e0c800441c190018 (by decide +kernel)
-- 96 nodes, 2924 bits
def B53 : Box := ⟨[168, 208, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H53 : Closed B53 := scan_sound (outs := [B21,B20]) (List.forall_mem_cons.mpr ⟨H21,(List.forall_mem_cons.mpr ⟨H20,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x10000000000024310756342105500000000000048620eac48620a937f331bf994dfcc66fe61800000000150d88419d50c841380000000002a1318832b9a10826840cb2000000000188312a321ba90825840caa40e532072948894685ca1a1880204c81ca540e5251128c89145450a1a1880284a444a342e50d0c40102622251a1728a8620041190c402c4c6fe6537f325bf98cdfcc56fe61b7f306000000000a86c420cea864209c1032d081964414b140e561032a88295240ca62425290328c8a200c161032a88295240ca624252a272928194640ca2a2880204a40ca3228808094000000000054231075634210519bf986dfcc2a125c1112d081964484ac2065512129913949444a344e5150c40182c206552132988894a8cca4a225191228a889434310060988894a8cca4a225191228a889434310060991b149444a3234ec1049444a3224515542868620041150c402c434190020980019280000000000084620eac68420a30002434190030 (by decide +kernel)
-- 70 nodes, 2318 bits
def B54 : Box := ⟨[138, 148, 152, 224, 224, 224],0x0000000000000000000000000000066800010114011616680116166816486000,32⟩
theorem H54 : Closed B54 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f315bf989dfcc36fe6177f3068297040cb4206591052c400000000a86ec420cea86420961212a80000000a870ec420cea8624094a0f2a29094c484a544e5250928c909454541470a5139510000000076453210765341204989094a89ca4a4251a2728b1394343100a0b090954484a944e545212989094a89ca4a4251a2b28a0000000ca870e420cea4208690d0c400421a188048540000000054376210675421304a507951484a624252a27292849468aca2a2a0a08454541470a51715189ca644e52a2729290946428a2a4850d0526464100410d0c400c23234dc2851000000000645321076534120498000000000c8a6420eca68240928000000001914c841d94d048124a4251a7928b3a94343100308d3d145080a1a18801045590a1a188098 (by decide +kernel)
-- 68 nodes, 2048 bits
def B55 : Box := ⟨[146, 148, 152, 224, 224, 224],0x0000000000000000000000000006166800010116011616680116166816684000,32⟩
theorem H55 : Closed B55 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcc941e6477f319bf98adfcc4efe61b7f30bbf9830000000005436210576432104e08196840cb220a589062c200000000a86ec420cea864209620b2a90395281ca8c0e5320729503949424a34165160d2870393881c9a40e4ca0726262909814a0f2a29094c484a52445250928c9114589ca1a188048540000000076453210765431204a507951484a624252a272928494689ca2c4e50d0c40282c000000000329a1083b2a11882540000000006453210765431204a507951484a624252a27292849468aca2cda50d0d03182600000000032299083b2a189024a89ca4a125192228a921434189898840104343100208a8ab2061250928cb4145590a1a1880b8 (by decide +kernel)
-- 138 nodes, 3284 bits
def B56 : Box := ⟨[148, 152, 152, 224, 224, 224],0x0000000000000000000000000016166800010116011616680116166816686000,33⟩
theorem H56 : Closed B56 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcca6fe64b7f319bf98adfcc36fe60c00000000150d88415d90c841382065a1032c88296281cac40e552072a50394c81ca524251a2728686200c152072a50395181ca640e52a0729284946488a2a4850d0c40202940e532072949094689ca1a1a06204c484a524251a2728686200e1620b2a90595282ca624252a0b28d139434310060a90395281ca8c0e5320729503949424a34165160d2870393881c9a40e4ca0726262909814a0f2a30394c81ca540e5250928d0594589ca1a1a06304c484a52445250928c9114589ca1a1880405288ca62425292128d139434340c40989094a484a344e50d0c40182a41a54a0f2a30394c81ca540e5250928c91145490a1a1a06304c484a544e5250928d13945490a1a1880405283ca8c0e5320729503949424a32445162728686818c1312129491149424a32445162728686818c1312129513949424a344e5162d28686201014a132989094a484a344e50d0d0310262425292128d139434340c40989094a89ca4a4251a2728b13943431005094909468aca2a4850d0926464100410d0c400421a18801846590a1a188088 (by decide +kernel)
-- 119 nodes, 3545 bits
def B57 : Box := ⟨[152, 152, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,43⟩
theorem H57 : Closed B57 := scan_sound (outs := [B56]) (List.forall_mem_cons.mpr ⟨H56,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x3bf998dfcca6fe61800000000150d88415d90c84138206590000000000841950d50dd88412c40e552072a50394c81ca524251a2728686200c152072a50395181ca640e52a0729284946488a2a4850d0c40202940e532072949094689ca1a1a06204c81ca540e5252128c91145490a1a1880284a484a344e50d0c40182a24251a2728a8620041190c40204c000494dfcc36fe615092e081964484ac242552272a29094689ca2a1880285882caa00000002a1c3b10833aa09902528aca880000002a1c3b10833a9920824c484a546c5252128c91145484a1a064b2072545515820a8a9221824a425192228b139434310090a80000000d0ea86420eca8624094a0f2a29094c484a5242525250914294565440000001a1d50c841d94d08412622252a332929094686ca2a4250d0d03182624252a3629290946488a2c4e50d0c401024a4251a2b28a921434249941c4c4000021da6950c841d58d0481151504010318d4951504020434310010868620121522e2a200000000cea86420eca684209322e2921014646418209290946488a2a3050d0a2686810061150c400823234dc2051484a34f25150c4008234f4515582868620041150c4024434190018 (by decide +kernel)
-- 100 nodes, 2602 bits
def B58 : Box := ⟨[140, 152, 208, 224, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606800,1⟩
theorem H58 : Closed B58 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f319bf98adfcc36fe60d032e0000000000a8c6420cea864209a1032c88296281cac000000002a3b190833aa1908254484a940e532072949094689ca1c0e4e10326903932318cc70990394a81ca4a225192228a9214381c9c2064d0d2351c2524251a2728686200e1600000000151d8c8419d508c412a24254a132999f94a484a344e50d0d03102667e52a1729288946488a2c4e50d0d03142524251a2728686818c151212a513951484a624252a272929094689ca2c4e50d0c402029426532132950994689ca1c0e4e1032690393281c9898c661032318cc70999f94a85ca4a225192228b1394381c9c2064d0d2351c2524251a27286862008132152950b949444a344e515242870393840c9a1a46a384a85ca4a2251a2728b13943431005094909468cca2c7250d0525454100410d0c400c2324850d0525452100410d0c400421a188078 (by decide +kernel)
-- 89 nodes, 2471 bits
def B59 : Box := ⟨[134, 152, 208, 224, 224, 224],0x0000000000000000000000000000006800010114011616680116146814686800,2⟩
theorem H59 : Closed B59 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe61b7f30a84970444b4206591212b09095489ca8a42532272929094689ca2a188038580000000054763210675423104a800000000a8ec6420cea8264094a2b2a200000000a8ec6420cea84620931212951b149484a3244516272868192c41495154563049484a34565163c2868493283898a0a4a8a8200818a0a4a8a8201021a188048548b8a8800000002a3b190833aa1081a4c8b8a4a425192828b1593432080308c8d3708146132988894a8cca4a425192228a9094381c9c2064d2072646519860e10326880932404962024a90124c819252508050646519820c8ca33242622252a33292909468cca2c7250e2d2648292a2a080308686200c13236292909468e4a2a064b0a8200c23244515182868192c41892928402045431003092909468e4a2a188010468e8a2a3050d0c400822a188060 (by decide +kernel)
-- 86 nodes, 2124 bits
def B60 : Box := ⟨[152, 152, 208, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H60 : Closed B60 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfccc6fe6537f319bf9860000000005463210675432104e0000000000a8c6420cea864209a1032c90395881caa40e5312128c862008162072a90395281ca640e52a0b28d1394381c9c40e4d2072648192c4149514c56585481ca940e546072990394a81ca4a125192228a9214381c9c40e4d2072650393140c9620a4a90625252909e14a072990394a484a344e50d0d03102640e52a0729290946488a2a4850e07271039344149940e4c5032588292a4189494a42604a484a344e50d0c40182a40e532072949094689ca1c0e4e10326903932318cc70990394a81ca4a225192228a9214381c9c2064d10526503931318cc90949094689ca1a1880204c484a344e5150c4008232188058 (by decide +kernel)
-- 90 nodes, 2394 bits
def B61 : Box := ⟨[134, 168, 208, 224, 224, 224],0x0000000000000000000000000000006800010116011416680116146814686800,2⟩
theorem H61 : Closed B61 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x77f30dbf985424b82225a00000000151d8c8419d508c4132000000002a3b190833aa0990262460b0800000002a3b190833aa118825840caa20a5480000000151d8c8419d508c412622252a3629288946448a2a2250d032588292a41892a0c48c8d032024a225191228a8a14343100c0c88c16181cac2065520729903949444a3224516072710393440c962124989820282c206552132988894a89ca4a225191228a8894381c9c2064d2072648192c414952064989820101919466484c89ca4a225191228a86200c161032a90994c444a54265251128c89145444a1c264e10326880932404962024a90124c819254048e2024690122c011151541490646519820c8ca33242622252a3329288946448a2a2250d0c40182646c5251128c8914543100309288946448a2a188060 (by decide +kernel)
-- 94 nodes, 2336 bits
def B62 : Box := ⟨[164, 200, 208, 224, 224, 224],0x0000000000000000000000160116166800010116011616680116166816606080,1⟩
theorem H62 : Closed B62 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcd26fe68b7f331bf994dfcc96fe6337f315bf986dfcc18000000002b2190833aa19082700000000005643210675432104d105964c7cb12065620b2a88495284ca622252b3f28c8c14381c9c2064d1052648192c414952124980424646818e0e1032688293240c9620a4a90924c861232308100c98f96286cb0a065633f2a884952428a8e7e5311129489149424a3436515182870393840c9a20a4c9062626288880e103268829324189898a22806240cac416551092a59f94c444a567e519182868193840c9a2064c9032588192a298acb0a8849520000000006534210765342104988894acfca3436515182870393840c9a20a4c9032588292a4249320c494042464681900e1032688293240c9620a4a90924c8512542491918405846460a1a1880a0 (by decide +kernel)
-- 92 nodes, 2336 bits
def B63 : Box := ⟨[148, 200, 208, 224, 224, 224],0x0000000000000000000000000016166800010116011616680116166016686080,1⟩
theorem H63 : Closed B63 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x1dfcca6fe64b7f319bf98adfcc36fe60c000000001590c8419d50c841382065a0000000001590c8419d50c84132212588000000001590c8419d50c8412c4165533f2a59f94c484a567e51a2b2870393840c9a20a4c9032588292a298ac507081934414992064b1052545315961533f2a515951cfca624252a2b292849468aca2c5650e07270819344149920c4c50325859168a0e1032688293241898a064b0b22d342967e531212959f9468aca1a064e10326881932318cc70989094acfca4a4251a2b28b1a94381c9c2064d1052648192c414950024989820181c2064d1052648192c4149521249898202c2567e51a2b28b1594381c9c2064d1052648192c4149515456283840c9a20a4c9032588292a2a8ac808d1e1434149921249894200c21a188088 (by decide +kernel)
-- 71 nodes, 1567 bits
def B64 : Box := ⟨[176, 200, 208, 224, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686800,3⟩
theorem H64 : Closed B64 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6c37f351bf9a4dfccc6fe6537f319bf98681cb840e5a2072c90395881caa2065310928d0393840c9a2064b10924c4610161c2072d10396481cac40e551032988494681c9c2064d1032588492623080a0d105964c7cb140e5620b2a99f95240ca620a5290928c8614381c9c2064d1052648192c41495212498042464681a0192072b10395440ca621251a072708193440c962124988c20202c4165533f2a48194c414a52125190c2870393840c9a20a4c9032588292a298acb0a88194c424a32188070 (by decide +kernel)
-- 73 nodes, 1709 bits
def B65 : Box := ⟨[168, 208, 208, 224, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H65 : Closed B65 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf9a8dfcd26fe6637f329bf98cdfcc30000000002b2190833aa190827081cb440e592072b08195481ca622251a072710393440c962124988c2028344165931f2c50395840caa20a54b3f2999f94a444a322850e072710593481c9940e4c5032588292a41894a124990a24a861232340c80648192c414952124990c2464681a0192072b08195481ca622251a072710393440c962124988c20202c2065533f2999f94a444a322850e072708193481c9940e4c5032588292a41894a064990324a4a100e0c9032588292a40c9312840504c444a32188068 (by decide +kernel)
-- 67 nodes, 1697 bits
def B66 : Box := ⟨[152, 208, 208, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H66 : Closed B66 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf998dfcca6fe6337f30c000000000ac86420cea864209c0000000001590c8419d50c84134206592072b10395481ca624251a072710393440c962124988c20202c4165533f2a59f94ccfca524251a272870393882c9a40e4ca072628192c4149520c4a4a62b14192064b1052545315961533f2999f94a484a344e50e072708193481c9940e4c5032588292a41894a064990324a4a100e0c9032588292a40c9312840504c484a344e516072710393440c962124989820101c4164d1092648192c4149515456203440c96212498982018232188058 (by decide +kernel)
-- 131 nodes, 3371 bits
def B67 : Box := ⟨[208, 208, 224, 224, 224],0x0000000000010116000101160116166800010116011616680116166816686880,71⟩
theorem H67 : Closed B67 := scan_sound (outs := [B66,B65]) (List.forall_mem_cons.mpr ⟨H66,(List.forall_mem_cons.mpr ⟨H65,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0xe7e7433f3919f9b0cfcd467e6633f3190393881c9a2064b10924c4610080e1032584610103433f3919f9c4cfcd867e6a33f3499f998cfcca67e6333f30d0393840c9a2064b10924c4610080e1032688192c424931184068c8dfcd86fe6a37f331bf98cc7cb840e5a2072b08194c81c9c2064b08c20183840e5a2072c90395881caa2065310928d0393881c9a2064b10924c4610141a2072b10395440ca621251a072710393440c962124988c20202c2065310c402058000ca8000931bf98cdfcc56fe60d032e0000000000ac86420cea864209a1112c4000000000ac86420cea86420960000000001590c8419d5084c12967e5333f2951994381c9c2064d2072646319860e20d2650693140c9620a4a9062524a100a0ca0e2628192c4149520c4a494201018a064b1052548312925080506463198a1333f29519949444a3466516352870393840c9a20a4c9032588292a4189480249898201c1c4164d20b2648192c40c952064a4a62b10192064b10325481929298ac506800000000eac86420cea862408c9032588292a41894a124989820302547850d052544a100410d0c402c464190030 (by decide +kernel)
-- 122 nodes, 2936 bits
def B68 : Box := ⟨[176, 208, 224, 224, 224],0x0000000000000000000101160116166800010116011616680116166816686880,7⟩
theorem H68 : Closed B68 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x100000000003542107564321056000000000006a8420eac86420aa37f331bf994dfcc66fe61a072e10396840cb240e562072a88194c424a321880387081cb4206592072b10395440ca62125190c401834206592072b10395440ca62125190c40102c416552072a50395140ca620a5290629284946428a2a1850e072710393481c9940e4c5032588292a4189494c56785240ca620a5290928c861434310060a88194c424a3218805898dfcc66fe62b7f3068197081cb4206591112c50395840caa40e54a072a28194c414a520c5250328c8194581c9c2064d2072648192c414952064989820342920653105294819464510090d08896281cac206552072a50395140ca620a529062928194640ca2c0e4e1032690393240c961645a585240ca620a5290328c8a200c1620d2a50695140ca620a5290629303938834992064b0b22d202941c545032988294a418a4c0e4e10325858100c145032988294a418a4a2880285240ca620a529144028464190020 (by decide +kernel)
-- 107 nodes, 3593 bits
def B69 : Box := ⟨[140, 208, 224, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606880,5⟩
theorem H69 : Closed B69 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf98cdfcc56fe60d032e0000000000a8c6420cea864209a1112c4000000000a8c6420cea86420960000000001518c8419d5084c1294265321329509949444a3426515302870993884c9a1a46a384a8cca1a1880184c854a54665251128d199454c0a1c0e4e103268691a840e213268691a820d0d2351c254665251128d199458cca1a1880284a4c0a1a0a4a894200821a1880084343100b119bf98adfcc4efe61b7f30bbf98340cb80000000002a3190833aa1908268444b2222589122c2000000000a8c6420cea86420960000000001518c8419d508c412a0000000002a3190833aa10982520000000005463210675421034a200000000a8ec6420cea864209321529519949444a3260515302870393840c9a1a46a103884c9a1a46a0834348d4709519949444a34665163328686200c130000000001914c841d950c4812546c5251128c8d3b041251128d199454c0a1a0c4a50924c4c100610d0c400822cea50d0c4050456fe60d142d0889620000000005463210675432104b0000000000a8c6420cea8426094a332991994a4c0a1a0a4a894200821a1880184c8d4a52285251128c981454c0a1a0c4a50924c4c1008115167510254f850d0c402041c190018 (by decide +kernel)
-- 103 nodes, 3361 bits
def B70 : Box := ⟨[200, 208, 224, 224, 224],0x0000000000000116000101160116166800010116011616680116166816686880,67⟩
theorem H70 : Closed B70 := scan_sound (outs := [B63,B62,B64]) (List.forall_mem_cons.mpr ⟨H63,(List.forall_mem_cons.mpr ⟨H62,(List.forall_mem_cons.mpr ⟨H64,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x200000000006a8420eca68420b233f3899f9c2cfcd867e6a33f3499f9a2cfccc67e6533f3259f98ccfcc567e61b3f3068193840c9a20a4c9032588292a4249321848c8c2050620014b00000000000534210765342105500032937f331bf994dfcc66fe618000000001590c8419d50c841380000000002b2190833aa190826840cb240e562072a90394c484a340e4e1032688192c42493118404058cfcaa67e54b3f2999f94a484a344e50e0727081934414992064b10525453159615000000000194d0841d94d08412624251a2728b0393840c9a2064b00124c4c10080e1032688192c0049313040304643100b13000125000000000014d0841d94d0841466fe61b7f30a84970444b40000000002b2190833aa1908264460b08000000002b2190833aa19082580000000005643210675432104a8000000000ac86420cea86204944000000001590c8419d50c841260000000002b2190833aa1881249cfca3472516072708193440c962124990624a46100a0e1032688192c424932144948c20141c1c47218468e4a2a3050d032688192c424932144950c24646100e1150c4034434190048 (by decide +kernel)
-- 97 nodes, 2729 bits
def B71 : Box := ⟨[168, 208, 224, 224, 224],0x0000000000000000000001160116166800010116011616680116166816686800,3⟩
theorem H71 : Closed B71 := scan_sound (outs := [B61]) (List.forall_mem_cons.mpr ⟨H61,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩) 20 _ 0x200000000006a8420eac68420aa00000000000d50841d5890c41526fe6637f329bf98cdfcc30000000002a3190833aa19082700000000005364210657342104d08196481cac20655207298889464310040b08195481ca640e5291128c8a14381c9c2064d20726463198e1320729503949444a3224515142870393840c9a20a4ca072626319921291128c8a1434310040988894643100b131bf994dfcc96fe6337f315bf986dfcc18000000002a3190833aa190827040cb4416591092c48195840caa20a549032988194a444a3228804064424b140e561032a88295240ca640e52a072928194640ca2c0e4e2072688293240c9620a4a90524c4c10141290328c8a200c161032a88295240ca642a52a272928194640ca2c0e4e2072688293240c9620a4a90524c4c100a0d0d235182544e5250328c81945451004094889464510101280000000000a68420eac68420a30002434190030 (by decide +kernel)
-- 125 nodes, 3929 bits
def B72 : Box := ⟨[148, 152, 224, 224, 224, 224],0x0000000000000000000000000016166800010116011616680116166816686000,33⟩
theorem H72 : Closed B72 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf994dfcc96fe6337f315bf986dfcc18000000002a319082bb2190827040cb4206591052c50395881caa40e54a072990394a82ca344e50e072710393481c992064b207254531596152072a50395181ca640e52a072928494689ca2c4e50e072710393481c9940e4c50325859169a14a072990394a484a344e50d0d03102640e52a072929094689ca2c4e50e0727103934414992064b207254000000eca9306420cae428608989820041313040584a484a344e516272870393882c9a2124c9032590392a4049320247101234809160108989a06282626080205455159011a2728686200e160000000001914c841d9508c412a000000002a3b190833aa109825283ca8e7e5312129513949424a344e5162728686818c1312129513949424a344e5151505102544e5250928d159458b4a1a1880405200000000547632106752431049800000000a8ec6420cea2864092800000001d914c841d9508c412367e50d0d030421a1a06204c00000000547632106752413049513949484a3456516352860000000ed0a86420eac864208e00000001da150c841d590c8411a20a4c9032591a92a8e4931304048468aca284050e272711593440c961604028458d4a1a0a4c8c8200821a1880284a00000000064532107654231048c00000000a8ec6420cea4208690d0c400421a188088 (by decide +kernel)
-- 103 nodes, 2665 bits
def B73 : Box := ⟨[152, 152, 224, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,43⟩
theorem H73 : Closed B73 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf998dfcca6fe618000000001518c8415d90c84138206592072b103954484a344e5160727103934404932024710122c8511500000404c4c10020989820142321880185881caa40e54a072990394a82ca344e50e072710393481c992064b207254531596152072a50395181ca640e52a072928494689ca2c4e50e072710393481c9940e4c5032588292a81c9494c56785281ca640e5292128d139434340c40990394a81ca4a4251a2728b1394381c9c40e4d1052650393140c9640e4aa07252809264048e2024690122c021131340c504c4c10020989820342524251a2728b1394381c9c4164d1092648192c81c95202499012388091a4048b00844c4d03141313040102a2a8ac808d139434310060a890946cfca280000003b42a19083ab219082380000000768543210756432104691c92626080508d9f945cfca1c4e4e22b2685810081150c4008232188040 (by decide +kernel)
-- 73 nodes, 2023 bits
def B74 : Box := ⟨[140, 208, 224, 224, 224, 224],0x0000000000000000000000000000166800010116011616680116166016606880,5⟩
theorem H74 : Closed B74 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0xefe6337f315bf98340cb80000000002b2190833aa1908268444b10000000002b2190833aa19082580000000005643210675421304a50994ccfca546650e072708193481c9918c6618388349941a4c5032588292a41894a0647105234831191504080650713140c9620a4a9062528191c1c43050628192c4149520c4a49420141918c66284ccfca54665251128d199458d4a1c0e4e1032688293240c9620a4a906252009262608070710593482c992064b103254819294249320647103234011191942480648192c40c952064a50924c4c100c0d000000001d590c8419d50c481192064b105254831294249313040604a8f0a1a0a4a894200821a188058 (by decide +kernel)
-- 67 nodes, 1697 bits
def B75 : Box := ⟨[152, 208, 224, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,3⟩
theorem H75 : Closed B75 := scan_sound (outs := []) (by simp only [List.not_mem_nil, false_implies, implies_true]) 20 _ 0x3bf998dfcca6fe6337f30c000000000ac86420cea864209c0000000001590c8419d50c84134206592072b10395481ca667e51a072710393440c962124988c20202c4165533f2a59f94ccfca567e51a272870393882c9a40e4ca072628192c4149520c4a4a62b14192064b1052545315961533f2999f94acfca344e50e072708193481c9940e4c5032588292a41894a064990324a4a100e0c9032588292a40c9312840504ccfca367e516072710393440c962124989820101c4164d1092648192c4149515456203440c96212498982018232188058 (by decide +kernel)
-- 129 nodes, 3073 bits
def B76 : Box := ⟨[208, 224, 224, 224, 224],0x0000000000010116000101160116166800010116011616680116166816686880,71⟩
theorem H76 : Closed B76 := scan_sound (outs := [B74,B75]) (List.forall_mem_cons.mpr ⟨H74,(List.forall_mem_cons.mpr ⟨H75,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩) 20 _ 0x39f9d0cfce467e6c33f3519f998cfcc640e4e2072688192c4249311840203840c961184040d0cfce467e7133f3619f9a8cfcd267e6633f3299f98ccfcc340e4e1032688192c4249311840203840c9a2064b10924c46101a3235f361af9a8dfccc6fe6331f2e10396881cac206532072708192c40c8e09820387081cb440e592072b10395440ca621251a072710393440c96212499032388491615450c0d10395881caa2065310928d0393881c9a2064b10924c461010161032988620102c35f351af9a4dfccc6fe6537f319bf9860000000005643210675432104e00000000008ca6420cae684209a20b2c98f96281cac206551052a50994cc7ca5222519142870393882c9a63e4c9032588292a4249321848c8d03403240e561032a90394c444a340e4e2072688192c4249311840405840caa4265333f29488946450a1c0e4e1032690393281c98a064b1052548312940c93206495032388291a4188ca0645859122c192064b1052548192625080a0988894643100d150003260002464190030 (by decide +kernel)
-- 157 nodes, 5479 bits
def B77 : Box := ⟨[224, 224, 224, 224],0x0000000100010116000101160116166800010116011616680116166816686880,111⟩
theorem H77 : Closed B77 := scan_sound (outs := [B72,B73,B76]) (List.forall_mem_cons.mpr ⟨H72,(List.forall_mem_cons.mpr ⟨H73,(List.forall_mem_cons.mpr ⟨H76,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0xe3e7831f3a18f99840c8e0000020e0c7ce863e7231f3618f9a8cfccc67e632072710393440c9621249903238849161545060708192c2308081a1bf998dfcca6fe618000000001590c8415d90c84138206592072b103954cfca340e4e2072698f926c7c92a064710922c8311500000504c46100c1620b2a99f952cfca667e52b3f28d9f94381c9c4164d2072650393140c9640e4aa072528492682c92a06471052348311919424a0648192c81c9540e4a71f24d8f92540c8e20a469062328291616450805400000000eac86420cea846208989420302a67e51b3f28a00000000cea86420eac864208e0000000019d50c841d590c8411a000000002bb219082bb10a1822626080508c8620102620c800c700014d00019300012537f30dbf985424b82065900000000151d8c8419d50c8412c000000002a3b190833aa190825489ca8a4251a3928b0393881c9a20249901238809164288a80000202626080307105934424992064b101254809264048e2024690122c021131340c60545515880d23924c4c100a11a3a28a8c1438ac9a1604018454310050b000000000a8ec6420cea846209500000000151d8c8419d504c812945654400000001d914c841d94850c12624252a27292909468aca2c6a50c0000001da150c841d590c8411c00000002a43b19082bb21188234414992064b2352551c92626080b0951b1498e4a34565173f2868192c8549543449503238388a0409494200815000000042a3b190833aa1180a2525080709200000000ce8a6420eca4286091a2b28a00000000ec8a6420eca4286090d0c40242a45c544000000019d50c841d94d084126000000002a3b190833a9908224900000000674532107652143048c00000000a8ec6420cea624089150c40142880000000032299083b290a1824600000000064532107652143048a86201221a0c800c4c4190018 (by decide +kernel)
-- 102 nodes, 3452 bits
def B78 : Box := ⟨[152, 224, 224, 224],0x0000000000000000000000000116166800010116011616680116166816686800,43⟩
theorem H78 : Closed B78 := scan_sound (outs := [B54,B55,B57]) (List.forall_mem_cons.mpr ⟨H54,(List.forall_mem_cons.mpr ⟨H55,(List.forall_mem_cons.mpr ⟨H57,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x100293000000000006a8420eca84620a50006496fe6337f315bf986dfcc1a065c1032d081964414b1000000002a1bb10833aa190825882caa24254a232989094a484a304050d0d03182a24254800000001d914c841d94d0841262425292128c101434340c70b0000000000ca68420eca84620951212a507951484a624252a27292849468aca284050d0d03202900000000032299083b29a10824c000000000645321076534210494000000000ca68420eca846209180000000150dd88419d48410d21a1880084343100f11800122800000000014d0841d9508c41436fe60d0c2e08296289cac44e552272a51394c89ca52425182028a921434249919040104343100308c8ab20c16000000000194d0841d9508c412a45a54a0f2a29094c484a50405250928c10145459b450991694a490a4a125192228a9214341898988401845455903092849465a0a2a2cda38528cca624252914292889468cca2a2cea204a9e4a304050d0d03102646a529142933c9468e8a284050d0c400822a2cea204a9e4a32c850d0c402841c1900309400000000003542107652143050c00000000006a8420eca20864a160c8008434190018 (by decide +kernel)
-- 97 nodes, 2885 bits
def B79 : Box := ⟨[208, 224, 224],0x0000000000010116000101160116166800010116011616680116166816686880,71⟩
theorem H79 : Closed B79 := scan_sound (outs := [B52,B16,B17,B18,B53,B51,B49,B50]) (List.forall_mem_cons.mpr ⟨H52,(List.forall_mem_cons.mpr ⟨H16,(List.forall_mem_cons.mpr ⟨H17,(List.forall_mem_cons.mpr ⟨H18,(List.forall_mem_cons.mpr ⟨H53,(List.forall_mem_cons.mpr ⟨H51,(List.forall_mem_cons.mpr ⟨H49,(List.forall_mem_cons.mpr ⟨H50,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) 20 _ 0x200f34001a64002cb000495000726000a4a000c8cdfcc36fe615092e08896840cb22425600000000150dd88419d508c412a000000002a1bb10833aa09902524a0a8800000002a1bb10833aa118824c484a52605252128c91145484a1a064b10525454910c12526790424a4251a2b28b1e143431001086862012151282a31c94c444a524452525680c26000000002a1bb10833aa1081a49495a030a20000000a864210ec8e64ca209311129498149484a32445152128686200c1311129519949484a34665152128686200c13170292909469e8a2a18806086dfcc2efe60d092e0000000000a86c420cea864209a1032c890958484aa242549222a29094c484a52445252128c91145080a1a188050588acaa250549282a29094c8b4a524852525680424a4ad028520000000006453210765432014a31994c444a52245252128c91145080a1a1880304c5c0a52e05267928d3d145560a1a1880788583200210d064008260002464190030 (by decide +kernel)
-- 96 nodes, 2582 bits
def B80 : Box := ⟨[224, 224, 224],0x0000000100010116000101160116166800010116011616680116166816686880,111⟩
theorem H80 : Closed B80 := scan_sound (outs := [B78,B69,B59,B58,B60,B71,B68,B70,B67,B77]) (List.forall_mem_cons.mpr ⟨H78,(List.forall_mem_cons.mpr ⟨H69,(List.forall_mem_cons.mpr ⟨H59,(List.forall_mem_cons.mpr ⟨H58,(List.forall_mem_cons.mpr ⟨H60,(List.forall_mem_cons.mpr ⟨H71,(List.forall_mem_cons.mpr ⟨H68,(List.forall_mem_cons.mpr ⟨H70,(List.forall_mem_cons.mpr ⟨H67,(List.forall_mem_cons.mpr ⟨H77,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) 20 _ 0x4026700044d000799000d2c001654002498dfcca6fe64b7f319bf98adfcc36fe60c000000001518c8419d50c841382065a1032c88296281cac40e552072a50394c81ca541651a272870393881c9a40e4c9032588292a298acb0a90395281ca8c0e5320729503949424a3244515242870393881c9a40e4ca0726262909814a072990394a484a344e50d0d0310262425292128d139434310070b0000000000c8a6420eca846209500000000151d8c8419d5084c12941e5473f2989094a488a4a125192228b139434340c60989094a89ca4a1251a2728b169434310080a50994c484a524251a27286868188131212949094689ca1a1a06204c484a544e5252128d1394589ca1a1880284a00000000064532107654231048c921438b49921848c8c200c21a1880084343101112800723000a4341900209800191906400c3400024c4190018 (by decide +kernel)
-- 96 nodes, 3602 bits
def B81 : Box := ⟨[224, 224],0x0000000100010116000101160116166800010116011616680116166816686880,111⟩
theorem H81 : Closed B81 := scan_sound (outs := [B13,B79,B80]) (List.forall_mem_cons.mpr ⟨H13,(List.forall_mem_cons.mpr ⟨H79,(List.forall_mem_cons.mpr ⟨H80,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x400a70000cd00000000000010432743652105300000000000020864e64ca820a537f30dbf985424b8206591212b00000000a8650ec20cea84620950000000150ca1d8419d504c812925054400000021d8c95041d94850c12624252a2329290946488a2a4250d032588092a40892a02471898000008131340c304a4a10020949420081515244082a2a4886092933c821252128c911450000000876325410765214304868620121500000001a1d50c841d950c4812941e545212989094a484a4a4a1228528aca8800000003b192a083b290a1824c484a52e05252128d15945590a1a188048544a0a880000003b42a19083b29a10824c8b8a4a4ad01851000000006754321076534210498b8149495a030a2909469e8a2a18804886dfcc2efe60c00000000150c98415d90c8413820659000000000150418c950dd88412c4565522b2a5159518aca62425292229290946488a2ab050d0c40242a45a549282a29094c490a524852525681028a4253170294b8149495a050a4000000000c8a6420eca864029467928d3d145560a1a1880588583200210d0640062600024a00000000000121883b290a1828600000000000243107651043250b06400421a0c800c4c4190018 (by decide +kernel)
-- 93 nodes, 4797 bits
def B82 : Box := ⟨[],0x0000000100010116000101160116166800010116011616680116166816686880,127⟩
theorem H82 : Closed B82 := scan_sound (outs := [B11,B10,B81]) (List.forall_mem_cons.mpr ⟨H11,(List.forall_mem_cons.mpr ⟨H10,(List.forall_mem_cons.mpr ⟨H81,(by simp only [List.not_mem_nil, false_implies, implies_true])⟩)⟩)⟩) 20 _ 0x20053800000000000000085d914c84168000cc80000000000001320756432105600000000000002640eac86420aa0000000000000c805d914c8414c0000000000010821ba19328828c0000000000354210765431205140000000000420a86e420ca86a277f30dbf985dfcc1a065c1112d088964444b1000000002a190bb02bb190822618f8a8a065310529494ac08185212b090954484a900000000032a1900bb22990825140ca620a5290928c8c201e21b7f30bbf983448b4206591052c48916185cac206551222a28194c418a480251919061028a06531062920094646100a0d0000000000c8a6420eca84602991112c4081610000000067543201764532104a90e95240ca600852525510c292065301029292a88c188000000001914c841d9508c053080000000032a1900bb2299082580000000006453210765423014a8000000000ca86402ec8a6420948000000001914c841d9508c0528a0653146292a494646100d10a0000000000a68420eca86240a0e0c80144500000000001aa1083b2a08192838320011070640062320c8010580004a80000000000000201764532105300000000000002064e864ca20a300000000000090c41d950c481450000000000008219390832a1a8900000000000104327321654050c0000000000020864e420ca86a140000000000108c41d950c48141c1900288a00000000000243107654103250706400220e0c800c464190030d00000000000000021743652105300000000000000042e64ca820a500000000000004c81d94850c14300000000000009903b28821928583200210d0640062620c800c700000008 (by decide +kernel)
end Replay

theorem classification : Classification :=
  classification_of_noCandidate (fun _ h => Replay.H82 _ (root_fits h))

end Link8

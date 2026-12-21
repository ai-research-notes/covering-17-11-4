module

public import Covering17.Data9
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/- Bit masks and their inverse on the nine selected rows. -/
namespace Link9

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

theorem encode_lt (s : Finset Row) : encode s < 512 := by
  by_contra hn
  obtain ⟨i, hi, hi'⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
    (n := 9) (x := encode s) (Nat.le_of_not_lt hn)
  rw [← Nat.mem_bitIndices, bitsOfEncode, Finset.mem_sort, Finset.mem_map] at hi'
  obtain ⟨j, _, rfl⟩ := hi'
  exact Nat.not_le_of_gt j.isLt hi

@[simp] theorem decode_encode (s : Finset Row) : decode (encode s) = s := by
  ext i
  rw [mem_decode, testBit_encode]

theorem encode_decode {m : Nat} (h : m < 512) : encode (decode m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · rw [Bool.eq_iff_iff]
    exact (testBit_encode _ ⟨i, hi⟩).trans mem_decode
  · have hp : 512 ≤ 2^i := Nat.pow_le_pow_right (n:=2) (i:=9) (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (encode_lt _) hp),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h hp)]

@[simp] theorem relabel_wt (p : Equiv.Perm Row) (m : Nat) : wt (relabel p m) = wt m := by
  simp [wt, relabel]

end Link9

/- Reindexing the 16 columns by any permutation and the rows by any bijection preserves counterexamples. -/
namespace Link9.Normalize

def move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col) : Table :=
  fun i => (a (q i)).map p.toEmbedding

@[simp] theorem card_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (i : Col) :
    (move a p q i).card = (a (q i)).card := Finset.card_map _

theorem good_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (h : Good a) :
    Good (move a p q) := by
  constructor
  · intro i
    rw [card_move]
    exact h.cap _
  · intro j
    rw [← h.rows (p.symm j)]
    apply Finset.card_bij' (fun i _ => q i) (fun i _ => q.symm i)
    all_goals simp [move, Finset.mem_map_equiv]
  · intro i j k he
    apply h.three (q i) (q j) (q k)
    apply Finset.map_injective p.toEmbedding
    rw [Finset.map_union, Finset.map_union, Finset.map_univ_equiv]
    exact he

private theorem fork_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (r : Nat)
    (i : Col) (h : Fork (move a p q) r i) : Fork a r (q i) := by
  obtain ⟨j,k,hij,hik,hjk,u,v⟩ := h
  refine ⟨q j, q k, q.injective.ne hij, q.injective.ne hik, q.injective.ne hjk, ?_, ?_⟩
  · simpa only [move, ← Finset.map_inter, Finset.card_map] using u
  · simpa only [move, ← Finset.map_inter, Finset.card_map] using v

private theorem forks_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col) (r : Nat)
    (h : Forks (move a p q) r) : Forks a r := by
  obtain ⟨i,j,hij,u,v⟩ := h
  exact ⟨q i, q j, q.injective.ne hij, fork_move a p q r i u, fork_move a p q r j v⟩

private theorem single_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col)
    (h : Single (move a p q)) : Single a := by
  intro i j hi hj
  obtain ⟨x, rfl⟩ := q.surjective i
  obtain ⟨y, rfl⟩ := q.surjective j
  exact congrArg q (h x y (by simpa only [card_move]) (by simpa only [card_move]))

theorem concl_move (a : Table) (p : Equiv.Perm Row) (q : Equiv.Perm Col)
    (h : Concl (move a p q)) : Concl a := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨x,rfl⟩ := q.surjective i
    obtain ⟨u,v⟩ := h.1 ⟨x, by simpa only [card_move]⟩
    exact ⟨single_move a p q u, forks_move a p q 4 v⟩
  · rintro ⟨i,hi⟩
    obtain ⟨x,rfl⟩ := q.surjective i
    rcases h.2 ⟨x, by simpa only [card_move]⟩ with h4 | h2 | ⟨u,v⟩
    · obtain ⟨y,z,hyz,u⟩ := h4
      exact .inl ⟨q y,q z,q.injective.ne hyz,
        by simpa only [move, ← Finset.map_inter, Finset.card_map] using u⟩
    · obtain ⟨b,c,d,hbc,hbd,hcd,u,v,w⟩ := h2
      exact .inr (.inl ⟨q b,q c,q d,q.injective.ne hbc,q.injective.ne hbd,q.injective.ne hcd,
        Finset.map_injective p.toEmbedding u, Finset.map_injective p.toEmbedding v,
        by simpa only [card_move] using w⟩)
    · exact .inr (.inr ⟨single_move a p q u, forks_move a p q 3 v⟩)

def masks (a : Table) : List Nat := List.ofFn (fun i => encode (a i))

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

theorem masks_move (a : Table) (p : Equiv.Perm Row) {l : List Nat}
    (h : (masks a).Perm l) : ∃ q : Equiv.Perm Col, masks (move a p q) = l.map (relabel p) := by
  obtain ⟨q,rfl⟩ := reorder h
  refine ⟨q, ?_⟩
  simp only [masks, move,List.map_ofFn,Function.comp_def,relabel,decode_encode]

end Link9.Normalize

/- Maximise the list of keys 512 * weight + mask. Equally weighted columns can be reordered, and exchanging adjacent rows gives alignment. -/
namespace Link9.Normalize

def key (n : Nat) : Nat := 512 * wt n + n

def Maximal (l : List Nat) : Prop :=
  ∀ (z : List Nat), l.Perm z → ∀ p : Equiv.Perm Row,
    ¬ List.Lex (· < ·) (l.map key) ((z.map (relabel p)).map key)

private theorem maximise {α : Type} [Fintype α] (P : α → Prop)
    (f : α → List Nat) (x : α) (h : P x) : ∃ y, P y ∧ ∀ z, P z → f z ≤ f y := by
  classical
  let s := Finset.univ.filter P
  have hn : s.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_max_image s f hn
  exact ⟨y,(Finset.mem_filter.mp hy).2,fun z hz => hm z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩

theorem maximal_exists (a : Table) (ha : Good a) (hb : ¬ Concl a) :
    ∃ b : Table, Good b ∧ ¬ Concl b ∧ Maximal (masks b) := by
  obtain ⟨b,⟨hg,hc⟩,maxb⟩ := maximise (fun t => Good t ∧ ¬ Concl t)
    (fun t => (masks t).map key) a ⟨ha,hb⟩
  refine ⟨b,hg,hc,?_⟩
  intro z hz p
  obtain ⟨q,he⟩ := masks_move b p hz
  rw [← he]
  exact not_lt_of_ge (maxb _ ⟨good_move b p q hg, hc ∘ concl_move b p q⟩)

private theorem score_lex {l z : List Nat} (h : List.Lex (· < ·) l z)
    (he : z.map wt = l.map wt) : List.Lex (· < ·) (l.map key) (z.map key) := by
  induction h with
  | nil => exact .nil
  | rel h =>
    simp only [List.map_cons,List.cons.injEq] at he
    apply List.Lex.rel
    unfold key
    rw [he.1]
    exact Nat.add_lt_add_left h _
  | cons _ ih =>
    simp only [List.map_cons,List.cons.injEq] at he
    exact .cons (ih he.2)

theorem Maximal.best {l : List Nat} (h : Maximal l) : Best l := by
  intro z hz he p hl
  exact h _ hz p (score_lex hl (by simpa only [List.map_map, Function.comp_def, relabel_wt] using he))

private theorem descending {l : List Nat}
    (h : ∀ z, l.Perm z → ¬ List.Lex (· < ·) (l.map key) (z.map key)) :
    l.Pairwise (fun x y => key x ≥ key y) := by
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

theorem Maximal.sorted {l : List Nat} (h : Maximal l) (hb : ∀ n ∈ l, n < 512) :
    (l.map wt).Pairwise (· ≥ ·) ∧ l.Pairwise (fun x y => wt x = wt y → x ≥ y) := by
  have hd : l.Pairwise (fun x y => key x ≥ key y) := by
    apply descending
    intro z hz
    have eq : z.map (relabel (Equiv.refl Row)) = z := by
      suffices z.map (relabel (Equiv.refl Row)) = z.map id by simpa using this
      apply List.map_congr_left
      intro m hm
      simp only [relabel,Equiv.refl_toEmbedding,Finset.map_refl,id]
      exact encode_decode (hb _ (hz.mem_iff.mpr hm))
    simpa only [eq] using h z hz (Equiv.refl Row)
  refine ⟨List.pairwise_map.mpr ?_,?_⟩
  · apply hd.imp_of_mem
    intro x y hx hy hxy
    have bx := hb _ hx
    unfold key at hxy
    omega
  · apply hd.imp
    intro x y hxy he
    unfold key at hxy
    omega

private theorem swapSame {a b : Row} {n : Nat} (hn : n < 512)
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

private theorem swapBetter {a b : Row} {n : Nat} (hn : n < 512) (hab : a.val < b.val)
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

theorem Best.aligned {l : List Nat} (h : Best l) (hb : ∀ n ∈ l, n < 512) :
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
  apply h l (List.Perm.refl l) rfl (Equiv.swap a b)
  rw [he, List.map_append,pre,List.map_cons]
  exact List.Lex.append_left _ (.rel better) xs

end Link9.Normalize

/- Double counting of incidences, the triple condition, and the two constraints imposed by failure of the desired conclusion. -/
namespace Link9

namespace Normalize

theorem read_masks (a : Table) : readTable (masks a) = a := by
  funext i
  rw [readTable,masks,List.getElem?_ofFn,dite_eq_left i.isLt]
  exact decode_encode _

private theorem weight_encode (s : Finset Row) : wt (encode s) = s.card := by
  rw [wt, decode_encode]

private theorem mask_rows (a : Table) (h : Good a) (i : Nat) (hi : i < 9) :
    (masks a).countP (fun n => n.testBit i) = 6 := by
  rw [masks, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange 16).filter _),
      List.toFinset_filter, List.toFinset_finRange]
  rw [← h.rows ⟨i,hi⟩]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,Function.comp_apply]
  exact testBit_encode _ ⟨i,hi⟩

private theorem mask_total (a : Table) (h : Good a) : ((masks a).map wt).sum = 54 := by
  rw [masks,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,weight_encode]
  have eq (s : Finset Row) : s.card = ∑ i : Row, if i ∈ s then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_univ_mem]
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.card_filter,h.rows]
  simp [Row]

private theorem mask_three (a : Table) (h : Good a) :
    ∀ b ∈ masks a, ∀ c ∈ masks a, ∀ d ∈ masks a, b ||| c ||| d ≠ 511 := by
  intro b hb c hc d hd he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
  apply h.three i j k
  apply Finset.eq_univ_of_forall
  intro r
  have hw : ((encode (a i)) ||| (encode (a j)) ||| (encode (a k))).testBit r.val = true := by
    rw [he, show 511 = 2^9 - 1 by decide, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true r.isLt
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_encode] at hw
  simpa only [Finset.mem_union] using hw

private theorem small (a : Table) (h : ¬ Concl a) : ∃ m ∈ masks a, wt m ≤ 2 := by
  by_contra hn
  apply h
  constructor
  · rintro ⟨i,hi⟩
    exact (hn ⟨encode (a i),List.mem_ofFn.mpr ⟨i,rfl⟩,by rw [weight_encode]; omega⟩).elim
  · rintro ⟨i,hi⟩
    exact (hn ⟨encode (a i),List.mem_ofFn.mpr ⟨i,rfl⟩,by rw [weight_encode]; exact hi⟩).elim

private theorem distinct (a : Table) (h : ¬ Concl a) (hl : ∀ m ∈ masks a, 2 ≤ wt m) :
    ((masks a).filter fun m => wt m == 4).Nodup := by
  rw [masks,List.ofFn_eq_map,List.filter_map]
  refine ((List.nodup_finRange 16).filter _).map_on ?_
  intro i hi j _ he
  by_contra hij
  have eq : a i = a j := by simpa only [decode_encode] using congrArg decode he
  have hc : (a i).card = 4 := by
    simpa only [Function.comp_apply,weight_encode,beq_iff_eq] using (List.mem_filter.mp hi).2
  apply h
  constructor
  · rintro ⟨u,hu⟩
    have hs := hl _ (List.mem_ofFn.mpr ⟨u,rfl⟩)
    rw [weight_encode] at hs
    omega
  · intro _
    exact .inl ⟨i,j,hij, by rw [← eq, Finset.inter_self, hc]⟩

theorem candidate (a : Table) (hg : Good a) (hb : ¬ Concl a) (hm : Maximal (masks a)) :
    Candidate (masks a) := by
  have bounded : ∀ n ∈ masks a, n < 512 := by
    intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    exact encode_lt _
  have best := hm.best
  obtain ⟨sorted,order⟩ := hm.sorted bounded
  refine ⟨List.length_ofFn,bounded,?_,mask_rows a hg,mask_total a hg,mask_three a hg,
    sorted,order,Best.aligned best bounded,best,small a hb,distinct a hb,?_⟩
  · intro n hn
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
    rw [weight_encode]
    exact hg.cap _
  · rwa [read_masks]

end Normalize

theorem local_of_noCandidate (h : ∀ l, Candidate l → False) : LocalLaw := by
  intro a ha
  by_contra hn
  obtain ⟨b,hg,hb,hm⟩ := Normalize.maximal_exists a ha hn
  exact h _ (Normalize.candidate b hg hb hm)

end Link9

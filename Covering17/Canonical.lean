module

public import Covering17.Data9
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.FinRange

@[expose] public section

namespace Link9

/- The certificate describes one permutation of the nine rows and one permutation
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

def weight (a : Nat) : Nat :=
  bit a 0 + (bit a 1 + (bit a 2 + (bit a 3 + (bit a 4 +
    (bit a 5 + (bit a 6 + (bit a 7 + bit a 8)))))))

theorem weight_eq (a : Nat) : weight a = wt a := by
  have he : wt a = ∑ i : Row, bit a i.val := by
    rw [wt, decode, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp only [bit_eq]
  rw [he]
  simp only [Row, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rfl

def place (c a i : Nat) : Nat := bit a i <<< digit c i

/-- Move the nine bits in parallel with independent target shifts. -/
def move (c a : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 0) 1) (Nat.land (Nat.shiftRight c 0) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 1) 1) (Nat.land (Nat.shiftRight c 4) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 2) 1) (Nat.land (Nat.shiftRight c 8) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 3) 1) (Nat.land (Nat.shiftRight c 12) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 4) 1) (Nat.land (Nat.shiftRight c 16) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 5) 1) (Nat.land (Nat.shiftRight c 20) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 6) 1) (Nat.land (Nat.shiftRight c 24) 15)) (
    Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight a 7) 1) (Nat.land (Nat.shiftRight c 28) 15)) (
    Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 1) (Nat.land (Nat.shiftRight c 32) 15)))))))))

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


/-- One four-bit entry for each of the 512 possible projected masks. -/
def lookup (a : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0x98878776877676658776766576656554877676657665655476656554655454438776766576656554766565546554544376656554655454436554544354434332877676657665655476656554655454437665655465545443655454435443433276656554655454436554544354434332655454435443433254434332433232218776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110 (Nat.shiftLeft (Nat.land a 511) 2)) 15

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
theorem lookup_table : ∀ i : Fin 512, lookup i.val = weight i.val := by decide +kernel

theorem lookup_eq (a : Nat) : lookup a = wt a := by
  have lt : a &&& 511 < 512 := Nat.lt_succ_of_le Nat.and_le_right
  have hh : decode (a &&& 511) = decode a := by
    ext i
    have hbit : (511 : Nat).testBit i.val = true := by
      change (2^9-1 : Nat).testBit i.val = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
      exact i.isLt
    simp [decode, Nat.testBit_and, hbit]
  have eq : lookup (a &&& 511) = lookup a := by
    have he : (a &&& 511) &&& 511 = a &&& 511 := by simp [Nat.and_assoc]
    unfold lookup
    change (_ >>> (((a &&& 511) &&& 511) <<< 2)) &&& 15 = _
    rw [he]
    rfl
  rw [← eq, lookup_table ⟨_,lt⟩, weight_eq, wt, wt, hh]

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

def weighs (xs : List Nat) : List Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun a _ rest c =>
    let b := readAt xs (Nat.land c 15)
    (Nat.beq a b || Nat.beq (lookup a) (lookup b)) && rest (Nat.shiftRight c 4))

theorem weights_ok {orig xs : List Nat} {c : Nat} (h : weighs orig xs c = true) :
    (pick orig xs.length c).map wt = xs.map wt := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    let b := readAt orig (c &&& 15)
    change ((a == b || lookup a == lookup b) && weighs orig xs (c >>> 4)) = true at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, lookup_eq] at h
    rw [List.length_cons, pick, List.map_cons, List.map_cons, ih h.2]
    change wt b :: _ = _
    rcases h.1 with he | hw
    · rw [he]
    · rw [hw]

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
  let c := Nat.shiftRight cert 36
  let n := length rev
  Nat.beq (used cert 9) 511 &&
    Nat.beq (used c n) (Nat.sub (Nat.shiftLeft 1 n) 1) &&
    weighs xs xs c && improves cert xs xs c

open Canonical in
theorem canon_sound {rev : List Nat} {cert : Nat}
    (h : canonCheck rev cert = true) (tail : List Nat) :
    ¬ Best (rev.reverse ++ tail) := by
  let c := cert >>> 36
  let xs := reverseAux rev []
  change (used cert 9 == 511 && used c (length rev) == (1 <<< length rev)-1 &&
    weighs xs xs c && improves cert xs xs c) = true at h
  unfold xs at h
  simp only [Bool.and_eq_true, beq_iff_eq, length_eq, reverseAux_eq, List.append_nil,
    Nat.shiftLeft_eq, one_mul] at h
  obtain ⟨⟨⟨hr,hc⟩,hw⟩,hl⟩ := h
  obtain ⟨p,hp⟩ := has_perm (c := cert) (n := 9) hr
  have hperm := pick_perm rev.reverse (c := c) (by simpa only [List.length_reverse] using hc)
  intro hb
  apply hb _ (hperm.append_right tail) _ p (improves_lex p hp hl tail)
  rw [List.map_append, List.map_append, weights_ok hw]

end Link9

module

public import Covering17.Use8
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
A table stores membership of assignment m at bit 16*m. A transposition of
variables permutes those bits by two constant shifts, using the variable
columns as masks. A simultaneous permutation of the eight rows witnesses
that the transformation preserves the specified model.
-/

namespace Link8
open Finset

def perm8 {α : Type} [DecidableEq α] : List (α × α) → Equiv.Perm α
  | [] => Equiv.refl _
  | p :: ps => (perm8 ps).trans (Equiv.swap p.1 p.2)

def symOK (k : Fin 3) (xs : List (Col × Col)) (ys : List (Fin 8 × Fin 8)) : Bool :=
  xs.all (fun p => decide (p.1 < p.2)) &&
  decide (∀ (i : Col) (r : Fin 8),
      (code k (perm8 xs i)).testBit (perm8 ys r).val = (code k i).testBit r.val)

def xchg (d : Nat) (i j : Col) : Nat :=
  let x := var8 i
  let y := var8 j
  let z := x ^^^ y
  let δ := 16 * (2^j.val - 2^i.val)
  (d ^^^ (d &&& z)) ||| ((d >>> δ) &&& z &&& x) ||| ((d <<< δ) &&& z &&& y)

def shuffle8 (d : Nat) : List (Col × Col) → Nat
  | [] => d
  | p :: ps => xchg (shuffle8 d ps) p.1 p.2

def sym (d : Nat) (xs : List (Col × Col)) : Nat :=
  d &&& shuffle8 d xs

private theorem toggleOff {m i : Nat} (hi : m.testBit i = false) :
    m ^^^ 2^i = m + 2^i := by
  have hEven : Even (m / 2^i) := by
    rw [Nat.even_iff]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hi
    omega
  have h := Nat.div_add_mod (m ^^^ 2^i) (2^i)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero,
    Nat.div_self (Nat.two_pow_pos _), Nat.xor_one_of_even hEven, Nat.mul_add, Nat.mul_one] at h
  have t := Nat.div_add_mod m (2^i)
  omega

private theorem toggleOn {m i : Nat} (hi : m.testBit i = true) :
    (m ^^^ 2^i) + 2^i = m := by
  have h := toggleOff (m := m ^^^ 2^i) (i := i) (by simp [hi])
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at h
  exact h.symm

private theorem xchg_sound (d : Nat) {i j : Col} (hij : i < j) (m : Nat) (hm : m < 65536) :
    ∃ t < 65536, (∀ l : Col, t.testBit l.val = m.testBit (Equiv.swap i j l).val) ∧
      (d.testBit (16*t) = true → (xchg d i j).testBit (16*m) = true) := by
  have ne : i.val ≠ j.val := ne_of_lt hij
  by_cases e : m.testBit i.val = m.testBit j.val
  · refine ⟨m, hm, ?_, ?_⟩
    · intro l
      by_cases h : l = i
      · subst l
        rw [Equiv.swap_apply_left, e]
      by_cases g : l = j
      · subst l
        rw [Equiv.swap_apply_right, e]
      rw [Equiv.swap_apply_of_ne_of_ne h g]
    · intro hd
      simp [xchg, var8_bit _ hm, e, hd]
  · let t := m ^^^ 2^i.val ^^^ 2^j.val
    refine ⟨t, ?_, ?_, ?_⟩
    · exact Nat.xor_lt_two_pow (n := 16)
        (Nat.xor_lt_two_pow hm (Nat.pow_lt_pow_right (by decide) i.isLt))
        (Nat.pow_lt_pow_right (by decide) j.isLt)
    · intro l
      by_cases h : l = i
      · subst l
        cases hi : m.testBit i.val <;> cases hj : m.testBit j.val <;>
          simp [t, ne.symm, hi, hj] at e ⊢
      by_cases g : l = j
      · subst l
        cases hi : m.testBit i.val <;> cases hj : m.testBit j.val <;>
          simp [t, ne, hi, hj] at e ⊢
      rw [Equiv.swap_apply_of_ne_of_ne h g]
      have hi : i.val ≠ l.val := fun he => h (Fin.ext he.symm)
      have hj : j.val ≠ l.val := fun he => g (Fin.ext he.symm)
      simp [t, hi, hj]
    · intro hd
      have le : 2^i.val ≤ 2^j.val := Nat.pow_le_pow_right (by decide) (le_of_lt hij)
      cases hi : m.testBit i.val
      · have hj : m.testBit j.val = true := by cases he : m.testBit j.val <;> simp_all
        have h₁ := toggleOff hi
        have h₂ : t + 2^j.val = m ^^^ 2^i.val :=
          toggleOn (by simp [ne, hj])
        have hu : 16*m ≥ 16*(2^j.val - 2^i.val) := by omega
        have he : 16*m - 16*(2^j.val - 2^i.val) = 16*t := by omega
        simp [xchg, var8_bit _ hm, hi, hj, hu, he, hd]
      · have hj : m.testBit j.val = false := by cases he : m.testBit j.val <;> simp_all
        have h₁ := toggleOn hi
        have h₂ : t = (m ^^^ 2^i.val) + 2^j.val :=
          toggleOff (by simp [ne, hj])
        have he : 16*(2^j.val - 2^i.val) + 16*m = 16*t := by omega
        simp [xchg, var8_bit _ hm, hi, hj, he, hd]

private theorem shuffle8_sound (d : Nat) (xs : List (Col × Col))
    (ok : xs.all (fun p => decide (p.1 < p.2)) = true) (m : Nat) (hm : m < 65536) :
    ∃ t < 65536, (∀ i : Col, t.testBit i.val = m.testBit (perm8 xs i).val) ∧
      (d.testBit (16*t) = true → (shuffle8 d xs).testBit (16*m) = true) := by
  induction xs generalizing m with
  | nil => exact ⟨m, hm, fun _ => rfl, id⟩
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨t, ht, eb, go⟩ := xchg_sound (shuffle8 d ps) ok.1 m hm
    obtain ⟨u, hu, eb', go'⟩ := ih ok.2 t ht
    exact ⟨u, hu, fun i => (eb' i).trans (eb (perm8 ps i)), fun h => go (go' h)⟩

private theorem perm8_ext {k : Fin 3} {b : B} (hb : Extension (model k) b)
    (low : ∀ i, (b i).card ≤ 2) (p : Equiv.Perm Col) (q : Equiv.Perm (Fin 8))
    (he : ∀ (i : Col) (r : Fin 8),
        (code k (p i)).testBit (q r).val = (code k i).testBit r.val) :
    Extension (model k) (fun i => b (p i)) := by
  have hit (i : Col) (r : Fin 8) : q r ∈ model k (p i) ↔ r ∈ model k i := by
    simp [model, he i r]
  constructor
  · exact fun i => hb.cap (p i)
  · intro r
    refine Eq.trans (card_equiv p ?_) (hb.rows r)
    intro i
    simp
  · intro i j m n full
    apply hb.four _ _ _ _
    ext r
    obtain ⟨s, rfl⟩ := q.surjective r
    have hs : s ∈ model k i ∪ model k j ∪ model k m ∪ model k n := by
      rw [full]; exact mem_univ _
    simp only [mem_union, hit, mem_univ, iff_true] at hs ⊢
    exact hs
  · intro i j _ h
    exact False.elim ((show (b (p i)).card ≠ 3 from ne_of_lt ((low (p i)).trans_lt (by decide))) h)

theorem symKeeps {k d xs ys} (h : Keeps k d) (ok : symOK k xs ys = true) :
    Keeps k (sym d xs) := by
  rw [symOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  intro m hm
  rw [sym, Nat.testBit_and, h _ hm, Bool.true_and]
  obtain ⟨lt, b, extn, low, r, hr⟩ := hm
  obtain ⟨t, ht, eb, go⟩ := shuffle8_sound d xs ok.1 m lt
  apply go
  apply h
  refine ⟨ht, _, perm8_ext extn low (perm8 xs) (perm8 ys) ok.2, fun i => low _, r, ?_⟩
  intro i
  rw [eb]
  exact hr _

end Link8

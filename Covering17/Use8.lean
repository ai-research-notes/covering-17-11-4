module

public import Covering17.Spec8
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Link8
def Used (k : Fin 3) (j : Nat) : Prop := j < 65536 ∧ ∃ b : B,
  Extension (model k) b ∧ (∀ i, (b i).card ≤ 2) ∧
  ∃ r : Fin 6, ∀ i : Col, j.testBit i.val = true ↔ r ∉ b i
def Keeps (k : Fin 3) (d : Nat) : Prop := ∀ j, Used k j → d.testBit (16*j) = true

namespace Lane
def lane (x j : ℕ) : ℕ := (x >>> (16*j)) % 65536

/-- Concatenate two tables with k digits in the first table. -/
def stack (k x y : ℕ) := x ||| (y <<< (16*k))

def ones : ℕ → ℕ
  | 0 => 1
  | n+1 => stack (2^n) (ones n) (ones n)

/-- Variable i on the table of all assignments to n variables. -/
def column (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if i = n then stack (2^n) 0 (ones n)
    else stack (2^n) (column i n) (column i n)

theorem low (x : ℕ) : lane x 0 = x % 65536 := by simp [lane]

theorem next (x j : ℕ) : lane x (j+1) = lane (x / 65536) j := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add]
  rw [Nat.mul_comm (2 ^ (16*j))]
  rfl

theorem lane_bit (x j i : ℕ) :
    (lane x j).testBit i = (decide (i < 16) && x.testBit (16*j+i)) := by
  change ((x >>> (16*j)) % 2 ^ 16).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem lane_and (x y j : ℕ) :
    lane (x &&& y) j = lane x j &&& lane y j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, Nat.testBit_and, Nat.testBit_and, lane_bit, lane_bit]
  cases decide (i < 16) <;> simp

/-- An explicit carry condition suffices for all digits, by induction
from the least significant digit. -/
theorem lane_add {x y : ℕ} (safe : ∀ j, lane x j + lane y j < 65536) (j : ℕ) :
    lane (x+y) j = lane x j + lane y j := by
  induction j generalizing x y with
  | zero =>
    have hs := safe 0
    rw [low, low] at hs
    rw [low, low, low]
    omega
  | succ j ih =>
    have hs := safe 0
    rw [low, low] at hs
    have hdiv : (x+y) / 65536 = x / 65536 + y / 65536 := by omega
    rw [next, next, next, hdiv]
    apply ih
    intro k
    rw [← next, ← next]
    exact safe (k+1)

theorem lane_mul {x n : ℕ} (hx : ∀ j, lane x j ≤ 1) (hn : n < 65536) (j : ℕ) :
    lane (x*n) j = lane x j * n := by
  induction n generalizing j with
  | zero => simp [lane]
  | succ n ih =>
    have h := ih (by omega) j
    rw [Nat.mul_succ, lane_add _ j, h, Nat.mul_succ]
    intro k
    rw [ih (by omega) k]
    have hk := Nat.mul_le_mul_right n (hx k)
    have hxk := hx k
    omega

theorem stackLow (x y : ℕ) {j k : ℕ} (hj : j < k) :
    lane (stack k x y) j = lane x j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, lane_bit, stack, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 16
  · simp [show ¬(16*j+i ≥ 16*k) by omega]
  · simp [hi]

theorem stackHigh {x : ℕ} (y j k : ℕ) (hx : lane x (k+j) = 0) :
    lane (stack k x y) (k+j) = lane y j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, lane_bit, stack, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h0 := lane_bit x (k+j) i
  rw [hx] at h0
  by_cases hi : i < 16
  · simp only [hi, decide_true, Bool.true_and, Nat.zero_testBit] at h0
    simp [h0.symm, show 16*(k+j)+i ≥ 16*k by omega, show 16*(k+j)+i-16*k = 16*j+i by omega]
  · simp [hi]

theorem lane_ones (n j : ℕ) : lane (ones n) j = if j < 2^n then 1 else 0 := by
  induction n generalizing j with
  | zero =>
    cases j
    · decide
    · rw [ones, next]
      simp [lane]
  | succ n ih =>
    rw [ones,pow_succ]
    by_cases h : j < 2^n
    · rw [stackLow _ _ h,ih]
      simp [h,show j < 2^n*2 by omega]
    · let t := j - 2^n
      have ej : j = 2^n+t := by unfold t; omega
      rw [ej, stackHigh _ _ _ (by rw [ih]; simp), ih]
      split <;> split <;> omega

theorem colBound (i n j : ℕ) : lane (column i n) j ≤ lane (ones n) j := by
  induction n generalizing j with
  | zero => simp [column,lane]
  | succ n ih =>
    have hzero (t : ℕ) : lane (ones n) (2^n+t) = 0 := by rw [lane_ones]; simp
    have hcol (t : ℕ) : lane (column i n) (2^n+t) = 0 :=
      Nat.eq_zero_of_le_zero ((ih _).trans_eq (hzero t))
    rw [column,ones]
    by_cases h : j < 2^n
    · split
      · rw [stackLow _ _ h]; simp [lane]
      · rw [stackLow _ _ h,stackLow _ _ h]; apply ih
    · let t := j - 2^n
      have ej : j = 2^n+t := by unfold t; omega
      rw [ej,stackHigh (ones n) _ _ (hzero t)]
      split
      · rw [stackHigh _ _ _ (by simp [lane])]
      · rw [stackHigh _ _ _ (hcol t)]; apply ih

theorem colUnit (i n j : ℕ) : lane (column i n) j ≤ 1 := by
  refine (colBound i n j).trans ?_
  rw [lane_ones]; split <;> decide

theorem col_eq (i n j : ℕ) (hi : i < n) (hj : j < 2^n) :
    lane (column i n) j = (j.testBit i).toNat := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [column]
    by_cases h : j < 2^n
    · split
      next he => subst i;rw [stackLow _ _ h, Nat.testBit_lt_two_pow h];simp [lane]
      next he => rw [stackLow _ _ h];exact ih j (by omega) h
    · let t := j - 2^n
      have ej : j = 2^n+t := by unfold t; omega
      rw [pow_succ] at hj
      have ht : t < 2^n := by omega
      rw [ej]
      split
      next he =>
        subst i
        rw [stackHigh _ _ _ (by simp [lane]),lane_ones]
        simp [ht,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
          (show 2^n ≤ 2^n+t by omega) (show 2^n+t < 2^(n+1) by rw [pow_succ];omega)]
      next he =>
        have h0 := colBound i n (2^n+t)
        rw [lane_ones] at h0
        rw [if_neg (show ¬2^n+t < 2^n by omega)] at h0
        replace h0 := Nat.eq_zero_of_le_zero h0
        rw [stackHigh _ _ _ h0, ih t (by omega) ht]
        congr 1
        rw [Nat.testBit_two_pow_add_gt (by omega : i < n)]
end Lane
open Lane
def var8 (i : Col) : Nat := column i.val 16
theorem var8_bit (i : Col) {j : Nat} (hj : j < 65536) :
    (var8 i).testBit (16*j) = j.testBit i.val := by
  have t := lane_bit (var8 i) j 0
  rw [var8,col_eq _ _ _ i.isLt hj] at t
  cases e : j.testBit i.val <;> simp [e,var8] at t ⊢ <;> exact t
end Link8

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace C17_11_4.Fast94

abbrev Bit5 := Fin 5 → Bool
def wt (m : Bit5) : ℕ := ∑ i : Fin 5, if m i then 1 else 0

structure Side where
  T : Fin 6 → Bit5
  P : Fin 3 → Fin 3 → Bit5

def hits (X : Side) (d : Fin 6) (g a h b : Fin 3) (i : Fin 5) : Prop :=
  X.T d i = true ∧ X.P g a i = false ∧ X.P h b i = false

structure Local (X : Side) : Prop where
  loads : ∀ i : Fin 5, (∑ d : Fin 6, if X.T d i then 1 else 0 : ℕ) =
    1 + ∑ g : Fin 3, ∑ a : Fin 3, if X.P g a i then 1 else 0
  bound : ∀ g a, wt (X.P g a) ≤ 3
  cross : ∀ d g a h b, g ≠ h → ∃ i, hits X d g a h b i

structure Joint (X Y : Side) : Prop where
  left : Local X
  right : Local Y
  pdeg : ∀ g a, wt (X.P g a) + wt (Y.P g a) ≤ 3
  tdeg : ∀ d, 6 ≤ wt (X.T d) + wt (Y.T d)
  dd : ∀ d e g a h b, d ≠ e → g ≠ h →
    (∃ i, hits X d g a h b i ∧ X.T e i = true) ∨
    (∃ i, hits Y d g a h b i ∧ Y.T e i = true)
  da : ∀ d g a h b k c, g ≠ h → (g,a) ≠ (k,c) → (h,b) ≠ (k,c) →
    (∃ i, hits X d g a h b i ∧ X.P k c i = false) ∨
    (∃ i, hits Y d g a h b i ∧ Y.P k c i = false)
end C17_11_4.Fast94

namespace C17_11_4.Fast94

def bval (m : Bit5) : ℕ := ∑ i : Fin 5, if m i then 2^i.val else 0
def key (m : Bit5) : ℕ := wt m * 32 + bval m

structure Ordered (X : Side) : Prop where
  tord : ∀ d e, d < e → key (X.T d) ≤ key (X.T e)
  rord : ∀ d i j, i < j → (∀ e, e < d → X.T e i = X.T e j) →
    X.T d i = false → X.T d j = false
  pord : ∀ g a b, a < b → key (X.P g b) ≤ key (X.P g a)
  gord : ∀ g h a, g < h → (∀ b, b < a → key (X.P g b) = key (X.P h b)) →
    key (X.P h a) ≤ key (X.P g a)
end C17_11_4.Fast94

/-! Bit-sliced natural arithmetic. A column is a natural number, a row is
one of its bit positions. No machine arithmetic enters the proofs. -/
namespace C17_11_4.Ribbon


def ones (n : ℕ) := (1 <<< n : ℕ) - 1
@[simp] theorem bit_ones (n j : ℕ) : Nat.testBit (ones n) j = true ↔ j < n := by
  simp [ones, Nat.shiftLeft_eq]

def except (a b : ℕ) := a ^^^ (a &&& b)
@[simp] theorem bit_except (a b j : ℕ) : Nat.testBit (except a b) j = true ↔
    Nat.testBit a j = true ∧ Nat.testBit b j = false := by
  simp only [except, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> decide

def meet (u : ℕ) (l : List ℕ) : ℕ := l.foldr Nat.land u
def join (l : List ℕ) : ℕ := l.foldr Nat.lor 0
@[simp] theorem bit_meet (u j : ℕ) (l : List ℕ) : Nat.testBit (meet u l) j = true ↔
    Nat.testBit u j = true ∧ ∀ x ∈ l, Nat.testBit x j = true := by
  induction l with
  | nil => simp [meet]
  | cons x l ih =>
    change Nat.testBit (x &&& meet u l) j = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,ih]
    simp [and_left_comm]
@[simp] theorem bit_join (j : ℕ) (l : List ℕ) : Nat.testBit (join l) j = true ↔
    ∃ x ∈ l, Nat.testBit x j = true := by
  induction l with
  | nil => simp [join]
  | cons x l ih =>
    change Nat.testBit (x ||| join l) j = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp [Nat.testBit]

def allF (u n : ℕ) (f : Fin n → ℕ) := meet u (List.ofFn f)
def anyF (n : ℕ) (f : Fin n → ℕ) := join (List.ofFn f)
@[simp] theorem bit_allF (u n j : ℕ) (f : Fin n → ℕ) : Nat.testBit (allF u n f) j = true ↔
    Nat.testBit u j = true ∧ ∀ i, Nat.testBit (f i) j = true := by
  simp [allF,List.mem_ofFn]
@[simp] theorem bit_anyF (n j : ℕ) (f : Fin n → ℕ) : Nat.testBit (anyF n f) j = true ↔
    ∃ i, Nat.testBit (f i) j = true := by
  simp [anyF,List.mem_ofFn]

/-- Little-endian columns for many independent natural numbers. -/
abbrev Num := List ℕ

def val (j : ℕ) : Num → ℕ
  | [] => 0
  | a :: t => (Nat.testBit a j).toNat + 2 * val j t

@[simp] theorem val_zero (j : ℕ) : val j [] = 0 := rfl
@[simp] theorem val_singleton (j a : ℕ) : val j [a] = (Nat.testBit a j).toNat := by
  simp [val]

def inc (c : ℕ) : Num → Num
  | [] => [c]
  | x :: xs => (x ^^^ c) :: inc (x &&& c) xs

@[simp] theorem val_inc (j c : ℕ) (xs : Num) : val j (inc c xs) = val j xs + (Nat.testBit c j).toNat := by
  induction xs generalizing c with
  | nil => simp [inc]
  | cons x xs ih =>
    rw [inc, val, ih, val, Nat.testBit_xor, Nat.testBit_and]
    cases x.testBit j <;> cases c.testBit j <;> simp <;> omega

def adc (xs ys : Num) (c : ℕ) : Num :=
  match xs,ys with
  | [], y => inc c y
  | x :: xs, [] => inc c (x :: xs)
  | x :: xs, y :: ys =>
    (x ^^^ y ^^^ c) :: adc xs ys ((x &&& y) ||| ((x ^^^ y) &&& c))

@[simp] theorem val_adc (j c : ℕ) (xs ys : Num) : val j (adc xs ys c) =
    val j xs + val j ys + (Nat.testBit c j).toNat := by
  induction xs generalizing ys c with
  | nil => simp [adc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [adc]
    | cons y ys =>
      rw [adc, val, ih, val, val]
      simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or]
      cases x.testBit j <;> cases y.testBit j <;> cases c.testBit j <;> simp <;> omega

def plus (x y : Num) := adc x y 0
@[simp] theorem val_plus (j : ℕ) (xs ys : Num) :
    val j (plus xs ys) = val j xs + val j ys := by simp [plus]

theorem bit_join_pos (j : ℕ) (xs : Num) : Nat.testBit (join xs) j = true ↔ 0 < val j xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change Nat.testBit (x ||| join xs) j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, val]
    cases x.testBit j <;> simp

/-- Compare, breaking ties with a Boolean column. -/
def cmp (xs ys : Num) (c : ℕ) : ℕ :=
  match xs,ys with
  | [], y => join y ||| c
  | x :: xs, [] => except c (join (x :: xs))
  | x :: xs, y :: ys => cmp xs ys ((y &&& c) ||| except (y ||| c) x)

theorem bit_cmp (j c : ℕ) (xs ys : Num) : Nat.testBit (cmp xs ys c) j = true ↔
    val j xs < val j ys ∨ (val j xs = val j ys ∧ Nat.testBit c j = true) := by
  induction xs generalizing ys c with
  | nil =>
    rw [cmp,Nat.testBit_or,Bool.or_eq_true,bit_join_pos,val_zero]
    cases c.testBit j <;> simp
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [cmp,bit_except, Bool.eq_false_iff,Ne,bit_join_pos,val_zero]
      cases c.testBit j <;> simp
    | cons y ys =>
      rw [cmp,ih,Nat.testBit_or,Bool.or_eq_true,bit_except,
        Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,val,val]
      cases x.testBit j <;> cases y.testBit j <;> cases c.testBit j <;> simp <;> omega

def le (u : ℕ) (xs ys : Num) := cmp xs ys u
def lt (xs ys : Num) := cmp xs ys 0

theorem bit_le {u j : ℕ} (h : Nat.testBit u j = true) (xs ys : Num) :
    Nat.testBit (le u xs ys) j = true ↔ val j xs ≤ val j ys := by
  rw [le,bit_cmp]
  simp only [h,and_true]
  omega
@[simp] theorem bit_lt (j : ℕ) (xs ys : Num) :
    Nat.testBit (lt xs ys) j = true ↔ val j xs < val j ys := by simp [lt,bit_cmp]

def count (n : ℕ) (f : Fin n → ℕ) := (List.ofFn f).foldr inc []
def total (n : ℕ) (f : Fin n → Num) := (List.ofFn f).foldr plus []

theorem val_count (j n : ℕ) (f : Fin n → ℕ) : val j (count n f) =
    ∑ i, (Nat.testBit (f i) j).toNat := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    unfold count
    rw [List.ofFn_succ, List.foldr_cons, val_inc, Fin.sum_univ_succ]
    exact (congrArg (· + (Nat.testBit (f 0) j).toNat) (ih (fun i => f i.succ))).trans (Nat.add_comm _ _)

theorem val_total (j n : ℕ) (f : Fin n → Num) : val j (total n f) =
    ∑ i, val j (f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    unfold total
    rw [List.ofFn_succ, List.foldr_cons, val_plus, Fin.sum_univ_succ]
    exact congrArg (val j (f 0) + ·) (ih (fun i => f i.succ))

end C17_11_4.Ribbon

/-!
All extensions by one 5-bit word are considered. After a row predicate is
tested, surviving rows are moved into a shorter table. The moves may be
arbitrary. The checker verifies that they preserve every surviving row.
-/
namespace C17_11_4.Ribbon

abbrev Txt := ℕ → Fin 5 → Bool
abbrev Table := ℕ → Fin 5 → ℕ

def Agree (A : Table) (S : Txt) (t j : ℕ) :=
  ∀ v < t, ∀ i, (A v i).testBit j = S v i

def Contains (A : Table) (n t : ℕ) (S : Txt) :=
  ∃ j < n, Agree A S t j

def dup (n x : ℕ) :=
  let a := x &&& ones n
  a ||| (a <<< n)

def liftBit (n j : ℕ) (b : Bool) := if b then n+j else j

theorem lift_lt {n j : ℕ} (h : j < n) (b : Bool) : liftBit n j b < 2*n := by
  unfold liftBit
  split <;> omega

theorem dup_bit {n j : ℕ} (h : j < n) (b : Bool) (x : ℕ) :
    (dup n x).testBit (liftBit n j b) = x.testBit j := by
  have ho := (bit_ones n j).mpr h
  have hn : (ones n).testBit (n+j) = false := by
    rw [Bool.eq_false_iff,Ne,bit_ones]; omega
  cases b <;> simp [dup,liftBit,ho,hn,show ¬j ≥ n by omega]

theorem fresh_bit {n j : ℕ} (h : j < n) (b : Bool) :
    (ones n <<< n).testBit (liftBit n j b) = b := by
  cases b <;> simp [liftBit,(bit_ones n j).mpr h,show ¬j ≥ n by omega]

def expandBits (n t : ℕ) (A : Table) : ℕ → Table
  | 0 => A
  | k+1 => fun v i =>
    let m := 2^k*n
    if v = t ∧ i.val = k then ones m <<< m
    else dup m (expandBits n t A k v i)

theorem expandBits_ok {n t : ℕ} {A : Table} {S : Txt} (h : Contains A n t S) (k : ℕ) :
    ∃ j < 2^k*n, Agree (expandBits n t A k) S t j ∧
       ∀ i : Fin 5, i.val < k → (expandBits n t A k t i).testBit j = S t i := by
  induction k with
  | zero =>
    obtain ⟨j,hj,hA⟩ := h
    exact ⟨j,by simpa using hj,hA,fun i h0 => by omega⟩
  | succ k ih =>
    obtain ⟨j,hj,hA,hT⟩ := ih
    let b := if hk : k < 5 then S t ⟨k,hk⟩ else false
    refine ⟨liftBit (2^k*n) j b,?_,?_,?_⟩
    · rw [pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 _ n]
      exact lift_lt hj b
    · intro v hv i
      simp only [expandBits,show v ≠ t by omega,false_and,ite_false,dup_bit hj,hA v hv]
    · intro i hi
      rw [expandBits]
      dsimp only
      split
      · next he =>
        rw [fresh_bit hj]
        simp [b,← he.2]
      · next he =>
        rw [dup_bit hj]
        exact hT i (by omega)

abbrev expand (n t : ℕ) (A : Table) := expandBits n t A 5
theorem expand_ok {n t : ℕ} {A : Table} {S : Txt} (h : Contains A n t S) :
    Contains (expand n t A) (32*n) (t+1) S := by
  obtain ⟨j,hj,hA,hT⟩ := expandBits_ok h 5
  refine ⟨j,hj,?_⟩
  intro v hv i
  by_cases hvt : v = t
  · subst v; exact hT i i.isLt
  · exact hA v (by omega) i

structure Shift where
  stay : ℕ
  take : ℕ
  dist : ℕ

def Shift.run (s : Shift) (x : ℕ) := (x &&& s.stay) ||| ((x &&& s.take) >>> s.dist)
def Shift.next (s : Shift) := s.stay ||| (s.take >>> s.dist)
def Shift.safe (s : Shift) (live : ℕ) :=
  except live (s.stay ||| s.take) == 0 &&
  (s.take >>> s.dist) <<< s.dist == s.take &&
  s.stay &&& (s.take >>> s.dist) == 0

theorem Shift.safe_ok {s : Shift} {live j : ℕ} (ok : s.safe live = true)
    (hj : live.testBit j = true) :
    ∃ k, s.next.testBit k = true ∧ ∀ x, (s.run x).testBit k = x.testBit j := by
  simp only [safe,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨hcover,hlo⟩,hdis⟩ := ok
  have cov : (s.stay ||| s.take).testBit j = true := by
    by_contra hh
    have hh' := (bit_except live (s.stay ||| s.take) j).mpr ⟨hj,by simpa using hh⟩
    simp [hcover] at hh'
  rw [Nat.testBit_or,Bool.or_eq_true] at cov
  rcases cov with hs|ht
  · have ht : s.take.testBit (s.dist+j) = false := by
      have hh := congrArg (fun a : ℕ => a.testBit j) hdis
      simpa [hs] using hh
    exact ⟨j,by simp [next,hs],fun x => by simp [run,hs,ht]⟩
  · have ge : j ≥ s.dist := by
      have hh := congrArg (fun a : ℕ => a.testBit j) hlo
      simp [ht] at hh
      exact hh.1
    have hplus : s.dist+(j-s.dist) = j := by omega
    have hs : s.stay.testBit (j-s.dist) = false := by
      have hh := congrArg (fun a : ℕ => a.testBit (j-s.dist)) hdis
      simpa [ht,hplus] using hh
    exact ⟨j-s.dist,by simp [next,ht,hplus],fun x => by simp [run,hs,ht,hplus]⟩

def move (xs : List Shift) (x : ℕ) := xs.foldl (fun v s => s.run v) x

def check (m live : ℕ) : List Shift → Bool
  | [] => live >>> m == 0
  | s :: xs => s.safe live && check m s.next xs

theorem check_ok {m j live : ℕ} (xs : List Shift) (ok : check m live xs = true)
    (hj : live.testBit j = true) :
    ∃ k < m, ∀ x, (move xs x).testBit k = x.testBit j := by
  induction xs generalizing j live with
  | nil =>
    simp only [check,beq_iff_eq] at ok
    refine ⟨j,?_,fun x => rfl⟩
    by_contra h
    have he := congrArg (fun a : ℕ => a.testBit (j-m)) ok
    simp [show m+(j-m)=j by omega,hj] at he
  | cons s xs ih =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨k,hk,he⟩ := Shift.safe_ok ok.1 hj
    obtain ⟨l,hl,hf⟩ := ih ok.2 hk
    refine ⟨l,hl,fun x => ?_⟩
    exact (hf (s.run x)).trans (he x)

/-- Parallel prefix parity. Only used to propose shifts. Soundness does
not require this function or the planner to compute good proposals. -/
def prefixXor (mask : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | r+1, y =>
    let v := prefixXor mask r y
    v ^^^ ((v <<< (1 <<< r)) &&& mask)

def planLoop (mask depth : ℕ) : ℕ → ℕ → ℕ → ℕ → List Shift
  | 0, _, _, _ => []
  | r+1, d, live, holes =>
    let par := prefixXor mask depth holes
    let take := live &&& par
    let s : Shift := ⟨live ^^^ take,take,d⟩
    s :: planLoop mask depth r (d+d) s.next (except holes par)

def plan (n live : ℕ) :=
  let mask := ones n
  let depth := n.log2 + 1
  planLoop mask depth depth 1 live (((mask ^^^ live) <<< 1) &&& mask)

def audit (m t live : ℕ) (xs : List Shift) (pre post : Table) :=
  check m live xs &&
    (List.finRange t).all fun v =>
      (List.finRange 5).all fun i => move xs (pre v.val i) == post v.val i

theorem audit_ok {m t live j : ℕ} {xs : List Shift} {pre post : Table}
    {S : Txt} (ok : audit m t live xs pre post = true)
    (hj : live.testBit j = true) (h : Agree pre S t j) : Contains post m t S := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    beq_iff_eq] at ok
  obtain ⟨k,hk,he⟩ := check_ok xs ok.1 hj
  refine ⟨k,hk,?_⟩
  intro v hv i
  rw [← show move xs (pre v i) = post v i from ok.2 ⟨v,hv⟩ i]
  exact (he (pre v i)).trans (h v hv i)

end C17_11_4.Ribbon

/-! Sound pruning rules for the two kinds of variables.
Registers 0–5 store memberships of points of D. The remaining nine
registers store omissions, taking one point from each group in turn. -/

namespace C17_11_4.Fast94
open Ribbon

def pos (g a : Fin 3) : ℕ := 6 + 3*a.val + g.val

def textOf (X : Side) : Txt := fun v =>
  if hv : v < 6 then X.T ⟨v,hv⟩ else
    X.P ⟨v%3, by omega⟩ ⟨(v/3+1)%3, by omega⟩

@[simp] theorem text_T (X : Side) (d : Fin 6) : textOf X d.val = X.T d := by
  simp [textOf,d.isLt]
@[simp] theorem text_P (X : Side) (g a : Fin 3) : textOf X (pos g a) = X.P g a := by
  rw [textOf,dite_eq_right (by unfold pos; omega)]
  congr 1 <;> apply Fin.ext <;> dsimp [pos] <;> omega

def atLane (A : Table) (j : ℕ) : Side where
  T d i := (A d.val i).testBit j
  P g a i := (A (pos g a) i).testBit j

theorem atLane_eq {A : Table} {j : ℕ} {X : Side}
    (h : Agree A (textOf X) 15 j) : atLane A j = X := by
  have ht : (atLane A j).T = X.T := by
    funext d i
    exact (h d.val (by omega) i).trans (by rw [text_T])
  have hp : (atLane A j).P = X.P := by
    funext g a i
    exact (h (pos g a) (by unfold pos; omega) i).trans (by rw [text_P])
  cases X
  exact congrArg₂ Side.mk ht hp

structure Candidate (X : Side) : Prop where
  loc : Local X
  ord : Ordered X
  many : 18 ≤ ∑ d, wt (X.T d)

/-- Number of incidences with D in a particular row. -/
def load (X : Side) (i : Fin 5) : ℕ := ∑ d, (X.T d i).toNat

theorem load_eq (X : Side) (h : Local X) (i : Fin 5) :
    load X i = 1 + ∑ g, ∑ a, (X.P g a i).toNat := by
  simpa [load,Bool.toNat] using h.loads i

theorem use {X : Side} (h : Local X) (g a : Fin 3) (d : Fin 6) :
    ∃ i, X.T d i = true ∧ X.P g a i = false := by
  let r : Fin 3 := if g = 0 then 1 else 0
  obtain ⟨i,hi,hj,-⟩ := h.cross d g a r a (by unfold r; split <;> omega)
  exact ⟨i,hi,hj⟩

theorem some_omit {X : Side} (h : Local X) (i : Fin 5) (hi : 2 ≤ load X i) :
    ∃ g a, X.P g a i = true := by
  by_contra hn
  have hall : ∀ g a, X.P g a i = false := fun g a => by
    cases hh : X.P g a i
    · rfl
    · exact False.elim (hn ⟨g,a,hh⟩)
  rw [load_eq X h] at hi
  simp [hall] at hi

theorem use_dense {X : Side} (h : Local X) (g a : Fin 3) (d : Fin 6) (i : Fin 5)
    (hi : 4 ≤ load X i) :
    ∃ k, X.T d k = true ∧ X.P g a k = false ∧ k ≠ i := by
  by_cases hop : X.P g a i = true
  · obtain ⟨k,hk,ha⟩ := use h g a d
    exact ⟨k,hk,ha,by intro he; subst k; simp [hop] at ha⟩
  have hn : ∃ r b, g ≠ r ∧ X.P r b i = true := by
    by_contra nc
    have hr : ∀ r, g ≠ r → ∀ b, X.P r b i = false := by
      intro r hgr b
      cases hh : X.P r b i
      · rfl
      · exact False.elim (nc ⟨r,b,hgr,hh⟩)
    rw [load_eq X h,Finset.sum_eq_single g] at hi
    · have hu : ∑ b, (X.P g b i).toNat ≤ ∑ b : Fin 3, if b=a then 0 else 1 := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        by_cases hb : b = a
        · subst b; simp [Bool.eq_false_iff.mpr hop]
        · simp [hb]; cases X.P g b i <;> decide
      have hs : ∀ a : Fin 3, (∑ b : Fin 3, if b=a then 0 else 1 : ℕ) = 2 := by decide +kernel
      rw [hs] at hu
      omega
    · intro r _ hr'
      simp [hr r (Ne.symm hr')]
    · simp
  obtain ⟨r,b,hgr,hb⟩ := hn
  obtain ⟨k,hk,ha,hb'⟩ := h.cross d g a r b hgr
  exact ⟨k,hk,ha,by intro he; subst k; simp [hb] at hb'⟩

def imp (u a b : ℕ) := except u a ||| b
theorem imp_ok {u a b j : ℕ} (hu : u.testBit j = true)
    (f : a.testBit j = true → b.testBit j = true) :
    (imp u a b).testBit j = true := by
  simp only [imp,Nat.testBit_or,Bool.or_eq_true,bit_except]
  cases hh : a.testBit j
  · exact .inl ⟨hu,rfl⟩
  · exact .inr (f hh)

def keyC (f : Fin 5 → ℕ) : Ribbon.Num :=
  f 0 :: f 1 :: f 2 :: f 3 :: f 4 :: count 5 f

theorem keyC_val (j : ℕ) (f : Fin 5 → ℕ) (m : Bit5)
    (h : ∀ i, (f i).testBit j = m i) : val j (keyC f) = key m := by
  unfold keyC
  rw [val,val,val,val,val,val_count]
  simp only [h,key,wt,bval,Fin.sum_univ_succ]
  have toNm (b : Bool) (z : ℕ) : (if b then z else 0) = b.toNat * z := by cases b <;> simp
  simp only [toNm]
  simp
  omega

def rC (A : Table) (i : Fin 5) := count 6 (fun d => A d.val i)

theorem rC_val {A : Table} {X : Side} {t j : ℕ}
    (h : Agree A (textOf X) t j) (ht : 6 ≤ t) (i : Fin 5) :
    val j (rC A i) = load X i := by
  rw [rC,val_count,load]
  exact Finset.sum_congr rfl fun d _ => congrArg Bool.toNat <|
    (h d.val (by omega) i).trans (by rw [text_T])

def lit (u : ℕ) (x : ℕ) : Ribbon.Num :=
  (List.finRange 6).map fun i => if x.testBit i then u else 0

theorem lit_val {u j : ℕ} (hu : u.testBit j = true) (x : ℕ) (hx : x < 64) :
    val j (lit u x) = x := by
  have l : ∀ x : Fin 64, val 0 (lit 1 x.val) = x.val := by decide +kernel
  have g : ∀ (l : List (Fin 6)), val j (l.map fun i : Fin 6 => if x.testBit i.val then u else 0) =
      val 0 (l.map fun i : Fin 6 => if x.testBit i.val then 1 else 0) := by
    intro a
    induction a with
    | nil => rfl
    | cons i a ih =>
      rw [List.map_cons,List.map_cons,val,val,ih]
      cases x.testBit i.val <;> simp [hu]
  exact (g (List.finRange 6)).trans (l ⟨x,hx⟩)

def dStep (u : ℕ) (A : Table) (d : Fin 6) :=
  anyF 5 (A d.val) &&&
  (allF u d.val fun e => le u (keyC (A e.val)) (keyC (A d.val))) &&&
  (allF u 4 fun i =>
    let a := i.castSucc
    let b := i.succ
    imp u (A d.val b)
      (A d.val a ||| anyF d.val (fun e => A e.val a ^^^ A e.val b)))

theorem dStep_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (d : Fin 6)
    (ha : Agree A (textOf X) (d.val+1) j) : (dStep u A d).testBit j = true := by
  have hT : ∀ e : Fin 6, e ≤ d → ∀ i, (A e.val i).testBit j = X.T e i := by
    intro e he i
    exact (ha e.val (by omega) i).trans (by rw [text_T])
  simp only [dStep,Nat.testBit_and,Bool.and_eq_true,bit_anyF,bit_allF]
  refine ⟨⟨?_,hu,?_⟩,hu,?_⟩
  · obtain ⟨i,hi,-⟩ := use h.loc 0 0 d
    exact ⟨i,(hT d le_rfl i).trans hi⟩
  · intro e
    let k : Fin 6 := ⟨e.val,by omega⟩
    rw [bit_le hu,keyC_val j _ _ (hT d le_rfl)]
    have hk : k < d := e.isLt
    exact (keyC_val j _ _ (hT k hk.le)).le.trans (h.ord.tord k d hk)
  · intro i
    apply imp_ok hu
    intro hb
    rw [Nat.testBit_or,Bool.or_eq_true,bit_anyF,hT d le_rfl]
    by_cases v : ∀ e, e < d → X.T e i.castSucc = X.T e i.succ
    · left
      by_contra hh
      rw [hT d le_rfl,h.ord.rord d i.castSucc i.succ Fin.castSucc_lt_succ v
        (Bool.eq_false_iff.mpr hh)] at hb
      contradiction
    · right
      by_contra hn
      apply v
      intro e he
      by_contra hne
      refine hn ⟨⟨e.val,he⟩,?_⟩
      change (A e.val i.castSucc ^^^ A e.val i.succ).testBit j = true
      rw [Nat.testBit_xor,hT e he.le,hT e he.le]
      exact (show ∀ x y : Bool, x ≠ y → (x ^^ y) = true by decide) _ _ hne

end C17_11_4.Fast94

namespace C17_11_4.Fast94
open Ribbon

theorem all_ok {u n j : ℕ} {f : Fin n → ℕ} (hu : u.testBit j = true)
    (h : ∀ i, (f i).testBit j = true) : (allF u n f).testBit j = true :=
  (bit_allF u n j f).mpr ⟨hu,h⟩

def single (A : Table) (i k : Fin 5) (d : Fin 6) :=
  anyF 5 (fun b => if b ≠ i ∧ b ≠ k then A d.val b else 0)

/-- A row with r entries of D omits r-1 of the nine remaining points.
If r ≥ 2 we can take one omitted point. If a second row has at least
four entries of D, a D-point must still occur outside both rows. -/
def dFilter (u : ℕ) (A : Table) :=
  le u (lit u 18) (total 6 (fun d => count 5 (A d.val))) &&&
  (allF u 5 fun i =>
    join (rC A i) &&&
    imp u (le u (lit u 2) (rC A i))
      ((allF u 6 (single A i i)) &&&
       allF u 5 (fun k => imp u (le u (lit u 4) (rC A k))
         (allF u 6 (single A i k)))))

theorem dFilter_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) 6 j) :
    (dFilter u A).testBit j = true := by
  have ht : ∀ d : Fin 6, ∀ i, (A d.val i).testBit j = X.T d i :=
    fun d i => (ha d.val d.isLt i).trans (by rw [text_T])
  rw [dFilter,Nat.testBit_and,Bool.and_eq_true,bit_le hu,
    lit_val hu 18 (by decide),val_total]
  constructor
  · refine h.many.trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
    simp [wt,val_count,ht,Bool.toNat]
  apply all_ok hu
  intro i
  rw [Nat.testBit_and,Bool.and_eq_true,bit_join_pos,rC_val ha le_rfl,load_eq X h.loc]
  refine ⟨by omega, imp_ok hu ?_⟩
  intro hi
  rw [bit_le hu,lit_val hu 2 (by decide),rC_val ha le_rfl] at hi
  obtain ⟨g,a,hg⟩ := some_omit h.loc i hi
  rw [Nat.testBit_and,Bool.and_eq_true]
  constructor
  · apply all_ok hu
    intro d
    obtain ⟨k,hk,hp⟩ := use h.loc g a d
    have hki : k ≠ i := by intro he; subst k; simp [hg] at hp
    rw [single,bit_anyF]
    exact ⟨k,by simp [hki,ht,hk]⟩
  apply all_ok hu
  intro k
  apply imp_ok hu
  intro hk
  rw [bit_le hu,lit_val hu 4 (by decide),rC_val ha le_rfl] at hk
  apply all_ok hu
  intro d
  obtain ⟨b,hb,hp,hbk⟩ := use_dense h.loc g a d k hk
  have hbi : b ≠ i := by intro he; subst b; simp [hg] at hp
  rw [single,bit_anyF]
  exact ⟨b,by simp [hbi,hbk,ht,hb]⟩

def dMask (u : ℕ) (A : Table) (d : Fin 6) :=
  dStep u A d &&& (if d.val = 5 then dFilter u A else u)

theorem dMask_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (d : Fin 6)
    (ha : Agree A (textOf X) (d.val+1) j) : (dMask u A d).testBit j = true := by
  rw [dMask,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨dStep_ok h hu d ha,?_⟩
  split
  · next hd => rw [hd] at ha; exact dFilter_ok h hu ha
  · exact hu

end C17_11_4.Fast94

namespace C17_11_4.Fast94
open Ribbon

abbrev Screen := ℕ → Table → ℕ

def Sweep (n m t : ℕ) (A B : Table) (screen : Screen) : Bool :=
  let pre := expand n t A
  let live := ones (32*n) &&& screen (ones (32*n)) pre
  audit m (t+1) live (plan (32*n) live) pre B

theorem sweep_ok {n m t : ℕ} {A B : Table} {screen : Screen}
    (ok : Sweep n m t A B screen = true)
    (valid : ∀ {X : Side}, Candidate X → ∀ {s : Table} {j u : ℕ},
      u.testBit j = true → Agree s (textOf X) (t+1) j → (screen u s).testBit j = true)
    {X : Side} (h : Candidate X) (hc : Contains A n t (textOf X)) :
    Contains B m (t+1) (textOf X) := by
  obtain ⟨j,hj,hc'⟩ := expand_ok hc
  have hj' := (bit_ones _ _).mpr hj
  exact audit_ok (j := j) ok (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨hj',valid h hj' hc'⟩) hc'

def start : Table := fun _ _ => 0
theorem start_ok {X : Side} (_ : Candidate X) : Contains start 1 0 (textOf X) :=
  ⟨0, by decide, fun v hv => by omega⟩

def dScreen (d : Fin 6) : Screen := fun u A => dMask u A d
theorem sweepD {d : Fin 6} {A B : Table} {n m : ℕ}
    (ok : Sweep n m d.val A B (dScreen d) = true)
    {X : Side} (h : Candidate X) (hc : Contains A n d.val (textOf X)) :
    Contains B m (d.val+1) (textOf X) :=
  sweep_ok ok (fun {_} hh {_ _ _} hu => dMask_ok hh hu d) h hc

end C17_11_4.Fast94

namespace C17_11_4.Fast94
open Ribbon

theorem agreeT {X : Side} {A : Table} {t j : ℕ}
    (ha : Agree A (textOf X) t j) (ht : 6 ≤ t) (d : Fin 6) (i : Fin 5) :
    (A d.val i).testBit j = X.T d i :=
  (ha d.val (by omega) i).trans (by rw [text_T])
theorem agreeP {X : Side} {A : Table} {t j : ℕ}
    (ha : Agree A (textOf X) t j) {g a : Fin 3} (vh : pos g a < t) (i : Fin 5) :
    (A (pos g a) i).testBit j = X.P g a i :=
  (ha _ vh i).trans (by rw [text_P])
theorem agreePC {X : Side} {A : Table} {t j : ℕ}
    (ha : Agree A (textOf X) t j) {g a : Fin 3} (vh : pos g a < t) :
    val j (count 5 (A (pos g a))) = wt (X.P g a) := by
  simp [val_count,agreeP ha vh,wt,Bool.toNat]

theorem bval_small (m : Bit5) : bval m ≤ 31 := by
  have hs : bval m ≤ ∑ i : Fin 5, (2^i.val : ℕ) := by
    refine Finset.sum_le_sum ?_
    intro i _
    split <;> simp
  exact hs.trans (by decide +kernel)
theorem wt_le {m n : Bit5} (h : key m ≤ key n) : wt m ≤ wt n := by
  unfold key at h
  have := bval_small n
  omega

def pOrd (u : ℕ) (A : Table) (g a : Fin 3) :=
  let x := keyC (A (pos g a))
  (allF u a.val fun b =>
     le u x (keyC (A (pos g ⟨b.val, by omega⟩)))) &&&
  (allF u g.val fun z =>
     let h : Fin 3 := ⟨z.val,by omega⟩
     imp u
       (allF u a.val fun b =>
         let k : Fin 3 := ⟨b.val,by omega⟩
         except u (join (List.ofFn (fun i => A (pos g k) i ^^^ A (pos h k) i))))
       (le u x (keyC (A (pos h a)))))

theorem pOrd_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (g a : Fin 3)
    (ha : Agree A (textOf X) (pos g a+1) j) : (pOrd u A g a).testBit j = true := by
  rw [pOrd]
  dsimp only
  rw [Nat.testBit_and,Bool.and_eq_true]
  have h0 := keyC_val j _ _ (agreeP ha (Nat.lt_succ_self _))
  constructor
  · apply all_ok hu
    intro b
    let k : Fin 3 := ⟨b.val, by omega⟩
    have hk : k < a := b.isLt
    rw [bit_le hu,h0]
    exact (h.ord.pord g k a hk).trans (keyC_val j _ _
      (agreeP ha (g:=g) (a:=k) (by unfold pos; omega))).ge
  apply all_ok hu
  intro z
  let r : Fin 3 := ⟨z.val,by omega⟩
  have hr : r < g := z.isLt
  apply imp_ok hu
  intro he
  rw [bit_le hu,h0]
  refine le_trans (h.ord.gord r g a hr ?_) (keyC_val j _ _
    (agreeP ha (g:=r) (a:=a) (by unfold pos; omega))).ge
  intro k hk
  have hx := (bit_allF _ _ _ _).mp he |>.2 ⟨k.val,hk⟩
  apply congrArg key
  funext i
  have heq := (bit_except _ _ _).mp hx |>.2
  by_contra hn
  have hf : (A (pos g k) i ^^^ A (pos r k) i).testBit j = true := by
    rw [Nat.testBit_xor,agreeP ha (g:=g) (a:=k) (by unfold pos; omega),
      agreeP ha (g:=r) (a:=k) (by unfold pos; omega)]
    exact (show ∀ x y : Bool, x ≠ y → (y ^^ x) = true by decide) _ _ hn
  exact Bool.false_ne_true (heq.symm.trans (bit_anyF 5 j _ |>.mpr ⟨i,hf⟩))

def compatible (u : ℕ) (A : Table) (g a r b : Fin 3) :=
  allF u 6 (fun d => anyF 5 (fun i =>
    except (A d.val i) (A (pos g a) i ||| A (pos r b) i)))

theorem compatible_ok {X : Side} (h : Local X) {A : Table} {j u t : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) t j)
    {g a r b : Fin 3} (hg : pos g a < t) (hr : pos r b < t) (hne : g ≠ r) :
    (compatible u A g a r b).testBit j = true := by
  apply all_ok hu
  intro d
  obtain ⟨i,hi,hx,hy⟩ := h.cross d g a r b hne
  rw [bit_anyF]
  exact ⟨i,by simp [agreeT ha (by unfold pos at hg; omega),agreeP ha hg,
    agreeP ha hr,hi,hx,hy]⟩

def hasOther (u : ℕ) (A : Table) (g a : Fin 3) (i : Fin 5) :=
  allF u 6 (fun d => anyF 5 (fun k =>
    if k = i then 0 else except (A d.val k) (A (pos g a) k)))

theorem hasOther_ok {X : Side} {A : Table} {j u t : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) t j)
    {g a : Fin 3} (hg : pos g a < t) {i : Fin 5}
    (h : ∀ d, ∃ k, X.T d k = true ∧ X.P g a k = false ∧ k ≠ i) :
    (hasOther u A g a i).testBit j = true := by
  apply all_ok hu
  intro d
  obtain ⟨k,hk,hp,hki⟩ := h d
  rw [bit_anyF]
  exact ⟨k,by simp [hki,agreeT ha (by unfold pos at hg; omega),agreeP ha hg,hk,hp]⟩

def pBasic (u : ℕ) (A : Table) (g a : Fin 3) :=
  le u (count 5 (A (pos g a))) (lit u 3) &&&
  pOrd u A g a &&&
  (allF u 5 fun i => imp u (le u (lit u 4) (rC A i)) (hasOther u A g a i)) &&&
  (allF u 3 fun r => allF u 3 fun b =>
    if pos r b < pos g a ∧ g ≠ r then compatible u A g a r b else u)

theorem pBasic_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (g a : Fin 3)
    (ha : Agree A (textOf X) (pos g a+1) j) : (pBasic u A g a).testBit j = true := by
  have hv := Nat.lt_succ_self (pos g a)
  simp only [pBasic,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨⟨⟨?_,pOrd_ok h hu g a ha⟩,all_ok hu ?_⟩,all_ok hu ?_⟩
  · rw [bit_le hu,agreePC ha hv,lit_val hu 3 (by decide)]
    exact h.loc.bound _ _
  · intro i
    apply imp_ok hu
    intro hi
    rw [bit_le hu,lit_val hu 4 (by decide),rC_val ha (by unfold pos; omega)] at hi
    exact hasOther_ok hu ha hv fun d => use_dense h.loc g a d i hi
  · intro r
    apply all_ok hu
    intro b
    split
    · next hr => exact compatible_ok h.loc hu ha hv (Nat.lt_succ_of_lt hr.1) hr.2
    · exact hu
end C17_11_4.Fast94

namespace C17_11_4.Fast94
open Ribbon

/-- In a row containing an omitted point of group r, every point of any
other group must be paired with each point of D in some other row. -/
def room (u : ℕ) (A : Table) (t : ℕ) (r : Fin 3) (i : Fin 5) :=
  allF u 3 fun g => allF u 3 fun a =>
    if pos g a < t ∧ g ≠ r then hasOther u A g a i else u

theorem room_ok {X : Side} (h : Local X) {A : Table} {j u t : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) t j)
    {r b : Fin 3} {i : Fin 5} (hb : X.P r b i = true) :
    (room u A t r i).testBit j = true := by
  apply all_ok hu
  intro g
  apply all_ok hu
  intro a
  split
  · next hg =>
    apply hasOther_ok hu ha hg.1
    intro d
    obtain ⟨k,hk,hp,hq⟩ := h.cross d g a r b hg.2
    exact ⟨k,hk,hp,by intro e; subst k; simp [hb] at hq⟩
  · exact hu

def partialC (u : ℕ) (A : Table) (t : ℕ) (i : Fin 5) (upper : Bool) :=
  inc u (total 3 fun r => count 3 fun b =>
    if pos r b < t then A (pos r b) i else
    if upper then room u A t r i else 0)

theorem partialC_ok {X : Side} (h : Local X) {A : Table} {j u t : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) t j) (i : Fin 5) :
    val j (partialC u A t i false) ≤ load X i ∧
    load X i ≤ val j (partialC u A t i true) := by
  simp only [partialC,val_inc,val_total,val_count,hu,Bool.toNat_true,load_eq X h]
  rw [add_comm 1]
  constructor
  · apply Nat.add_le_add_right
    refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun b _ => ?_))
    split
    · next hb => exact le_of_eq (congrArg Bool.toNat (agreeP ha hb i))
    · simp
  · apply Nat.add_le_add_right
    refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun b _ => ?_))
    split
    · next hb => exact le_of_eq (congrArg Bool.toNat (agreeP ha hb i).symm)
    · cases hb : X.P r b i
      · simp
      · simp [room_ok h hu ha hb]

def rowLoadTest (u : ℕ) (A : Table) (t : ℕ) :=
  allF u 5 fun i =>
    le u (partialC u A t i false) (rC A i) &&&
    le u (rC A i) (partialC u A t i true)

theorem rowLoadTest_ok {X : Side} (h : Local X) {A : Table} {j u t : ℕ}
    (hu : u.testBit j = true) (ha : Agree A (textOf X) t j) (ht : 6 ≤ t) :
    (rowLoadTest u A t).testBit j = true := by
  apply all_ok hu
  intro i
  rw [Nat.testBit_and,Bool.and_eq_true,bit_le hu,bit_le hu,rC_val ha ht]
  exact partialC_ok h hu ha i

/-- Select a known register whose weight dominates the indicated one.
Registers are inserted one per group, starting with each group's
highest weight. -/
def refPt (g a r b : Fin 3) : Fin 3 × Fin 3 :=
  if pos r b ≤ pos g a then (r,b)
  else if r ≤ g then (r,a)
  else if a = 0 then (g,0)
  else (r,⟨a.val-1,by omega⟩)

theorem refPt_ok {X : Side} (h : Ordered X) (g a r b : Fin 3) :
    let p := refPt g a r b
    pos p.1 p.2 < pos g a + 1 ∧ wt (X.P r b) ≤ wt (X.P p.1 p.2) := by
  dsimp only [refPt]
  split
  · next hv => exact ⟨Nat.lt_succ_of_le hv,le_rfl⟩
  · split
    · next hn hr =>
      have hab : a < b := by unfold pos at hn; omega
      exact ⟨by dsimp [pos]; omega,wt_le (h.pord r a b hab)⟩
    · split
      · next hn hr ha =>
        have hg : g < r := by omega
        have hh := wt_le (h.gord g r 0 hg (fun i hi => by omega))
        refine ⟨by dsimp [pos]; omega, le_trans ?_ hh⟩
        by_cases hb : b = 0
        · simp [hb]
        · exact wt_le (h.pord r 0 b (by omega))
      · next hn hr ha =>
        let k : Fin 3 := ⟨a.val-1,by omega⟩
        have hab : k < b := by
          change a.val-1 < b.val
          unfold pos at hn
          omega
        exact ⟨by dsimp [pos]; omega,wt_le (h.pord r k b hab)⟩

def wtBound (A : Table) (g a r b : Fin 3) :=
  let p := refPt g a r b
  count 5 (A (pos p.1 p.2))

def sumTest (u : ℕ) (A : Table) (g a : Fin 3) :=
  le u (total 6 (fun d => count 5 (A d.val)))
    (plus (lit u 5) (total 3 fun r => total 3 fun b => wtBound A g a r b))

theorem loadSum {X : Side} (h : Local X) :
    (∑ d, wt (X.T d)) = 5 + ∑ r, ∑ b, wt (X.P r b) := by
  have a : (∑ d, wt (X.T d)) = ∑ i, load X i := by
    unfold wt load
    rw [Finset.sum_comm]
    simp [Bool.toNat]
  rw [a]
  simp_rw [load_eq X h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i r => ∑ b, (X.P r b i).toNat)]
  have he : ∀ r, (∑ i, ∑ b, (X.P r b i).toNat) = ∑ b, wt (X.P r b) := by
    intro r
    rw [Finset.sum_comm]
    simp [wt,Bool.toNat]
  simp [he]

theorem sumTest_ok {X : Side} (h : Candidate X) {A : Table} {j u : ℕ}
    (hu : u.testBit j = true) (g a : Fin 3) (ha : Agree A (textOf X) (pos g a+1) j) :
    (sumTest u A g a).testBit j = true := by
  rw [sumTest,bit_le hu,val_total,val_plus,lit_val hu 5 (by decide),val_total]
  have ht : ∀ d : Fin 6, val j (count 5 (A d.val)) = wt (X.T d) := by
    intro d
    simp [val_count,agreeT ha (by unfold pos; omega),wt,Bool.toNat]
  simp_rw [ht,loadSum h.loc,val_total]
  apply Nat.add_le_add_left
  refine Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun b _ => ?_))
  obtain ⟨hp,hw⟩ := refPt_ok h.ord g a r b
  exact hw.trans (agreePC ha hp).ge

def pScreen (g a : Fin 3) : Screen := fun u A =>
  pBasic u A g a &&& rowLoadTest u A (pos g a+1) &&& sumTest u A g a

theorem sweepP {g a : Fin 3} {A B : Table} {n m : ℕ}
    (ok : Sweep n m (pos g a) A B (pScreen g a) = true)
    {X : Side} (h : Candidate X) (hc : Contains A n (pos g a) (textOf X)) :
    Contains B m (pos g a+1) (textOf X) := by
  refine sweep_ok ok ?_ h hc
  intro Z hv s j u hu ha
  rw [pScreen,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨pBasic_ok hv hu g a ha,rowLoadTest_ok hv.loc hu ha (by unfold pos; omega)⟩,
    sumTest_ok hv hu g a ha⟩

end C17_11_4.Fast94

/-!
# Symmetry reduction for the coupled five-row model

Choose the side with at least eighteen incidences on the six distinguished
points. Minimize the vector of their keys lexicographically, then maximize
the nested vector of the other nine keys. A single exchange at the first
violating position gives each of the four ordering rules.
-/
namespace C17_11_4.Fast94

/-- Point permutations act simultaneously on both sides. The same row
permutation is also sufficient on both sides for this normalization. -/
structure Ren where
  row : Equiv.Perm (Fin 5) := Equiv.refl _
  d : Equiv.Perm (Fin 6) := Equiv.refl _
  g : Equiv.Perm (Fin 3) := Equiv.refl _
  a : Fin 3 → Equiv.Perm (Fin 3) := fun _ => Equiv.refl _

def act (r : Ren) (X : Side) : Side where
  T d i := X.T (r.d d) (r.row i)
  P g a i := X.P (r.g g) (r.a g a) (r.row i)

private theorem wtPerm (e : Equiv.Perm (Fin 5)) (m : Bit5) :
    wt (fun i => m (e i)) = wt m :=
  Equiv.sum_comp e (fun i => if m i then 1 else 0 : Fin 5 → ℕ)

private theorem permT (r : Ren) (X : Side) (d : Fin 6) :
    wt ((act r X).T d) = wt (X.T (r.d d)) :=
  wtPerm _ _

private theorem permP (r : Ren) (X : Side) (g a : Fin 3) :
    wt ((act r X).P g a) = wt (X.P (r.g g) (r.a g a)) :=
  wtPerm _ _

private theorem actLocal (r : Ren) {X : Side} (hl : Local X) : Local (act r X) := by
  constructor
  · intro i
    let f : Fin 6 → ℕ := fun d => if X.T d (r.row i) then 1 else 0
    let p : Fin 3 → Fin 3 → ℕ := fun g a => if X.P g a (r.row i) then 1 else 0
    change (∑ d, f (r.d d)) = 1 + ∑ g, ∑ a, p (r.g g) (r.a g a)
    rw [Equiv.sum_comp r.d f]
    calc
      _ = 1 + ∑ g, ∑ a, p g a := hl.loads _
      _ = 1 + ∑ g, ∑ a, p (r.g g) a := by rw [Equiv.sum_comp r.g (fun g => ∑ a, p g a)]
      _ = _ := by
        congr 1
        exact Finset.sum_congr rfl (fun g _ => (Equiv.sum_comp (r.a g) (p (r.g g))).symm)
  · intro g a
    rw [permP]; apply hl.bound
  · intro d g a h b gh
    obtain ⟨i,hi⟩ := hl.cross (r.d d) (r.g g) (r.a g a) (r.g h) (r.a h b)
      (r.g.injective.ne gh)
    obtain ⟨j,rfl⟩ := r.row.surjective i
    exact ⟨j,hi⟩

private theorem nePair (r : Ren) {g a k c : Fin 3} (hne : (g,a) ≠ (k,c)) :
    (r.g g,r.a g a) ≠ (r.g k,r.a k c) := by
  intro he
  obtain ⟨hg,ha⟩ := Prod.mk.inj he
  obtain rfl := r.g.injective hg
  exact hne (Prod.ext rfl ((r.a _).injective ha))

theorem actJoint (r : Ren) {X Y : Side} (hj : Joint X Y) :
    Joint (act r X) (act r Y) := by
  refine ⟨actLocal r hj.left, actLocal r hj.right, ?_, ?_, ?_, ?_⟩
  · intro g a
    rw [permP, permP]
    apply hj.pdeg
  · intro d
    rw [permT, permT]
    apply hj.tdeg
  · intro d e g a h b de gh
    rcases hj.dd (r.d d) (r.d e) (r.g g) (r.a g a) (r.g h) (r.a h b)
      (r.d.injective.ne de) (r.g.injective.ne gh) with ⟨i,hi⟩ | ⟨i,hi⟩
    · obtain ⟨j,rfl⟩ := r.row.surjective i
      exact .inl ⟨j,hi⟩
    · obtain ⟨j,rfl⟩ := r.row.surjective i
      exact .inr ⟨j,hi⟩
  · intro d g a h b k c gh ga hb
    rcases hj.da (r.d d) (r.g g) (r.a g a) (r.g h) (r.a h b) (r.g k) (r.a k c)
      (r.g.injective.ne gh) (nePair r ga) (nePair r hb) with ⟨i,hi⟩ | ⟨i,hi⟩
    · obtain ⟨j,rfl⟩ := r.row.surjective i
      exact .inl ⟨j,hi⟩
    · obtain ⟨j,rfl⟩ := r.row.surjective i
      exact .inr ⟨j,hi⟩

private theorem swapJoint {X Y : Side} (h : Joint X Y) : Joint Y X := by
  refine ⟨h.right, h.left, ?_, ?_, ?_, ?_⟩
  · intro g a
    rw [add_comm]; apply h.pdeg
  · intro d
    rw [add_comm]; apply h.tdeg
  · intro d e g a k b de gk
    exact (h.dd d e g a k b de gk).symm
  · intro d g a f b k c gf ga fb
    exact (h.da d g a f b k c gf ga fb).symm

def Good : Set Side :=
  {X | 18 ≤ ∑ d, wt (X.T d) ∧ ∃ Y : Side, Joint X Y}

private theorem actGood (r : Ren) {X : Side} (h : X ∈ Good) : act r X ∈ Good := by
  obtain ⟨hh,Y,hj⟩ := h
  refine ⟨?_,act r Y,actJoint r hj⟩
  simp only [permT]
  rw [Equiv.sum_comp r.d (fun d => wt (X.T d))]
  exact hh

private theorem nonemptyGood {X Y : Side} (h : Joint X Y) : Good.Nonempty := by
  have hs : (∑ _d : Fin 6, (6 : ℕ)) ≤ ∑ d, (wt (X.T d) + wt (Y.T d)) :=
    Finset.sum_le_sum (fun d _ => h.tdeg d)
  rw [Finset.sum_add_distrib] at hs
  have hc : (∑ _d : Fin 6, (6 : ℕ)) = 36 := by simp
  by_cases hx : 18 ≤ ∑ d, wt (X.T d)
  · exact ⟨X,hx,Y,h⟩
  · exact ⟨Y,by omega,X,swapJoint h⟩

/-- Moving a single 1 from column j to an earlier column i preserves
the weight and decreases the integer value used to break ties. -/
private theorem exchangeLess (m : Bit5) (i j : Fin 5) (ij : i < j)
    (hi : m i = false) (hj : m j = true) :
    key (fun k => m (Equiv.swap i j k)) < key m := by
  have he : j ∈ (Finset.univ : Finset (Fin 5)).erase i :=
    Finset.mem_erase.mpr ⟨ij.ne',Finset.mem_univ _⟩
  let S := ((Finset.univ : Finset (Fin 5)).erase i).erase j
  have decomp (v : Bit5) :
      bval v = (if v i then 2 ^ i.val else 0) +
        ((if v j then 2 ^ j.val else 0) + ∑ k ∈ S, if v k then 2 ^ k.val else 0) := by
    dsimp [bval,S]
    rw [Finset.add_sum_erase _ (fun k : Fin 5 => if v k then 2 ^ k.val else 0 : Fin 5 → ℕ) he,
      Finset.add_sum_erase _ (fun k : Fin 5 => if v k then 2 ^ k.val else 0 : Fin 5 → ℕ) (Finset.mem_univ i)]
  have rest : (∑ k ∈ S, if m (Equiv.swap i j k) then 2 ^ k.val else 0 : ℕ) =
      ∑ k ∈ S, if m k then 2 ^ k.val else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨kj,hk'⟩ := Finset.mem_erase.mp hk
    have ki := (Finset.mem_erase.mp hk').1
    rw [Equiv.swap_apply_of_ne_of_ne ki kj]
  have hp : 2 ^ i.val < 2 ^ j.val := Nat.pow_lt_pow_right (by decide) ij
  rw [key, key, wtPerm (Equiv.swap i j) m, decomp, decomp m]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, hi, hj, Bool.false_eq_true,
    ↓reduceIte, rest]
  omega

def tKey (X : Side) : Lex (Fin 6 → ℕ) := toLex (fun d => key (X.T d))
def pKey (X : Side) : Lex (Fin 3 → Lex (Fin 3 → ℕ)) :=
  toLex (fun g => toLex (fun a => key (X.P g a)))

private theorem optimum (hn : Good.Nonempty) :
    ∃ X ∈ Good,
      (∀ r : Ren, tKey X ≤ tKey (act r X)) ∧
      (∀ r : Ren, (act r X).T = X.T → pKey (act r X) ≤ pKey X) := by
  let _ : Finite Side := Finite.of_injective (fun X : Side => (X.T, X.P)) (by
    intro X Y he
    cases X; cases Y
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rfl)
  obtain ⟨Y, hY, hmin⟩ := Set.exists_min_image Good tKey Good.toFinite hn
  let tied := {Z : Side | Z ∈ Good ∧ tKey Z = tKey Y}
  obtain ⟨X, ⟨hX,eq⟩, hmax⟩ := Set.exists_max_image tied pKey tied.toFinite ⟨Y,hY,rfl⟩
  refine ⟨X,hX,fun r => eq.symm ▸ hmin _ (actGood r hX),?_⟩
  intro r hT
  apply hmax
  exact ⟨actGood r hX, by simp only [tKey, hT]; exact eq⟩

private theorem sortedT {X : Side} (hm : ∀ r : Ren, tKey X ≤ tKey (act r X))
    (d e : Fin 6) (de : d < e) : key (X.T d) ≤ key (X.T e) := by
  by_contra! hh
  let r : Ren := {d := Equiv.swap d e}
  apply not_lt_of_ge (hm r)
  refine ⟨d,?_,?_⟩
  · intro b bd
    change key (X.T (Equiv.swap d e b)) = key (X.T b)
    rw [Equiv.swap_apply_of_ne_of_ne bd.ne (bd.trans de).ne]
  · change key (X.T (Equiv.swap d e d)) < key (X.T d)
    rw [Equiv.swap_apply_left]; exact hh

private theorem sortedRows {X : Side} (hm : ∀ r : Ren, tKey X ≤ tKey (act r X))
    (d : Fin 6) (i j : Fin 5) (ij : i < j)
    (prev : ∀ e, e < d → X.T e i = X.T e j)
    (hi : X.T d i = false) : X.T d j = false := by
  by_contra hh
  have hj : X.T d j = true := by simpa using hh
  let r : Ren := {row := Equiv.swap i j}
  apply not_lt_of_ge (hm r)
  refine ⟨d,?_,exchangeLess (X.T d) i j ij hi hj⟩
  intro e ed
  exact congrArg key (funext (Equiv.apply_swap_eq_self (prev e ed)))

private theorem sortedP {X : Side}
    (hm : ∀ r : Ren, (act r X).T = X.T → pKey (act r X) ≤ pKey X)
    (g a b : Fin 3) (ab : a < b) : key (X.P g b) ≤ key (X.P g a) := by
  by_contra! hh
  let r : Ren := {a := fun k => if k = g then Equiv.swap a b else Equiv.refl _}
  apply not_lt_of_ge (hm r rfl)
  refine ⟨g,?_,a,?_,?_⟩
  · intro k kg
    change toLex (fun c => key (X.P k c)) =
      toLex (fun c => key (X.P k (r.a k c)))
    simp only [r, ite_eq_right kg.ne, Equiv.refl_apply]
  · intro c ca
    change key (X.P g c) = key (X.P g (r.a g c))
    simp only [r, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne ca.ne (ca.trans ab).ne]
  · change key (X.P g a) < key (X.P g (r.a g a))
    simpa only [r, ↓reduceIte, Equiv.swap_apply_left] using hh

private theorem sortedGroups {X : Side}
    (hm : ∀ r : Ren, (act r X).T = X.T → pKey (act r X) ≤ pKey X)
    (g h a : Fin 3) (gh : g < h)
    (prev : ∀ b, b < a → key (X.P g b) = key (X.P h b)) :
    key (X.P h a) ≤ key (X.P g a) := by
  by_contra! hh
  let r : Ren := {g := Equiv.swap g h}
  apply not_lt_of_ge (hm r rfl)
  refine ⟨g,?_,a,?_,?_⟩
  · intro k kg
    change toLex (fun c => key (X.P k c)) =
      toLex (fun c => key (X.P (Equiv.swap g h k) c))
    rw [Equiv.swap_apply_of_ne_of_ne kg.ne (kg.trans gh).ne]
  · intro b ba
    change key (X.P g b) = key (X.P (Equiv.swap g h g) b)
    rw [Equiv.swap_apply_left]; exact prev b ba
  · change key (X.P g a) < key (X.P (Equiv.swap g h g) a)
    rw [Equiv.swap_apply_left]; exact hh

/-- Orient the sides, then normalize the first side using simultaneous
permutations that preserve all joint incidences. -/
theorem normalize (X Y : Side) (h : Joint X Y) :
    ∃ L R : Side, Joint L R ∧ Ordered L ∧ 18 ≤ ∑ d, wt (L.T d) := by
  obtain ⟨L,⟨hh,R,hj⟩,ht,hp⟩ := optimum (nonemptyGood h)
  exact ⟨L,R,hj,⟨sortedT ht, sortedRows ht, sortedP hp, sortedGroups hp⟩,hh⟩

end C17_11_4.Fast94

/-!
# Exact integer obstruction for a fixed first side

A second side supplies five rows of size ten. A point demand counts the
number of required occurrences, and an uncovered four-set demands at least
one row. Every nonnegative integer weighting therefore bounds the total
demand by the sum of the scores of the five rows.
-/
namespace C17_11_4.Fast94

/-- A free row. Both arrays have positive polarity (true means present). -/
structure Row where
  T : Fin 6 → Bool
  A : Fin 3 → Fin 3 → Bool

def Row.size (y : Row) : ℕ :=
  (∑ d, if y.T d then 1 else 0) + (∑ g, ∑ a, if y.A g a then 1 else 0)

/-- Convert the omission bits of the nine points to inclusion bits. -/
def Side.row (X : Side) (i : Fin 5) : Row where
  T d := X.T d i
  A g a := !(X.P g a i)

inductive Atom where
  | dd (d e : Fin 6) (g a h b : Fin 3)
  | da (d : Fin 6) (g a h b k c : Fin 3)
  | pt (g a : Fin 3)

def Atom.inside (q : Atom) (y : Row) : Bool :=
  match q with
  | .dd d e g a h b => y.T d && y.T e && y.A g a && y.A h b
  | .da d g a h b k c => y.T d && y.A g a && y.A h b && y.A k c
  | .pt g a => y.A g a

def Atom.covered (q : Atom) (X : Side) : Bool :=
  q.inside (X.row 0) || q.inside (X.row 1) || q.inside (X.row 2) ||
  q.inside (X.row 3) || q.inside (X.row 4)

def Atom.need (q : Atom) (X : Side) : ℕ :=
  match q with
  | .dd d e g _ h _ => if d != e && g != h && !q.covered X then 1 else 0
  | .da _ g a h b k c =>
    if g != h && (g,a) != (k,c) && (h,b) != (k,c) && !q.covered X then 1 else 0
  | .pt g a => 2 + wt (X.P g a)

private theorem complementCount {n : ℕ} (f : Fin n → Bool) :
    (∑ i, if f i then 1 else 0 : ℕ) + (∑ i, if !(f i) then 1 else 0) = n := by
  rw [← Finset.sum_add_distrib]
  have ones (i : Fin n) : (if f i then 1 else 0 : ℕ) + (if !(f i) then 1 else 0) = 1 := by
    cases f i <;> decide
  simp_rw [ones]
  simp

theorem Local.row_size {X : Side} (h : Local X) (i : Fin 5) : (X.row i).size = 10 := by
  have eq := h.loads i
  have hc : (∑ g, ∑ a, if X.P g a i then 1 else 0 : ℕ) +
      (∑ g, ∑ a, if !(X.P g a i) then 1 else 0) = 9 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _g : Fin 3, (3 : ℕ) :=
        Finset.sum_congr rfl (fun g _ => complementCount (fun a => X.P g a i))
      _ = 9 := by simp
  dsimp only [Row.size, Side.row]
  omega

private theorem covered_of_inside {q : Atom} {X : Side} (i : Fin 5)
    (hi : q.inside (X.row i) = true) : q.covered X = true := by
  have fi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases fi with rfl | rfl | rfl | rfl | rfl <;> simp [Atom.covered, hi]

private theorem one_supply {q : Atom} {X : Side} (i : Fin 5)
    (hi : q.inside (X.row i) = true) :
    1 ≤ ∑ j, if q.inside (X.row j) then 1 else 0 := by
  calc
    1 = (if q.inside (X.row i) then 1 else 0 : ℕ) := by simp [hi]
    _ ≤ _ := Finset.single_le_sum (f := fun j => if q.inside (X.row j) then 1 else (0 : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

private theorem rowDD {X : Side} {i : Fin 5} {d e : Fin 6} {g a h b : Fin 3}
    (hh : hits X d g a h b i) (he : X.T e i = true) :
    (Atom.dd d e g a h b).inside (X.row i) = true := by
  obtain ⟨hd,hg,hb⟩ := hh
  simp [Atom.inside, Side.row, hd, he, hg, hb]

private theorem rowDA {X : Side} {i : Fin 5} {d : Fin 6} {g a h b k c : Fin 3}
    (hh : hits X d g a h b i) (hk : X.P k c i = false) :
    (Atom.da d g a h b k c).inside (X.row i) = true := by
  obtain ⟨hd,hg,hb⟩ := hh
  simp [Atom.inside, Side.row, hd, hg, hb, hk]

/-- Every atom is supplied with at least its required multiplicity.
Point demands use the degree lower bound, not a coverage-only relaxation. -/
theorem Atom.supplied (q : Atom) {X Y : Side} (h : Joint X Y) :
    q.need X ≤ ∑ i, if q.inside (Y.row i) then 1 else 0 := by
  cases q with
  | dd d e g a k b =>
    rw [Atom.need]
    split
    · rename_i test
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at test
      obtain ⟨⟨de,gk⟩,miss⟩ := test
      rcases h.dd d e g a k b de gk with ⟨i,hit,he⟩ | ⟨i,hit,he⟩
      · have hcov := covered_of_inside i (rowDD hit he)
        rw [miss] at hcov
        contradiction
      · exact one_supply i (rowDD hit he)
    · exact Nat.zero_le _
  | da d g a f b k c =>
    rw [Atom.need]
    split
    · rename_i test
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at test
      obtain ⟨⟨⟨gf,ga⟩,fb⟩,miss⟩ := test
      rcases h.da d g a f b k c gf ga fb with ⟨i,hit,hk⟩ | ⟨i,hit,hk⟩
      · have hcov := covered_of_inside i (rowDA hit hk)
        rw [miss] at hcov
        contradiction
      · exact one_supply i (rowDA hit hk)
    · exact Nat.zero_le _
  | pt g a =>
    have hd := h.pdeg g a
    have hc := complementCount (Y.P g a)
    change 2 + wt (X.P g a) ≤ ∑ i, if !(Y.P g a i) then 1 else 0
    apply Nat.le_of_add_le_add_left (a := wt (Y.P g a))
    rw [show wt (Y.P g a) + (∑ i, if !(Y.P g a i) then 1 else 0) = 5 from hc]
    omega

private theorem weighted_supply (weights : List (Atom × ℕ)) {X Y : Side} (h : Joint X Y) :
    (weights.map (fun w => w.1.need X * w.2)).sum ≤
      ∑ i, (weights.map (fun w => if w.1.inside (Y.row i) then w.2 else 0)).sum := by
  induction weights with
  | nil => simp
  | cons w tail ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    apply Nat.add_le_add _ ih
    apply (Nat.mul_le_mul_right w.2 (w.1.supplied h)).trans
    rw [Finset.sum_mul]
    exact le_of_eq (Finset.sum_congr rfl (fun i _ => by split <;> simp))

/-- Nonnegative integer weak duality for the five unchosen rows.
The input list need not be sorted or duplicate-free. -/
theorem dual (X : Side) (weights : List (Atom × ℕ)) (M : ℕ)
    (gap : 5 * M < (weights.map (fun w => w.1.need X * w.2)).sum)
    (cap : ∀ y : Row, y.size = 10 →
      (weights.map (fun w => if w.1.inside y then w.2 else 0)).sum ≤ M)
    (Y : Side) (h : Joint X Y) : False := by
  apply (not_lt_of_ge _ gap)
  calc
    _ ≤ _ := weighted_supply weights h
    _ ≤ ∑ _i : Fin 5, M := Finset.sum_le_sum (fun i _ => cap (Y.row i) (h.right.row_size i))
    _ = 5 * M := by simp

end C17_11_4.Fast94

/-!
# Simultaneous verification of all ten-point row scores

The j-th base-4096 digit stores one integer for one of the 32768 free
subsets. Every addition and scalar multiplication below is proved to stay
within its own digits. The digit with index j is selected by recursive
duplication of the column table, so no externally supplied bit table is
trusted.
-/
namespace C17_11_4.Fast94
namespace Cap

def lane (x j : ℕ) : ℕ := (x >>> (12*j)) % 4096

/-- Concatenate two tables with k digits in the first table. -/
def stack (k x y : ℕ) := x ||| (y <<< (12*k))

def ones : ℕ → ℕ
  | 0 => 1
  | n+1 => stack (2^n) (ones n) (ones n)

/-- Variable i on the table of all assignments to n variables. -/
def column (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if i = n then stack (2^n) 0 (ones n)
    else stack (2^n) (column i n) (column i n)

def dc (d : Fin 6) : ℕ := column (9+d.val) 15
def ac (g a : Fin 3) : ℕ := column (3*g.val+a.val) 15

def cols : Atom → ℕ
  | .dd d e g a h b => dc d &&& dc e &&& ac g a &&& ac h b
  | .da d g a h b k c => dc d &&& ac g a &&& ac h b &&& ac k c
  | .pt g a => ac g a

def sizes : ℕ := (∑ d, dc d) + (∑ g, ∑ a, ac g a)

/-- Keep the low bit of the digits whose four size bits read 1010. -/
def maskTen : ℕ :=
  let yes := ones 15 &&& (sizes >>> 1) &&& (sizes >>> 3)
  let no := sizes ||| (sizes >>> 2)
  yes ^^^ (yes &&& no)

def mass (ws : List (Atom × ℕ)) : ℕ := (ws.map Prod.snd).sum

def scores (ws : List (Atom × ℕ)) : ℕ :=
  (ws.map (fun w => cols w.1 * w.2)).sum

def overflow (ws : List (Atom × ℕ)) (M : ℕ) : ℕ :=
  ((scores ws + ones 15 * (2047 - M)) >>> 11) &&& maskTen

end Cap
open Cap

def capCheck (ws : List (Atom × ℕ)) (M : ℕ) : Bool :=
  decide (mass ws ≤ 2047) && decide (M ≤ 2047) && overflow ws M == 0

namespace Cap

private theorem low (x : ℕ) : lane x 0 = x % 4096 := by simp [lane]

private theorem next (x j : ℕ) : lane x (j+1) = lane (x / 4096) j := by
  simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_succ, pow_add]
  rw [Nat.mul_comm (2 ^ (12*j))]
  rfl

private theorem lane_bit (x j i : ℕ) :
    (lane x j).testBit i = (decide (i < 12) && x.testBit (12*j+i)) := by
  change ((x >>> (12*j)) % 2 ^ 12).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem lane_and (x y j : ℕ) :
    lane (x &&& y) j = lane x j &&& lane y j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, Nat.testBit_and, Nat.testBit_and, lane_bit, lane_bit]
  cases decide (i < 12) <;> simp

/-- An explicit carry condition suffices for all digits, by induction
from the least significant digit. -/
private theorem lane_add {x y : ℕ} (safe : ∀ j, lane x j + lane y j < 4096) (j : ℕ) :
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
    have hdiv : (x+y) / 4096 = x / 4096 + y / 4096 := by omega
    rw [next, next, next, hdiv]
    apply ih
    intro k
    rw [← next, ← next]
    exact safe (k+1)

private theorem lane_mul {x n : ℕ} (hx : ∀ j, lane x j ≤ 1) (hn : n < 4096) (j : ℕ) :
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

private theorem stackLow (x y : ℕ) {j k : ℕ} (hj : j < k) :
    lane (stack k x y) j = lane x j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, lane_bit, stack, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 12
  · simp [show ¬(12*j+i ≥ 12*k) by omega]
  · simp [hi]

private theorem stackHigh {x : ℕ} (y j k : ℕ) (hx : lane x (k+j) = 0) :
    lane (stack k x y) (k+j) = lane y j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lane_bit, lane_bit, stack, Nat.testBit_or, Nat.testBit_shiftLeft]
  have h0 := lane_bit x (k+j) i
  rw [hx] at h0
  by_cases hi : i < 12
  · simp only [hi, decide_true, Bool.true_and, Nat.zero_testBit] at h0
    simp [h0.symm, show 12*(k+j)+i ≥ 12*k by omega, show 12*(k+j)+i-12*k = 12*j+i by omega]
  · simp [hi]

private theorem lane_ones (n j : ℕ) : lane (ones n) j = if j < 2^n then 1 else 0 := by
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

private theorem colBound (i n j : ℕ) : lane (column i n) j ≤ lane (ones n) j := by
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

private theorem colUnit (i n j : ℕ) : lane (column i n) j ≤ 1 := by
  refine (colBound i n j).trans ?_
  rw [lane_ones]; split <;> decide

/-- Each extension of an assignment survives in one of the two halves
of the next table. The witness is not used during kernel evaluation. -/
private theorem assignments (f : ℕ → Bool) (n : ℕ) :
    ∃ j < 2^n, ∀ i < n, lane (column i n) j = (f i).toNat := by
  induction n with
  | zero => exact ⟨0,by decide,fun i h => by omega⟩
  | succ n ih =>
    obtain ⟨j, hj, he⟩ := ih
    rw [pow_succ]
    cases h : f n with
    | false =>
      refine ⟨j, by omega, ?_⟩
      intro i hi
      rw [column]
      split
      · next hini => subst i; rw [stackLow _ _ hj]; simp [h,lane]
      · next hini => rw [stackLow _ _ hj]; exact he i (by omega)
    | true =>
      refine ⟨2^n+j, by omega, ?_⟩
      intro i hi
      rw [column]
      split
      · next hini =>
        subst i
        rw [stackHigh _ _ _ (by simp [lane]),lane_ones]; simp [h,hj]
      · next hini =>
        have h0 := colBound i n (2^n+j)
        rw [lane_ones] at h0
        simp at h0
        rw [stackHigh _ _ _ h0]; exact he i (by omega)

structure Encodes (j : ℕ) (y : Row) : Prop where
  lt : j < 2^15
  t : ∀ d, lane (dc d) j = (y.T d).toNat
  a : ∀ g a, lane (ac g a) j = (y.A g a).toNat

private theorem encodeRow (y : Row) : ∃ j, Encodes j y := by
  let f (i : ℕ) : Bool :=
    if h : i < 9 then y.A ⟨i/3, by omega⟩ ⟨i%3, by omega⟩
    else if h' : i < 15 then y.T ⟨i-9,by omega⟩ else false
  obtain ⟨j,hj,he⟩ := assignments f 15
  refine ⟨j,hj,?_,?_⟩
  · intro d
    rw [dc, he _ (by omega)]
    simp [f,show 9 + d.val < 15 by omega]
  · intro g a
    rw [ac, he _ (by omega)]
    simp only [f, dite_eq_left (show 3 * g.val + a.val < 9 by omega)]
    congr 2 <;> apply Fin.ext <;> simp only <;> omega

private theorem bitAnd (a b : Bool) : a.toNat &&& b.toNat = (a && b).toNat := by
  cases a <;> cases b <;> decide

private theorem inside {j : ℕ} {y : Row} (e : Encodes j y) (q : Atom) :
    lane (cols q) j = (q.inside y).toNat := by
  cases q <;> simp only [cols,Atom.inside,lane_and,e.t,e.a,bitAnd]

private theorem colAtom (q : Atom) (j : ℕ) : lane (cols q) j ≤ 1 := by
  cases q <;> simp only [cols,lane_and]
  · exact Nat.and_le_right.trans (colUnit _ _ _)
  · exact Nat.and_le_right.trans (colUnit _ _ _)
  · exact colUnit _ _ _

/-- A uniform bound on single summands and a cardinality bound
certify that addition of a whole family is carry-free. -/
private theorem sumLanes {α : Type} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x j, lane (f x) j ≤ B) (hs : s.card*B < 4096) (j : ℕ) :
    lane (∑ x ∈ s, f x) j = (∑ x ∈ s, lane (f x) j) ∧
      lane (∑ x ∈ s, f x) j ≤ s.card*B := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [lane]
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.succ_mul] at hs ⊢
    have hc (k : ℕ) := ih (by omega) k
    have safe (k : ℕ) : lane (f x) k + lane (∑ z ∈ s, f z) k < 4096 := by
      have := (hc k).2
      have := hf x k
      omega
    rw [Finset.sum_insert hx, Finset.sum_insert hx, lane_add safe]
    constructor
    · rw [(hc j).1]
    · have := (hc j).2
      have := hf x j
      omega

private theorem lane_size {j : ℕ} {y : Row} (e : Encodes j y) : lane sizes j = y.size := by
  have hD (k : ℕ) := sumLanes Finset.univ dc 1
    (fun _ _ => colUnit _ _ _) (by simp) k
  have hA (g : Fin 3) (k : ℕ) := sumLanes Finset.univ (ac g) 1
    (fun _ _ => colUnit _ _ _) (by simp) k
  have hG (k : ℕ) := sumLanes Finset.univ (fun g => ∑ a, ac g a) 3
    (fun g b => by simpa using (hA g b).2) (by simp) k
  have safe (k : ℕ) : lane (∑ d, dc d) k + lane (∑ g, ∑ a, ac g a) k < 4096 := by
    have h1 : lane (∑ d,dc d) k ≤ 6 := by simpa using (hD k).2
    have h2 : lane (∑ g, ∑ a, ac g a) k ≤ 9 := by simpa using (hG k).2
    omega
  rw [sizes,lane_add safe, (hD j).1, (hG j).1]
  have aux (g : Fin 3) := (hA g j).1
  have eq (v : Bool) : v.toNat = if v then 1 else 0 := by cases v <;> rfl
  simp only [Row.size,aux,e.a,e.t,eq]

private theorem selects_ten {j : ℕ} {y : Row} (e : Encodes j y) (hy : y.size = 10) :
    maskTen.testBit (12*j) = true := by
  have hb (i : ℕ) (hi : i < 12) : sizes.testBit (i+12*j) = (10 : ℕ).testBit i := by
    have h := lane_bit sizes j i
    rw [lane_size e,hy] at h
    simpa [hi, Nat.add_comm i (12*j)] using h.symm
  have ho := lane_bit (ones 15) j 0
  rw [lane_ones, ite_eq_left e.lt] at ho
  have hun : (ones 15).testBit (12*j) = true := by simpa using ho.symm
  have h0 : sizes.testBit (12*j) = false := by
    simpa using (hb 0 (by decide)).trans (by decide : (10 : ℕ).testBit 0 = false)
  have h1 : sizes.testBit (1+12*j) = true :=
    (hb 1 (by decide)).trans (by decide)
  have h2 : sizes.testBit (2+12*j) = false :=
    (hb 2 (by decide)).trans (by decide)
  have h3 : sizes.testBit (3+12*j) = true :=
    (hb 3 (by decide)).trans (by decide)
  simp only [maskTen, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
    hun,h0,h1,h2,h3]
  rfl

private theorem scoreLane (ws : List (Atom × ℕ)) (hm : mass ws ≤ 2047) :
    (∀ j, lane (scores ws) j ≤ mass ws) ∧
    (∀ j y, Encodes j y →
      lane (scores ws) j = (ws.map (fun w => if w.1.inside y then w.2 else 0)).sum) := by
  induction ws with
  | nil => simp [mass,scores,lane]
  | cons w ws ih =>
    change w.2 + mass ws ≤ 2047 at hm
    obtain ⟨hbound,he⟩ := ih (by omega)
    have hw (j : ℕ) := lane_mul (colAtom w.1) (show w.2 < 4096 by omega) j
    have hb (j : ℕ) : lane (cols w.1 * w.2) j ≤ w.2 := by
      rw [hw]
      simpa using Nat.mul_le_mul_right w.2 (colAtom w.1 j)
    have safe (j : ℕ) : lane (cols w.1 * w.2) j + lane (scores ws) j < 4096 := by
      have := hbound j
      have := hb j
      omega
    constructor
    · intro j
      change lane (cols w.1*w.2 + scores ws) j ≤ w.2 + mass ws
      rw [lane_add safe]
      exact Nat.add_le_add (hb j) (hbound j)
    · intro j y e
      change lane (cols w.1*w.2 + scores ws) j = _
      rw [lane_add safe,hw,inside e,he j y e,List.map_cons,List.sum_cons]
      cases w.1.inside y <;> simp

private theorem fits (ws : List (Atom × ℕ)) (M : ℕ) (hm : mass ws ≤ 2047)
    (hM : M ≤ 2047) (ho : overflow ws M = 0) (y : Row) (hy : y.size = 10) :
    (ws.map (fun w => if w.1.inside y then w.2 else 0)).sum ≤ M := by
  obtain ⟨j,e⟩ := encodeRow y
  let z := scores ws + ones 15 * (2047-M)
  have hzero : (lane z j).testBit 11 = false := by
    have h := congrArg (fun x : ℕ => x.testBit (12*j)) ho
    change (((z >>> 11) &&& maskTen).testBit (12*j)) = Nat.testBit 0 (12*j) at h
    rw [Nat.testBit_and, selects_ten e hy, Bool.and_true, Nat.testBit_shiftRight,
      Nat.zero_testBit] at h
    rw [lane_bit, Nat.add_comm (12*j) 11, h, Bool.and_false]
  obtain ⟨bound,exactScore⟩ := scoreLane ws hm
  have one (k : ℕ) : lane (ones 15) k ≤ 1 := by rw [lane_ones]; split <;> decide
  have scale (k : ℕ) := lane_mul one (show 2047-M < 4096 by omega) k
  have safe (k : ℕ) : lane (scores ws) k + lane (ones 15 * (2047-M)) k < 4096 := by
    rw [scale]
    have hsc := Nat.mul_le_mul_right (2047-M) (one k)
    have := bound k
    omega
  have lt : lane z j < 2048 := by
    by_contra! tooBig
    have hhi : lane z j < 4096 := by unfold lane; omega
    have bit : (lane z j).testBit 11 = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt tooBig hhi
    rw [hzero] at bit
    contradiction
  unfold z at lt
  rw [lane_add safe,scale,lane_ones,ite_eq_left e.lt,one_mul,exactScore j y e] at lt
  omega

end Cap

/-- A successful parallel check bounds the score of every actual ten-point row. -/
theorem capCheck_ok (ws : List (Atom × ℕ)) (M : ℕ)
    (ok : capCheck ws M = true) (y : Row) (hy : y.size = 10) :
    (ws.map (fun w => if w.1.inside y then w.2 else 0)).sum ≤ M := by
  simp only [capCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  exact Cap.fits ws M ok.1.1 ok.1.2 ok.2 y hy

end C17_11_4.Fast94

/-!
# Checked transport between two local representatives

Map directions are from the target coordinates to the source coordinates.
All columns of both incidence families are checked, including their polarity.
-/

namespace C17_11_4.Fast94

structure MapData where
  row : Fin 5 → Fin 5
  d : Fin 6 → Fin 6
  g : Fin 3 → Fin 3
  a : Fin 3 → Fin 3 → Fin 3

/-- Endomorphisms of a finite type are bijective exactly when onto. -/
def onto {n : ℕ} (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun y => (List.finRange n).any fun x => f x == y

def transportCheck (r : MapData) (X Z : Side) : Bool :=
  onto r.row && onto r.d && onto r.g &&
  ((List.finRange 3).all fun g => onto (r.a g)) &&
  ((List.finRange 6).all fun d =>
    (List.finRange 5).all fun i => Z.T d i == X.T (r.d d) (r.row i)) &&
  ((List.finRange 3).all fun g => (List.finRange 3).all fun a =>
    (List.finRange 5).all fun i => Z.P g a i == X.P (r.g g) (r.a g a) (r.row i))

private theorem ontoBijective {n : ℕ} (f : Fin n → Fin n) (h : onto f = true) :
    Function.Bijective f := by
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,_,hx⟩ := List.any_eq_true.mp (List.all_eq_true.mp h y (List.mem_finRange y))
    exact ⟨x,eq_of_beq hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr sur,sur⟩

private theorem sameSide {X Z : Side} (t : X.T = Z.T) (p : X.P = Z.P) : X = Z := by
  cases X; cases Z
  dsimp only at t p
  rw [t,p]

/-- A transport certificate supplies an actual change of coordinates. -/
theorem transportWitness (r : MapData) (X Z : Side) (ok : transportCheck r X Z = true) :
    ∃ s : Ren, Z = act s X := by
  simp only [transportCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨hr,hd⟩,hg⟩,ha⟩,ht⟩,hp⟩ := ok
  let s : Ren :=
    {row := Equiv.ofBijective _ (ontoBijective _ hr)
     d := Equiv.ofBijective _ (ontoBijective _ hd)
     g := Equiv.ofBijective _ (ontoBijective _ hg)
     a := fun g => Equiv.ofBijective _ (ontoBijective _ (ha g))}
  exact ⟨s, sameSide (funext fun d => funext (ht d))
    (funext fun g => funext fun a => funext (hp g a))⟩

/-- Transport an exclusion by applying the checked point permutations
to both sides at once. The unchosen side remains unrestricted. -/
theorem transport (r : MapData) (X Z : Side) (ok : transportCheck r X Z = true)
    (hz : ∀ W, Joint Z W → False) : ∀ Y, Joint X Y → False := by
  obtain ⟨s,rfl⟩ := transportWitness r X Z ok
  intro Y h
  exact hz (act s Y) (actJoint s h)

end C17_11_4.Fast94

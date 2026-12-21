module

public import Covering17.Use8
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Link8
open Lane
open Finset

/-- Each atom is either an uncovered quadruple or one point whose
    exterior degree is at least four. -/
inductive Atom where
  | q (a b c d : Col)
  | p (i : Col)
abbrev Weights := List (Atom × Nat)

def Atom.need (k : Fin 3) : Atom → Nat
  | .p _ => 4
  | .q a b c d => if (code k a ||| code k b ||| code k c ||| code k d) == 255 then 1 else 0

def Atom.hit (b : B) (r : Fin 6) : Atom → Bool
  | .p i => decide (r ∉ b i)
  | .q i j f g => decide (r ∉ b i) && decide (r ∉ b j) &&
      decide (r ∉ b f) && decide (r ∉ b g)

def Atom.vec : Atom → Nat
  | .p i => var8 i
  | .q i j f g => var8 i &&& var8 j &&& var8 f &&& var8 g

def req (k : Fin 3) (ws : Weights) : Nat :=
  (ws.map fun w => w.1.need k * w.2).sum
def val (b : B) (r : Fin 6) (ws : Weights) : Nat :=
  (ws.map fun w => if w.1.hit b r then w.2 else 0).sum

theorem hitBound {k : Fin 3} {b : B} (he : Extension (model k) b)
    (hc : ∀ i, (b i).card ≤ 2) (t : Atom) :
    t.need k ≤ ∑ r, ((t.hit b r).toNat) := by
  cases t with
  | p i =>
    have e : ∑ r : Fin 6, (if r ∈ b i then 1 else 0 : Nat) = (b i).card := by simp
    have h : (∑ r : Fin 6, (if r ∈ b i then 1 else 0 : Nat)) +
        (∑ r, ((Atom.p i).hit b r).toNat) = 6 := by
      rw [←sum_add_distrib]
      have aux (r : Fin 6) : (if r ∈ b i then 1 else 0 : Nat) +
          ((Atom.p i).hit b r).toNat = 1 := by by_cases h : r ∈ b i <;> simp [Atom.hit,h]
      simp [aux]
    rw [Atom.need];have := hc i;omega
  | q i j f g =>
    rw [Atom.need]
    split
    next eq =>
      have all : model k i ∪ model k j ∪ model k f ∪ model k g = univ := by
        ext r
        have t := congrArg (fun y : Nat => y.testBit r.val) (beq_iff_eq.mp eq)
        have m : (255 : Nat).testBit r.val = true := by
          change (2^8-1 : Nat).testBit r.val = true
          rw [Nat.testBit_two_pow_sub_one,decide_eq_true r.isLt]
        simp only [m,Nat.testBit_or,Bool.or_eq_true] at t
        simpa [model,or_assoc] using t
      have hex : ∃ r, r ∉ b i ∪ b j ∪ b f ∪ b g := by
        by_contra contra
        apply he.four i j f g all
        exact eq_univ_iff_forall.mpr fun r => Classical.byContradiction fun h => contra ⟨r,h⟩
      obtain ⟨r,hr⟩ := hex
      have ha : ((Atom.q i j f g).hit b r).toNat = 1 := by
        simp at hr
        simp [Atom.hit,hr]
      exact ha.ge.trans (single_le_sum (f := fun x => ((Atom.q i j f g).hit b x).toNat)
        (fun _ _ => Nat.zero_le _) (mem_univ _))
    next => exact Nat.zero_le _

theorem totalBound {k : Fin 3} {b : B} (he : Extension (model k) b)
    (hc : ∀ i, (b i).card ≤ 2) (ws : Weights) : req k ws ≤ ∑ r, val b r ws := by
  induction ws with
  | nil => simp [val,req]
  | cons t xs ih =>
    have ht := Nat.mul_le_mul_right t.2 (hitBound he hc t.1)
    rw [sum_mul] at ht
    have aux (r : Fin 6) : val b r (t::xs) = (t.1.hit b r).toNat * t.2 + val b r xs := by
      cases e : t.1.hit b r <;> simp [val,e]
    simp only [aux,sum_add_distrib]
    exact Nat.add_le_add ht ih

def Enc (j : Nat) (b : B) (r : Fin 6) : Prop :=
  j < 65536 ∧ ∀ i : Col, j.testBit i.val = true ↔ r ∉ b i

theorem enc_exists (b : B) (r : Fin 6) : ∃ j, Enc j b r := by
  have aux (n : Nat) (hn : n ≤ 16) : ∃ j < 2^n, ∀ i : Col, i.val < n →
      (j.testBit i.val = true ↔ r ∉ b i) := by
    induction n with
    | zero => exact ⟨0, by decide,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨j,hj,e⟩ := ih (by omega)
      let x : Col := ⟨n,hn⟩
      by_cases hx : r ∈ b x
      · refine ⟨j,by rw [pow_succ];omega,?_⟩
        intro i hi
        by_cases he : i.val = n
        · have hix : i = x := Fin.ext he
          subst i
          simp [x,Nat.testBit_lt_two_pow hj,show r ∈ b ⟨n,hn⟩ from hx]
        · exact e i (by omega)
      · refine ⟨2^n+j,by rw [pow_succ];omega,?_⟩
        intro i hi
        by_cases he : i.val = n
        · have hix : i = x := Fin.ext he
          subst i
          simp [x,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hj,show r ∉ b ⟨n,hn⟩ from hx]
        · rw [Nat.testBit_two_pow_add_gt (show i.val < n by omega)]
          exact e i (by omega)
  obtain ⟨j,hj,e⟩ := aux 16 le_rfl
  exact ⟨j,hj,fun i => e i i.isLt⟩

theorem var_enc {j : Nat} {b : B} {r : Fin 6} (e : Enc j b r) (i : Col) :
    lane (var8 i) j = (decide (r ∉ b i)).toNat := by
  rw [var8,col_eq _ _ _ i.isLt e.1]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp [e.2])

theorem vec_enc {j : Nat} {b : B} {r : Fin 6} (e : Enc j b r) (a : Atom) :
    lane a.vec j = (a.hit b r).toNat := by
  have ba (x y : Bool) : x.toNat &&& y.toNat = (x && y).toNat := by cases x <;> cases y <;> rfl
  cases a <;> simp only [Atom.vec,Atom.hit,lane_and,var_enc e,ba]

theorem vec_small (a : Atom) (j : Nat) : lane a.vec j ≤ 1 := by
  cases a <;> simp only [Atom.vec,lane_and,var8]
  · exact Nat.and_le_right.trans (colUnit _ _ _)
  · exact colUnit _ _ _
end Link8

module

public import Covering17.Table8
public import Covering17.Perm8

@[expose] public section

/-!
For an arbitrary nonnegative integral score, every row scores at most M
on the surviving table. The other five rows score at most 5M together.
The row must therefore score at least the total requirement minus 5M.
Each valid automorphism propagates exclusions without choosing a pivot.
-/
namespace Link8
open Finset

def checkCap (d : Nat) (k : Fin 3) (ws : Weights) (M : Nat) : Bool :=
  decide (mass ws ≤ 32767) && decide (M ≤ 32767) &&
  decide (req k ws - 5*M ≤ 32768) && (d &&& geMask ws (M+1) == 0)

def tighten (d : Nat) (k : Fin 3) (ws : Weights) (M : Nat) :=
  d &&& geMask ws (req k ws - 5*M)

theorem tightenKeeps {k d ws M} (h : Keeps k d)
    (ok : checkCap d k ws M = true) : Keeps k (tighten d k ws M) := by
  simp only [checkCap,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨hw,hM⟩,ht⟩,zero⟩ := ok
  intro j used
  rw [tighten,Nat.testBit_and,h j used,Bool.true_and]
  obtain ⟨hj,b,e,c,r,er⟩ := used
  have bound (s : Fin 6) : val b s ws ≤ M := by
    obtain ⟨i,ei⟩ := enc_exists b s
    have hd := h i ⟨ei.1,b,e,c,s,ei.2⟩
    have no := congrArg (fun n : Nat => n.testBit (16*i)) zero
    simp only [Nat.testBit_and,hd,Bool.true_and,Nat.zero_testBit] at no
    by_contra! hi
    have yes := (geMask_spec ei hw (M+1) (by omega)).mpr hi
    rw [yes] at no
    contradiction
  have rest : ∑ s ∈ univ.erase r, val b s ws ≤ 5*M := by
    apply le_trans (sum_le_sum (s := univ.erase r) (fun i _ => bound i))
    simp [card_erase_of_mem (mem_univ r)]
  have tot := totalBound e c ws
  rw [← sum_erase_add _ _ (mem_univ r)] at tot
  apply (geMask_spec (b := b) (r := r) ⟨hj,er⟩ hw _ ht).mpr
  omega

abbrev Action := List (Col × Col) × List (Fin 8 × Fin 8)
def closeSym (d : Nat) (xs : List Action) : Nat := xs.foldl (fun a x => sym a x.1) d

theorem closeSym_keeps {k d xs} (h : Keeps k d)
    (ok : List.all xs (fun x : Action => symOK k x.1 x.2) = true) :
    Keeps k (closeSym d xs) := by
  induction xs generalizing d with
  | nil => exact h
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact ih (symKeeps h ok.1) ok.2

structure Stage where
  ws : Weights
  cap : Nat
  acts : List Action

def verify (k : Fin 3) : List Stage → Nat → Bool
  | [], d => d == 0
  | s :: ss, d =>
    checkCap d k s.ws s.cap && s.acts.all (fun x => symOK k x.1 x.2) &&
    verify k ss (closeSym (tighten d k s.ws s.cap) s.acts)

theorem verify_sound {k ss d} (h : Keeps k d) (ok : verify k ss d = true) :
    Keeps k 0 := by
  induction ss generalizing d with
  | nil =>
    have hh : d = 0 := beq_iff_eq.mp ok
    rwa [hh] at h
  | cons s ss ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ih (closeSym_keeps (tightenKeeps h ok.1.1) ok.1.2) ok.2

def NoLow (k : Fin 3) : Prop :=
  ∀ b : B, Extension (model k) b → (∀ i, (b i).card ≤ 2) → False

theorem noLow_of_verify (k : Fin 3) (ss : List Stage)
    (ok : verify k ss initial = true) : NoLow k := by
  intro b e c
  obtain ⟨i,ei⟩ := enc_exists b 0
  have hf := verify_sound (init_keeps k) ok i ⟨ei.1,b,e,c,0,ei.2⟩
  simp at hf

end Link8

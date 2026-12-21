module

public import Covering17.Exact15
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace C17_11_4

/-- The minimum cardinality of a family of k-subsets covering every
t-subset of a v-set, with the natural-number convention for an empty set. -/
noncomputable def C (v k t : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ B : Finset (Finset (Fin v)), B.card = n ∧
    (∀ b ∈ B, b.card = k) ∧
    ∀ x : Finset (Fin v), x.card = t → ∃ b ∈ B, x ⊆ b}

/-- The covering number C(17,11,4) is exactly 15. -/
theorem coveringNumber_eq : C 17 11 4 = 15 := by
  let s := {n : ℕ | ∃ B : Finset Block, B.card = n ∧ ValidCover B}
  have up : 15 ∈ s := by
    obtain ⟨B, hb, hc⟩ := exact15.1
    have low := (cover_iff B.card).mp ⟨B,le_rfl,hc⟩
    exact ⟨B, le_antisymm hb low, hc⟩
  change sInf s = 15
  refine le_antisymm (Nat.sInf_le up) ?_
  obtain ⟨B, hB, hc⟩ := (show sInf s ∈ s from Nat.sInf_mem ⟨15,up⟩)
  exact (cover_iff _).mp ⟨B, hB.le, hc⟩

end C17_11_4

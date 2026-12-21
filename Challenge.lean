module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

public section

/-- Independently spell out the required proposition using only finite sets. -/
theorem exact15_expanded :
    (∃ B : Finset (Finset (Fin 17)), B.card ≤ 15 ∧
      (∀ b ∈ B, b.card = 11) ∧
      ∀ x : Finset (Fin 17), x.card = 4 → ∃ b ∈ B, x ⊆ b) ∧
    ¬(∃ B : Finset (Finset (Fin 17)), B.card ≤ 14 ∧
      (∀ b ∈ B, b.card = 11) ∧
      ∀ x : Finset (Fin 17), x.card = 4 → ∃ b ∈ B, x ⊆ b) := by sorry

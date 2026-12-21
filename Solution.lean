module

public import Covering17.Number

public section

/-- Independently spell out the required proposition using only finite sets. -/
theorem exact15_expanded :
    (∃ B : Finset (Finset (Fin 17)), B.card ≤ 15 ∧
      (∀ b ∈ B, b.card = 11) ∧
      ∀ x : Finset (Fin 17), x.card = 4 → ∃ b ∈ B, x ⊆ b) ∧
    ¬(∃ B : Finset (Finset (Fin 17)), B.card ≤ 14 ∧
      (∀ b ∈ B, b.card = 11) ∧
      ∀ x : Finset (Fin 17), x.card = 4 → ∃ b ∈ B, x ⊆ b) := C17_11_4.exact15

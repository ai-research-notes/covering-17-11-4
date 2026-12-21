module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-! Finite covering number specification for C(17,11,4). -/

namespace C17_11_4

-- C17CoverSpec
abbrev Point := Fin 17
abbrev Block := Finset Point

/-- Every member is an 11-element block, and every 4-element set is
contained in at least one block. -/
def ValidCover (blocks : Finset Block) : Prop :=
  (∀ b ∈ blocks, b.card = 11) ∧
  (∀ t : Finset Point, t.card = 4 → ∃ b ∈ blocks, t ⊆ b)

/-- A cover containing at most `n` DISTINCT blocks. Repeated blocks
never improve a covering and may be discarded. -/
def CoverAtMost (n : ℕ) : Prop :=
  ∃ blocks : Finset Block, blocks.card ≤ n ∧ ValidCover blocks

/-- Exact value 15: existence of a cover by at most 15 blocks, and
nonexistence of any cover by at most 14 blocks. -/
def Exact15 : Prop :=
  CoverAtMost 15 ∧ ¬ CoverAtMost 14

end C17_11_4

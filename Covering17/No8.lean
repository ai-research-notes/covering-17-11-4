module

public import Covering17.Degree8
public import Covering17.Bridge8
public import Covering17.Classify8
public import Covering17.Twins8
public import Covering17.Special3
public import Covering17.Dual8T0
public import Covering17.Dual8T1
public import Covering17.Dual8T2

@[expose] public section

namespace Link8

theorem allExcluded : ∀ k : Fin 3, Exclude k := by
  intro k b e
  have lo : ∀ i, (b i).card ≤ 2 := by
    by_cases hk : k = 2
    · subst k
      intro i
      by_contra h
      exact special3 b e ⟨i,by have := e.cap i; omega⟩
    · exact twins_cap hk e
  have low : NoLow k := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl|rfl|rfl
    · exact noLow0
    · exact noLow1
    · exact noLow2
  exact low b e lo

end Link8

namespace C17_11_4

theorem minDegree9 (blocks : Finset Block) (hc : ValidCover blocks) (h14 : blocks.card = 14) :
    ∀ x : Point, 9 ≤ (blocks.filter (fun r => x ∈ r)).card :=
  Link8Bridge.minimumNine blocks hc h14
    (original_cover_every_point_degree_at_least_eight blocks hc)
    (original_degree8_forces_all_pair_codegrees_five blocks hc)
    Link8.classification Link8.allExcluded

end C17_11_4

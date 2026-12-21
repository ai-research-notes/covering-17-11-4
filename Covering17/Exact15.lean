module

public import Covering17.Upper8
public import Covering17.No8
public import Covering17.Fast94
public import Covering17.Global
public import Covering17.Local9

@[expose] public section

namespace C17_11_4

/-- A covering by fourteen distinct eleven-subsets of seventeen points is impossible. -/
theorem noFourteen (B : Finset Block) (h14 : B.card = 14) (hc : ValidCover B) : False := by
  have hmin := minDegree9 B hc h14
  exact LinkReduction.excludeFilter Link9.localLaw B hc h14 hmin
    (fun x y hxy hx hy => Fast94.exclusion B hc x y hxy h14 hmin hx hy)

/-- The original covering-number specification, with no hypotheses. -/
theorem exact15 : Exact15 :=
  ⟨upper15_witness, noCoverAtMost14_of_noExact14 noFourteen⟩

theorem cover_iff (n : ℕ) : CoverAtMost n ↔ 15 ≤ n := by
  constructor
  · rintro ⟨B, hn, hc⟩
    by_contra h
    exact exact15.2 ⟨B, by omega, hc⟩
  · intro h
    obtain ⟨B, hB, hc⟩ := exact15.1
    exact ⟨B, hB.trans h, hc⟩

end C17_11_4

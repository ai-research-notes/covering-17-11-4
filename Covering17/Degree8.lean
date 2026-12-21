module

public import Covering17.GeoPrelude
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Minimum point degree and the forced codegrees at a point of degree eight. -/

namespace C17_11_4

-- C17Shared4TwoClassesFillMissingRow
theorem shared4_two_triangle_classes_fill_missing_row
    (free : Finset Point) (rows : Fin 4 → Block)
    (i : Fin 4) (s t : Finset (Fin 4))
    (his : i ∈ s) (hit : i ∈ t)
    (hst : s ≠ t)
    (hS : shared4MaskCount free rows s = 3)
    (hT : shared4MaskCount free rows t = 3)
    (hSix : (free.filter (fun p => p ∉ rows i)).card = 6) :
    free.filter (fun p => p ∉ rows i) =
      (free.filter (fun p => shared4OmittedMask rows p = s)) ∪
      (free.filter (fun p => shared4OmittedMask rows p = t)) := by
  classical
  let S : Finset Point :=
    free.filter (fun p => shared4OmittedMask rows p = s)
  let T : Finset Point :=
    free.filter (fun p => shared4OmittedMask rows p = t)
  let M : Finset Point := free.filter (fun p => p ∉ rows i)
  have hScard : S.card = 3 := hS
  have hTcard : T.card = 3 := hT
  have hMcard : M.card = 6 := hSix
  have hDisjoint : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hSp hTp
    have hmaskS := (Finset.mem_filter.mp hSp).2
    have hmaskT := (Finset.mem_filter.mp hTp).2
    exact hst (hmaskS.symm.trans hmaskT)
  have hSubset : S ∪ T ⊆ M := by
    intro p hp
    rcases Finset.mem_union.mp hp with hSp | hTp
    · obtain ⟨hFree, hMask⟩ := Finset.mem_filter.mp hSp
      have hMissing : i ∈ shared4OmittedMask rows p := by
        rw [hMask]
        exact his
      exact Finset.mem_filter.mpr
        ⟨hFree, (Finset.mem_filter.mp hMissing).2⟩
    · obtain ⟨hFree, hMask⟩ := Finset.mem_filter.mp hTp
      have hMissing : i ∈ shared4OmittedMask rows p := by
        rw [hMask]
        exact hit
      exact Finset.mem_filter.mpr
        ⟨hFree, (Finset.mem_filter.mp hMissing).2⟩
  have hCard : (S ∪ T).card = 6 := by
    rw [Finset.card_union_of_disjoint hDisjoint]
    omega
  have hEq : S ∪ T = M :=
    Finset.eq_of_subset_of_card_le hSubset (by omega)
  exact hEq.symm

-- C17Shared4DMaskSingleton
theorem shared4_triangle_D_points_omit_only_distinguished_row
    (free : Finset Point) (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hS : shared4MaskCount free rows s = 3)
    (hT : shared4MaskCount free rows t = 3)
    (hU : shared4MaskCount free rows u = 3)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hds : d ∉ s) (hdt : d ∉ t) (hdu : d ∉ u)
    (hSix : ∀ i : Fin 4,
      (free.filter (fun p => p ∉ rows i)).card = 6)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u)) :
    ∀ p ∈ free.filter (fun p => p ∉ rows d),
      shared4OmittedMask rows p = {d} := by
  classical
  intro p hpD
  have hpFree : p ∈ free := (Finset.mem_filter.mp hpD).1
  have hpDmissing : p ∉ rows d := (Finset.mem_filter.mp hpD).2
  have hInMaskD : d ∈ shared4OmittedMask rows p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpDmissing⟩
  have hCannotClass (w : Finset (Fin 4)) (hdw : d ∉ w) :
      shared4OmittedMask rows p ≠ w := by
    intro hEq
    rw [hEq] at hInMaskD
    exact hdw hInMaskD
  have hNotS := hCannotClass s hds
  have hNotT := hCannotClass t hdt
  have hNotU := hCannotClass u hdu
  apply Finset.ext
  intro i
  constructor
  · intro hOmitted
    by_cases hid : i = d
    · subst i
      exact Finset.mem_singleton_self d
    · have hMiss : p ∈ free.filter (fun q => q ∉ rows i) :=
        Finset.mem_filter.mpr
          ⟨hpFree, (Finset.mem_filter.mp hOmitted).2⟩
      rcases hTriangle i hid with ⟨his, hit⟩ |
          ⟨his, hiu⟩ | ⟨hit, hiu⟩
      · have hRow := shared4_two_triangle_classes_fill_missing_row
          free rows i s t his hit hst hS hT (hSix i)
        rw [hRow] at hMiss
        rcases Finset.mem_union.mp hMiss with hpS | hpT
        · exact False.elim (hNotS (Finset.mem_filter.mp hpS).2)
        · exact False.elim (hNotT (Finset.mem_filter.mp hpT).2)
      · have hRow := shared4_two_triangle_classes_fill_missing_row
          free rows i s u his hiu hsu hS hU (hSix i)
        rw [hRow] at hMiss
        rcases Finset.mem_union.mp hMiss with hpS | hpU
        · exact False.elim (hNotS (Finset.mem_filter.mp hpS).2)
        · exact False.elim (hNotU (Finset.mem_filter.mp hpU).2)
      · have hRow := shared4_two_triangle_classes_fill_missing_row
          free rows i t u hit hiu htu hT hU (hSix i)
        rw [hRow] at hMiss
        rcases Finset.mem_union.mp hMiss with hpT | hpU
        · exact False.elim (hNotT (Finset.mem_filter.mp hpT).2)
        · exact False.elim (hNotU (Finset.mem_filter.mp hpU).2)
  · intro hi
    have hid : i = d := Finset.mem_singleton.mp hi
    subst i
    exact hInMaskD

-- C17OriginalUnsharedTripleToXOnly
def originalXOnlyRows (blocks : Finset Block) (x y : Point) : Finset Block :=
  blocks.filter (fun b => x ∈ b ∧ y ∉ b)

/-- If a triple from the actual fifteen free points does not occur in
ANY original block containing both x and y, then the four-set formed
by adjoining x is covered by an original block containing x but not y. -/
theorem original_x_only_blocks_cover_unshared_triple
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (p q r : Point)
    (hp : p ∈ originalShared4Free x y)
    (hq : q ∈ originalShared4Free x y)
    (hr : r ∈ originalShared4Free x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hNotShared :
      ∀ b ∈ originalShared4Rows blocks x y,
        ¬ (p ∈ b ∧ q ∈ b ∧ r ∈ b)) :
    ∃ b ∈ originalXOnlyRows blocks x y,
      p ∈ b ∧ q ∈ b ∧ r ∈ b := by
  classical
  have hpNoX : p ≠ x :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  have hqNoX : q ≠ x :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
  have hrNoX : r ≠ x :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
  have hNoX : x ∉ ({p, q, r} : Finset Point) := by
    simp [hpNoX.symm, hqNoX.symm, hrNoX.symm]
  have hNoP : p ∉ ({q, r} : Finset Point) := by
    simp [hpq, hpr]
  have hNoQ : q ∉ ({r} : Finset Point) := by
    simp [hqr]
  have hQuad : ({x, p, q, r} : Finset Point).card = 4 := by
    rw [Finset.card_insert_of_notMem hNoX,
      Finset.card_insert_of_notMem hNoP,
      Finset.card_insert_of_notMem hNoQ]
    simp
  obtain ⟨b, hb, hSub⟩ := hc.2 {x, p, q, r} hQuad
  have hxb : x ∈ b := hSub (by simp)
  have hpb : p ∈ b := hSub (by simp)
  have hqb : q ∈ b := hSub (by simp)
  have hrb : r ∈ b := hSub (by simp)
  have hyNot : y ∉ b := by
    intro hyb
    have hbShared : b ∈ originalShared4Rows blocks x y :=
      Finset.mem_filter.mpr ⟨hb, hxb, hyb⟩
    exact (hNotShared b hbShared) ⟨hpb, hqb, hrb⟩
  exact ⟨b, Finset.mem_filter.mpr ⟨hb, hxb, hyNot⟩,
    hpb, hqb, hrb⟩

-- C17Shared4ExactRowIncidence
theorem shared4_omission_mask_row_membership_iff
    (rows : Fin 4 → Block) (p : Point) (i : Fin 4) :
    p ∈ rows i ↔ i ∉ shared4OmittedMask rows p := by
  classical
  simp [shared4OmittedMask]

theorem shared4_3336_exact_row_incidence
    (free A B C D : Finset Point)
    (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hFull : (((A ∪ B) ∪ C) ∪ D) = free)
    (hA : ∀ p ∈ A, shared4OmittedMask rows p = s)
    (hB : ∀ p ∈ B, shared4OmittedMask rows p = t)
    (hC : ∀ p ∈ C, shared4OmittedMask rows p = u)
    (hD : ∀ p ∈ D, shared4OmittedMask rows p = {d})
    (p : Point) (hp : p ∈ free) (i : Fin 4) :
    p ∈ rows i ↔
      (p ∈ A ∧ i ∉ s) ∨
      (p ∈ B ∧ i ∉ t) ∨
      (p ∈ C ∧ i ∉ u) ∨
      (p ∈ D ∧ i ≠ d) := by
  classical
  have hRow :=
    shared4_omission_mask_row_membership_iff rows p i
  constructor
  · intro hPresent
    have hNotMask : i ∉ shared4OmittedMask rows p := hRow.mp hPresent
    have hInUnion : p ∈ (((A ∪ B) ∪ C) ∪ D) := by
      rw [hFull]
      exact hp
    rcases Finset.mem_union.mp hInUnion with hABC | hPD
    · rcases Finset.mem_union.mp hABC with hAB | hPC
      · rcases Finset.mem_union.mp hAB with hPA | hPB
        · exact Or.inl ⟨hPA, by simpa [hA p hPA] using hNotMask⟩
        · exact Or.inr (Or.inl
            ⟨hPB, by simpa [hB p hPB] using hNotMask⟩)
      · exact Or.inr (Or.inr (Or.inl
          ⟨hPC, by simpa [hC p hPC] using hNotMask⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨hPD, by simpa [hD p hPD] using hNotMask⟩))
  · intro hClass
    apply hRow.mpr
    rcases hClass with hPA | hPB | hPC | hPD
    · simpa [hA p hPA.1] using hPA.2
    · simpa [hB p hPB.1] using hPB.2
    · simpa [hC p hPC.1] using hPC.2
    · simpa [hD p hPD.1] using hPD.2

-- C17Shared4CrossGroupTripleNoIndexedRow
theorem shared4_cross_group_D_triple_not_in_any_indexed_row
    (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hpD : shared4OmittedMask rows p = {d})
    (hqS : shared4OmittedMask rows q = s)
    (hrT : shared4OmittedMask rows r = t) :
    ∀ i : Fin 4, ¬ (p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) := by
  classical
  intro i hAll
  obtain ⟨hpi, hqi, hri⟩ := hAll
  have hiNotD : i ≠ d := by
    have hNotMask :=
      (shared4_omission_mask_row_membership_iff rows p i).mp hpi
    rw [hpD] at hNotMask
    simpa using hNotMask
  have hiNotS : i ∉ s := by
    have hNotMask :=
      (shared4_omission_mask_row_membership_iff rows q i).mp hqi
    rw [hqS] at hNotMask
    exact hNotMask
  have hiNotT : i ∉ t := by
    have hNotMask :=
      (shared4_omission_mask_row_membership_iff rows r i).mp hri
    rw [hrT] at hNotMask
    exact hNotMask
  rcases hTriangle i hiNotD with hST | hSU | hTU
  · exact hiNotS hST.1
  · exact hiNotS hSU.1
  · exact hiNotT hTU.1

/-- Equivalent abstract case in which the third free point belongs
to class u instead of t. -/
theorem shared4_cross_group_D_AC_not_in_any_indexed_row
    (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hpD : shared4OmittedMask rows p = {d})
    (hqS : shared4OmittedMask rows q = s)
    (hrU : shared4OmittedMask rows r = u) :
    ∀ i : Fin 4, ¬ (p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) := by
  intro i hAll
  obtain ⟨hpi, hqi, hri⟩ := hAll
  have hiNotD : i ≠ d := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows p i).mp hpi
    rw [hpD] at hm
    simpa using hm
  have hiNotS : i ∉ s := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows q i).mp hqi
    rw [hqS] at hm
    exact hm
  have hiNotU : i ∉ u := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows r i).mp hri
    rw [hrU] at hm
    exact hm
  rcases hTriangle i hiNotD with hST | hSU | hTU
  · exact hiNotS hST.1
  · exact hiNotS hSU.1
  · exact hiNotU hTU.2

theorem shared4_cross_group_D_BC_not_in_any_indexed_row
    (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hpD : shared4OmittedMask rows p = {d})
    (hqT : shared4OmittedMask rows q = t)
    (hrU : shared4OmittedMask rows r = u) :
    ∀ i : Fin 4, ¬ (p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) := by
  intro i hAll
  obtain ⟨hpi, hqi, hri⟩ := hAll
  have hiNotD : i ≠ d := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows p i).mp hpi
    rw [hpD] at hm
    simpa using hm
  have hiNotT : i ∉ t := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows q i).mp hqi
    rw [hqT] at hm
    exact hm
  have hiNotU : i ∉ u := by
    have hm :=
      (shared4_omission_mask_row_membership_iff rows r i).mp hri
    rw [hrU] at hm
    exact hm
  rcases hTriangle i hiNotD with hST | hSU | hTU
  · exact hiNotT hST.2
  · exact hiNotU hSU.2
  · exact hiNotT hTU.1

-- C17OriginalCrossGroupDemandUsesXOnly
theorem original_unshared_indexed_triple_in_genuine_x_only_block
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (rows : Fin 4 → Block)
    (hSurj : ∀ b ∈ originalShared4Rows blocks x y,
      ∃ i : Fin 4, rows i = b)
    (p q r : Point)
    (hp : p ∈ originalShared4Free x y)
    (hq : q ∈ originalShared4Free x y)
    (hr : r ∈ originalShared4Free x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hNone : ∀ i : Fin 4,
      ¬ (p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)) :
    ∃ b ∈ originalXOnlyRows blocks x y,
      p ∈ b ∧ q ∈ b ∧ r ∈ b := by
  have hNotShared :
      ∀ b ∈ originalShared4Rows blocks x y,
        ¬ (p ∈ b ∧ q ∈ b ∧ r ∈ b) := by
    intro b hb hThree
    obtain ⟨i, hi⟩ := hSurj b hb
    exact (hNone i) (by simpa [hi] using hThree)
  exact original_x_only_blocks_cover_unshared_triple
    blocks hc x y hxy p q r hp hq hr hpq hpr hqr hNotShared

/-- Specialize the genuine residual-cover lemma to an abstract
D×A×B triple with the actual triangle omission masks. -/
theorem original_D_AB_triple_must_use_x_only_block
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (rows : Fin 4 → Block)
    (hSurj : ∀ b ∈ originalShared4Rows blocks x y,
      ∃ i : Fin 4, rows i = b)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hp : p ∈ originalShared4Free x y)
    (hq : q ∈ originalShared4Free x y)
    (hr : r ∈ originalShared4Free x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpD : shared4OmittedMask rows p = {d})
    (hqS : shared4OmittedMask rows q = s)
    (hrT : shared4OmittedMask rows r = t) :
    ∃ b ∈ originalXOnlyRows blocks x y,
      p ∈ b ∧ q ∈ b ∧ r ∈ b := by
  apply original_unshared_indexed_triple_in_genuine_x_only_block
    blocks hc x y hxy rows hSurj p q r
    hp hq hr hpq hpr hqr
  exact shared4_cross_group_D_triple_not_in_any_indexed_row
    rows s t u d hTriangle p q r hpD hqS hrT

/-- Same true residual-cover obligation for D×A×C. -/
theorem original_D_AC_triple_must_use_x_only_block
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (rows : Fin 4 → Block)
    (hSurj : ∀ b ∈ originalShared4Rows blocks x y,
      ∃ i : Fin 4, rows i = b)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hp : p ∈ originalShared4Free x y)
    (hq : q ∈ originalShared4Free x y)
    (hr : r ∈ originalShared4Free x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpD : shared4OmittedMask rows p = {d})
    (hqS : shared4OmittedMask rows q = s)
    (hrU : shared4OmittedMask rows r = u) :
    ∃ b ∈ originalXOnlyRows blocks x y,
      p ∈ b ∧ q ∈ b ∧ r ∈ b := by
  apply original_unshared_indexed_triple_in_genuine_x_only_block
    blocks hc x y hxy rows hSurj p q r
    hp hq hr hpq hpr hqr
  exact shared4_cross_group_D_AC_not_in_any_indexed_row
    rows s t u d hTriangle p q r hpD hqS hrU

/-- Same true residual-cover obligation for D×B×C. -/
theorem original_D_BC_triple_must_use_x_only_block
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (rows : Fin 4 → Block)
    (hSurj : ∀ b ∈ originalShared4Rows blocks x y,
      ∃ i : Fin 4, rows i = b)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (p q r : Point)
    (hp : p ∈ originalShared4Free x y)
    (hq : q ∈ originalShared4Free x y)
    (hr : r ∈ originalShared4Free x y)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpD : shared4OmittedMask rows p = {d})
    (hqT : shared4OmittedMask rows q = t)
    (hrU : shared4OmittedMask rows r = u) :
    ∃ b ∈ originalXOnlyRows blocks x y,
      p ∈ b ∧ q ∈ b ∧ r ∈ b := by
  apply original_unshared_indexed_triple_in_genuine_x_only_block
    blocks hc x y hxy rows hSurj p q r
    hp hq hr hpq hpr hqr
  exact shared4_cross_group_D_BC_not_in_any_indexed_row
    rows s t u d hTriangle p q r hpD hqT hrU

-- C17OriginalXOnlyDegreeCounts
theorem original_x_rows_split_shared_and_x_only
    (blocks : Finset Block) (x y : Point) :
    (originalShared4Rows blocks x y).card +
      (originalXOnlyRows blocks x y).card =
      (blocks.filter (fun b => x ∈ b)).card := by
  classical
  have hPart :
      blocks.filter (fun b => x ∈ b) =
      originalShared4Rows blocks x y ∪
        originalXOnlyRows blocks x y := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_union,
      originalShared4Rows, originalXOnlyRows]
    constructor
    · rintro ⟨hb, hxb⟩
      by_cases hyb : y ∈ b
      · exact Or.inl ⟨hb, hxb, hyb⟩
      · exact Or.inr ⟨hb, hxb, hyb⟩
    · rintro (⟨hb, hxb, _⟩ | ⟨hb, hxb, _⟩)
      · exact ⟨hb, hxb⟩
      · exact ⟨hb, hxb⟩
  have hDisj :
      Disjoint (originalShared4Rows blocks x y)
        (originalXOnlyRows blocks x y) := by
    apply Finset.disjoint_left.mpr
    intro b hbS hbO
    have hyb : y ∈ b := (Finset.mem_filter.mp hbS).2.2
    have hnY : y ∉ b := (Finset.mem_filter.mp hbO).2.2
    exact hnY hyb
  calc
    (originalShared4Rows blocks x y).card +
        (originalXOnlyRows blocks x y).card =
      (originalShared4Rows blocks x y ∪
        originalXOnlyRows blocks x y).card :=
      (Finset.card_union_of_disjoint hDisj).symm
    _ = (blocks.filter (fun b => x ∈ b)).card := by rw [hPart]

theorem original_degree8_codegree4_has_exactly_four_x_only_rows
    (blocks : Finset Block) (x y : Point)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hShared : (originalShared4Rows blocks x y).card = 4) :
    (originalXOnlyRows blocks x y).card = 4 := by
  have hSplit := original_x_rows_split_shared_and_x_only blocks x y
  omega

theorem original_degree7_codegree4_has_exactly_three_x_only_rows
    (blocks : Finset Block) (x y : Point)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 7)
    (hShared : (originalShared4Rows blocks x y).card = 4) :
    (originalXOnlyRows blocks x y).card = 3 := by
  have hSplit := original_x_rows_split_shared_and_x_only blocks x y
  omega

-- C17OriginalXOnlyFreeTenRows
theorem original_x_only_row_has_ten_free_points
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (b : Block)
    (hb : b ∈ originalXOnlyRows blocks x y) :
    ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 10 := by
  classical
  obtain ⟨hbBlocks, hxb, hyNot⟩ := Finset.mem_filter.mp hb
  have hSize : b.card = 11 := hc.1 b hbBlocks
  have hErase : (b.erase x).card + 1 = b.card :=
    Finset.card_erase_add_one hxb
  have hEq :
      (originalShared4Free x y).filter (fun p => p ∈ b) =
        b.erase x := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpFree, hpb⟩ := Finset.mem_filter.mp hp
      have hpNotX : p ≠ x :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hpFree).2).1
      exact Finset.mem_erase.mpr ⟨hpNotX, hpb⟩
    · intro hpErase
      obtain ⟨hpNotX, hpb⟩ := Finset.mem_erase.mp hpErase
      have hpNotY : p ≠ y := by
        intro hpy
        subst p
        exact hyNot hpb
      have hpFree : p ∈ originalShared4Free x y :=
        Finset.mem_erase.mpr
          ⟨hpNotY, Finset.mem_erase.mpr
            ⟨hpNotX, Finset.mem_univ p⟩⟩
      exact Finset.mem_filter.mpr ⟨hpFree, hpb⟩
  rw [hEq]
  omega

-- C17OriginalDegree7RealThreeRowsCrossDemands
theorem original_degree7_shared4_forces_three_real_ten_rows_cover_cross_demands
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 7)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      (originalXOnlyRows blocks x y).card = 3 ∧
      (∀ b ∈ originalXOnlyRows blocks x y,
        ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 10) ∧
      (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) ∧
      (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) ∧
      (∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) := by
  classical
  obtain ⟨rows, hRows, d, s, t, u, A, B, C, D,
    hsCard, htCard, huCard, hst, hsu, htu,
    hds, hdt, hdu, hTriangle,
    hAdef, hBdef, hCdef, hDdef,
    hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull⟩ :=
    original_shared4_genuine_3336_mask_partition_with_avoids
      blocks hc x y hxy hFour
  let free : Finset Point := originalShared4Free x y

  have hsCount : shared4MaskCount free rows s = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = s)).card = 3
    rw [← hAdef]
    exact hAcard
  have htCount : shared4MaskCount free rows t = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = t)).card = 3
    rw [← hBdef]
    exact hBcard
  have huCount : shared4MaskCount free rows u = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = u)).card = 3
    rw [← hCdef]
    exact hCcard

  obtain ⟨hInj, hSurj⟩ :=
    original_shared4_realized_triangle_rows_are_bijective
      blocks x y hFour free rows hRows
      s t u d hsCard htCard huCard
      hst hsu htu hds hdt hdu hTriangle
      hsCount htCount huCount

  have hSix (i : Fin 4) :
      (free.filter (fun p => p ∉ rows i)).card = 6 :=
    original_shared4_indexed_six_omissions
      blocks hc x y hxy hFour rows hRows i
  have hDsingle : ∀ p ∈ D,
      shared4OmittedMask rows p = {d} := by
    have h := shared4_triangle_D_points_omit_only_distinguished_row
      free rows s t u d hsCount htCount huCount
      hst hsu htu hds hdt hdu hSix hTriangle
    rw [hDdef]
    exact h

  have hAmask : ∀ p ∈ A, shared4OmittedMask rows p = s := by
    intro p hp
    rw [hAdef] at hp
    exact (Finset.mem_filter.mp hp).2
  have hBmask : ∀ p ∈ B, shared4OmittedMask rows p = t := by
    intro p hp
    rw [hBdef] at hp
    exact (Finset.mem_filter.mp hp).2
  have hCmask : ∀ p ∈ C, shared4OmittedMask rows p = u := by
    intro p hp
    rw [hCdef] at hp
    exact (Finset.mem_filter.mp hp).2

  have hFreeA : ∀ p ∈ A, p ∈ free := by
    intro p hp
    rw [hAdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeB : ∀ p ∈ B, p ∈ free := by
    intro p hp
    rw [hBdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeC : ∀ p ∈ C, p ∈ free := by
    intro p hp
    rw [hCdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeD : ∀ p ∈ D, p ∈ free := by
    intro p hp
    rw [hDdef] at hp
    exact (Finset.mem_filter.mp hp).1

  have hDifferent (S T : Finset Point)
      (hDisj : Disjoint S T) (p q : Point)
      (hp : p ∈ S) (hq : q ∈ T) : p ≠ q := by
    intro heq
    subst q
    exact (Finset.disjoint_left.mp hDisj) hp hq

  have hOnlyThree :=
    original_degree7_codegree4_has_exactly_three_x_only_rows
      blocks x y hDegree hFour
  have hTen :
      ∀ b ∈ originalXOnlyRows blocks x y,
        ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 10 := by
    intro b hb
    exact original_x_only_row_has_ten_free_points
      blocks hc x y b hb

  refine ⟨A, B, C, D, hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull, hOnlyThree,
    hTen, ?_, ?_, ?_⟩
  · intro p hpD q hqA r hrB
    have hpq : p ≠ q :=
      (hDifferent A D hAD q p hqA hpD).symm
    have hpr : p ≠ r :=
      (hDifferent B D hBD r p hrB hpD).symm
    have hqr : q ≠ r := hDifferent A B hAB q r hqA hrB
    exact original_D_AB_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeA q hqA) (hFreeB r hrB)
      hpq hpr hqr (hDsingle p hpD)
      (hAmask q hqA) (hBmask r hrB)
  · intro p hpD q hqA r hrC
    have hpq : p ≠ q :=
      (hDifferent A D hAD q p hqA hpD).symm
    have hpr : p ≠ r :=
      (hDifferent C D hCD r p hrC hpD).symm
    have hqr : q ≠ r := hDifferent A C hAC q r hqA hrC
    exact original_D_AC_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeA q hqA) (hFreeC r hrC)
      hpq hpr hqr (hDsingle p hpD)
      (hAmask q hqA) (hCmask r hrC)
  · intro p hpD q hqB r hrC
    have hpq : p ≠ q :=
      (hDifferent B D hBD q p hqB hpD).symm
    have hpr : p ≠ r :=
      (hDifferent C D hCD r p hrC hpD).symm
    have hqr : q ≠ r := hDifferent B C hBC q r hqB hrC
    exact original_D_BC_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeB q hqB) (hFreeC r hrC)
      hpq hpr hqr (hDsingle p hpD)
      (hBmask q hqB) (hCmask r hrC)

-- C17ThreeRows144Arithmetic
theorem three_rows_each_at_most_48_sum_at_most_144
    {ι : Type*} [DecidableEq ι] (R : Finset ι)
    (w : ι → ℕ)
    (hCard : R.card = 3)
    (hEach : ∀ i ∈ R, w i ≤ 48) :
    (∑ i ∈ R, w i) ≤ 144 := by
  classical
  have hLe : (∑ i ∈ R, w i) ≤ ∑ i ∈ R, (48 : ℕ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hEach i hi
  have hConst : (∑ i ∈ R, (48 : ℕ)) = 144 := by
    simp [hCard]
  omega

-- C17OriginalFreeGroupsCrossDemand162
noncomputable def shared4RealCrossPairs
    (A B C : Finset Point) : Finset (Point × Point) :=
  by
    classical
    exact (A.product B ∪ A.product C) ∪ B.product C

noncomputable def shared4RealCrossDemands
    (A B C D : Finset Point) :
    Finset (Point × (Point × Point)) :=
  D.product (shared4RealCrossPairs A B C)

theorem shared4_real_cross_demands_have_exactly_162
    (A B C D : Finset Point)
    (hA : A.card = 3)
    (hB : B.card = 3)
    (hC : C.card = 3)
    (hD : D.card = 6)
    (hAB : Disjoint A B)
    (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (shared4RealCrossDemands A B C D).card = 162 := by
  classical
  have hABAC : Disjoint (A.product B) (A.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpAC
    have hpB : p.2 ∈ B := (Finset.mem_product.mp hpAB).2
    have hpC : p.2 ∈ C := (Finset.mem_product.mp hpAC).2
    exact (Finset.disjoint_left.mp hBC) hpB hpC
  have hABBC : Disjoint (A.product B) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpBC
    have hpA : p.1 ∈ A := (Finset.mem_product.mp hpAB).1
    have hpB : p.1 ∈ B := (Finset.mem_product.mp hpBC).1
    exact (Finset.disjoint_left.mp hAB) hpA hpB
  have hACBC : Disjoint (A.product C) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAC hpBC
    have hpA : p.1 ∈ A := (Finset.mem_product.mp hpAC).1
    have hpB : p.1 ∈ B := (Finset.mem_product.mp hpBC).1
    exact (Finset.disjoint_left.mp hAB) hpA hpB
  have hPairDisjoint :
      Disjoint (A.product B ∪ A.product C) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpUnion hpBC
    rcases Finset.mem_union.mp hpUnion with hpAB | hpAC
    · exact (Finset.disjoint_left.mp hABBC) hpAB hpBC
    · exact (Finset.disjoint_left.mp hACBC) hpAC hpBC
  have hCardAB : (A.product B).card = 9 := by
    rw [Finset.product_eq_sprod, Finset.card_product, hA, hB]
  have hCardAC : (A.product C).card = 9 := by
    rw [Finset.product_eq_sprod, Finset.card_product, hA, hC]
  have hCardBC : (B.product C).card = 9 := by
    rw [Finset.product_eq_sprod, Finset.card_product, hB, hC]
  have hCross27 : (shared4RealCrossPairs A B C).card = 27 := by
    unfold shared4RealCrossPairs
    rw [Finset.card_union_of_disjoint hPairDisjoint,
      Finset.card_union_of_disjoint hABAC]
    omega
  unfold shared4RealCrossDemands
  rw [Finset.product_eq_sprod, Finset.card_product, hCross27, hD]

-- C17GenuineCrossDemandCapacityGeneralFormula
theorem genuine_cross_demand_general_capacity_formula
    (A B C D : Finset Point)
    (hAB : Disjoint A B)
    (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (shared4RealCrossDemands A B C D).card =
      D.card * (A.card * B.card + A.card * C.card + B.card * C.card) := by
  classical
  have hABAC : Disjoint (A.product B) (A.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpAC
    exact (Finset.disjoint_left.mp hBC)
      (Finset.mem_product.mp hpAB).2
      (Finset.mem_product.mp hpAC).2
  have hABBC : Disjoint (A.product B) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpBC
    exact (Finset.disjoint_left.mp hAB)
      (Finset.mem_product.mp hpAB).1
      (Finset.mem_product.mp hpBC).1
  have hACBC : Disjoint (A.product C) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hpAC hpBC
    exact (Finset.disjoint_left.mp hAB)
      (Finset.mem_product.mp hpAC).1
      (Finset.mem_product.mp hpBC).1
  have hPairsBC :
      Disjoint (A.product B ∪ A.product C) (B.product C) := by
    apply Finset.disjoint_left.mpr
    intro p hp hpBC
    rcases Finset.mem_union.mp hp with hpAB | hpAC
    · exact (Finset.disjoint_left.mp hABBC) hpAB hpBC
    · exact (Finset.disjoint_left.mp hACBC) hpAC hpBC
  have hABCard : (A.product B).card = A.card * B.card := by
    rw [Finset.product_eq_sprod, Finset.card_product]
  have hACCard : (A.product C).card = A.card * C.card := by
    rw [Finset.product_eq_sprod, Finset.card_product]
  have hBCCard : (B.product C).card = B.card * C.card := by
    rw [Finset.product_eq_sprod, Finset.card_product]
  have hCross :
      (shared4RealCrossPairs A B C).card =
        A.card * B.card + A.card * C.card + B.card * C.card := by
    unfold shared4RealCrossPairs
    rw [Finset.card_union_of_disjoint hPairsBC,
      Finset.card_union_of_disjoint hABAC,
      hABCard, hACCard, hBCCard]
  unfold shared4RealCrossDemands
  rw [Finset.product_eq_sprod, Finset.card_product, hCross]

-- C17GenuineCrossDemandsCoveredByRowFormula
noncomputable def genuineCrossDemandsCoveredByRow
    (A B C D row : Finset Point) :
    Finset (Point × (Point × Point)) :=
  (shared4RealCrossDemands A B C D).filter
    (fun t => t.1 ∈ row ∧ t.2.1 ∈ row ∧ t.2.2 ∈ row)

theorem genuine_cross_demands_covered_by_row_exact_formula
    (A B C D row : Finset Point)
    (hAB : Disjoint A B)
    (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (genuineCrossDemandsCoveredByRow A B C D row).card =
      (D.filter (fun p => p ∈ row)).card *
        ((A.filter (fun p => p ∈ row)).card *
           (B.filter (fun p => p ∈ row)).card +
         (A.filter (fun p => p ∈ row)).card *
           (C.filter (fun p => p ∈ row)).card +
         (B.filter (fun p => p ∈ row)).card *
           (C.filter (fun p => p ∈ row)).card) := by
  classical
  let Ap : Finset Point := A.filter (fun p => p ∈ row)
  let Bp : Finset Point := B.filter (fun p => p ∈ row)
  let Cp : Finset Point := C.filter (fun p => p ∈ row)
  let Dp : Finset Point := D.filter (fun p => p ∈ row)
  have hEq :
      genuineCrossDemandsCoveredByRow A B C D row =
        shared4RealCrossDemands Ap Bp Cp Dp := by
    ext t
    rcases t with ⟨p, q, r⟩
    simp only [genuineCrossDemandsCoveredByRow,
      shared4RealCrossDemands, shared4RealCrossPairs,
      Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_union, Finset.mem_filter]
    simp only [Ap, Bp, Cp, Dp, Finset.mem_filter]
    tauto
  have hABp : Disjoint Ap Bp := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    exact (Finset.disjoint_left.mp hAB)
      (Finset.mem_filter.mp hpA).1
      (Finset.mem_filter.mp hpB).1
  have hACp : Disjoint Ap Cp := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpC
    exact (Finset.disjoint_left.mp hAC)
      (Finset.mem_filter.mp hpA).1
      (Finset.mem_filter.mp hpC).1
  have hBCp : Disjoint Bp Cp := by
    apply Finset.disjoint_left.mpr
    intro p hpB hpC
    exact (Finset.disjoint_left.mp hBC)
      (Finset.mem_filter.mp hpB).1
      (Finset.mem_filter.mp hpC).1
  rw [hEq]
  exact genuine_cross_demand_general_capacity_formula
    Ap Bp Cp Dp hABp hACp hBCp

-- C17Shared4ResidualCapacityTable
def shared4ResidualCapacity (p : ℕ) : ℕ :=
  if p = 1 then 27
  else if p = 2 then 42
  else if p = 3 then 48
  else if p = 4 then 48
  else if p = 5 then 40
  else if p = 6 then 30
  else 0

theorem shared4_one_row_capacity_exact_finite :
    ∀ (p : Fin 7) (a b c : Fin 4),
      1 ≤ p.val →
      p.val + a.val + b.val + c.val = 10 →
      p.val * (a.val*b.val + a.val*c.val + b.val*c.val) ≤
        shared4ResidualCapacity p.val := by
  intro p
  fin_cases p <;> decide

theorem shared4_one_row_capacity_at_most_48 :
    ∀ p : Fin 7, shared4ResidualCapacity p.val ≤ 48 := by
  decide

theorem shared4_one_row_capacity_exact_of_nat
    (p a b c : ℕ)
    (hpMin : 1 ≤ p) (hpMax : p ≤ 6)
    (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hSize : p + a + b + c = 10) :
    p * (a*b + a*c + b*c) ≤ shared4ResidualCapacity p := by
  have hp7 : p < 7 := by omega
  have ha4 : a < 4 := by omega
  have hb4 : b < 4 := by omega
  have hc4 : c < 4 := by omega
  exact shared4_one_row_capacity_exact_finite
    ⟨p, hp7⟩ ⟨a, ha4⟩ ⟨b, hb4⟩ ⟨c, hc4⟩
    hpMin hSize

theorem shared4_three_row_capacity_at_most_144
    (p q r : Fin 7) :
    shared4ResidualCapacity p.val +
      shared4ResidualCapacity q.val +
      shared4ResidualCapacity r.val ≤ 144 := by
  have hp := shared4_one_row_capacity_at_most_48 p
  have hq := shared4_one_row_capacity_at_most_48 q
  have hr := shared4_one_row_capacity_at_most_48 r
  omega

-- C17RealResidualRowABCDCountsTen
theorem real_residual_row_ABC_plus_D_occupancy_eq_ten
    (free ABC D row : Finset Point)
    (hPartition : ABC ∪ D = free)
    (hDisjoint : Disjoint ABC D)
    (hTen : (free.filter (fun p => p ∈ row)).card = 10) :
    (ABC.filter (fun p => p ∈ row)).card +
      (D.filter (fun p => p ∈ row)).card = 10 := by
  classical
  have hDisj :
      Disjoint (ABC.filter (fun p => p ∈ row))
        (D.filter (fun p => p ∈ row)) := by
    apply Finset.disjoint_left.mpr
    intro p hpABC hpD
    exact (Finset.disjoint_left.mp hDisjoint)
      (Finset.mem_filter.mp hpABC).1
      (Finset.mem_filter.mp hpD).1
  have hUnion :
      (free.filter (fun p => p ∈ row)) =
        (ABC.filter (fun p => p ∈ row)) ∪
        (D.filter (fun p => p ∈ row)) := by
    rw [← hPartition, Finset.filter_union]
  rw [hUnion, Finset.card_union_of_disjoint hDisj] at hTen
  exact hTen

theorem real_ABC_three_groups_total_nine
    (A B C : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    ((A ∪ B) ∪ C).card = 9 := by
  classical
  have hDisj : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpC
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · exact (Finset.disjoint_left.mp hAC) hpA hpC
    · exact (Finset.disjoint_left.mp hBC) hpB hpC
  rw [Finset.card_union_of_disjoint hDisj,
    Finset.card_union_of_disjoint hAB, hA, hB, hC]

-- C17RealResidualRowFourGroupOccupancyTen
theorem real_residual_row_D_A_B_C_occupancies_sum_ten
    (free A B C D row : Finset Point)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hTen : (free.filter (fun p => p ∈ row)).card = 10) :
    (D.filter (fun p => p ∈ row)).card +
      (A.filter (fun p => p ∈ row)).card +
      (B.filter (fun p => p ∈ row)).card +
      (C.filter (fun p => p ∈ row)).card = 10 := by
  classical
  let ABC : Finset Point := ((A ∪ B) ∪ C)
  have hABCD : Disjoint ABC D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpD
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · exact (Finset.disjoint_left.mp hAD) hpA hpD
      · exact (Finset.disjoint_left.mp hBD) hpB hpD
    · exact (Finset.disjoint_left.mp hCD) hpC hpD
  have hAB_C : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hpC
    rcases Finset.mem_union.mp hp with hpA | hpB
    · exact (Finset.disjoint_left.mp hAC) hpA hpC
    · exact (Finset.disjoint_left.mp hBC) hpB hpC
  have hABFilter : Disjoint
      (A.filter (fun p => p ∈ row))
      (B.filter (fun p => p ∈ row)) := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    exact (Finset.disjoint_left.mp hAB)
      (Finset.mem_filter.mp hpA).1 (Finset.mem_filter.mp hpB).1
  have hABCFilter : Disjoint
      ((A ∪ B).filter (fun p => p ∈ row))
      (C.filter (fun p => p ∈ row)) := by
    apply Finset.disjoint_left.mpr
    intro p hpAB hpC
    exact (Finset.disjoint_left.mp hAB_C)
      (Finset.mem_filter.mp hpAB).1 (Finset.mem_filter.mp hpC).1
  have hABCcount :
      (ABC.filter (fun p => p ∈ row)).card =
        (A.filter (fun p => p ∈ row)).card +
        (B.filter (fun p => p ∈ row)).card +
        (C.filter (fun p => p ∈ row)).card := by
    dsimp [ABC]
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint hABCFilter,
      Finset.filter_union,
      Finset.card_union_of_disjoint hABFilter]
  have hPartABC : ABC ∪ D = free := hPart
  have hCap := real_residual_row_ABC_plus_D_occupancy_eq_ten
    free ABC D row hPartABC hABCD hTen
  rw [hABCcount] at hCap
  omega

-- C17GenuineRowDemandCapacityLeTable
theorem real_residual_ten_row_cross_demand_capacity_le_table
    (free A B C D row : Finset Point)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hTen : (free.filter (fun p => p ∈ row)).card = 10) :
    (genuineCrossDemandsCoveredByRow A B C D row).card ≤
      shared4ResidualCapacity (D.filter (fun p => p ∈ row)).card := by
  classical
  let a : ℕ := (A.filter (fun p => p ∈ row)).card
  let b : ℕ := (B.filter (fun p => p ∈ row)).card
  let c : ℕ := (C.filter (fun p => p ∈ row)).card
  let p : ℕ := (D.filter (fun p => p ∈ row)).card
  have ha : a ≤ 3 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q => q ∈ row) A)
    dsimp [a]
    omega
  have hb : b ≤ 3 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q => q ∈ row) B)
    dsimp [b]
    omega
  have hc : c ≤ 3 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q => q ∈ row) C)
    dsimp [c]
    omega
  have hpMax : p ≤ 6 := by
    have h := Finset.card_le_card (Finset.filter_subset (fun q => q ∈ row) D)
    dsimp [p]
    omega
  have hSum : p + a + b + c = 10 :=
    real_residual_row_D_A_B_C_occupancies_sum_ten
      free A B C D row hPart hAB hAC hBC hAD hBD hCD hTen
  have hpMin : 1 ≤ p := by omega
  have hCapacity : p * (a*b + a*c + b*c) ≤
      shared4ResidualCapacity p :=
    shared4_one_row_capacity_exact_of_nat p a b c
      hpMin hpMax ha hb hc hSum
  have hExact : (genuineCrossDemandsCoveredByRow A B C D row).card =
      p * (a*b + a*c + b*c) := by
    exact genuine_cross_demands_covered_by_row_exact_formula
      A B C D row hAB hAC hBC
  calc
    (genuineCrossDemandsCoveredByRow A B C D row).card =
      p * (a*b + a*c + b*c) := hExact
    _ ≤ shared4ResidualCapacity p := hCapacity

-- C17ActualThreeRowsCapacity144
theorem actual_three_ten_free_rows_total_capacity_le_144
    (free A B C D : Finset Point) (R : Finset Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hThree : R.card = 3)
    (hTen : ∀ b ∈ R, (free.filter (fun z => z ∈ b)).card = 10) :
    (∑ b ∈ R,
      (genuineCrossDemandsCoveredByRow A B C D b).card) ≤ 144 := by
  classical
  apply three_rows_each_at_most_48_sum_at_most_144
    R (fun b => (genuineCrossDemandsCoveredByRow A B C D b).card)
    hThree
  intro b hb
  have hTable := real_residual_ten_row_cross_demand_capacity_le_table
    free A B C D b hPart
    hA hB hC hD hAB hAC hBC hAD hBD hCD (hTen b hb)
  have hpBound : (D.filter (fun z => z ∈ b)).card < 7 := by
    have hSub : D.filter (fun z => z ∈ b) ⊆ D :=
      Finset.filter_subset _ _
    have hCard := Finset.card_le_card hSub
    omega
  have hMax := shared4_one_row_capacity_at_most_48
    (⟨(D.filter (fun z => z ∈ b)).card, hpBound⟩ : Fin 7)
  have hMaxNat :
      shared4ResidualCapacity
        (D.filter (fun z => z ∈ b)).card ≤ 48 := by
    simpa only [Fin.val_mk] using hMax
  exact hTable.trans hMaxNat

-- C17OriginalDegree8RealFourRowsCoverCrossDemands
theorem original_degree8_shared4_forces_four_real_ten_rows_cover_cross_demands
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      (originalXOnlyRows blocks x y).card = 4 ∧
      (∀ b ∈ originalXOnlyRows blocks x y,
        ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 10) ∧
      (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) ∧
      (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) ∧
      (∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
        ∃ b ∈ originalXOnlyRows blocks x y,
          p ∈ b ∧ q ∈ b ∧ r ∈ b) := by
  classical
  obtain ⟨rows, hRows, d, s, t, u, A, B, C, D,
    hsCard, htCard, huCard, hst, hsu, htu,
    hds, hdt, hdu, hTriangle,
    hAdef, hBdef, hCdef, hDdef,
    hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull⟩ :=
    original_shared4_genuine_3336_mask_partition_with_avoids
      blocks hc x y hxy hFour
  let free : Finset Point := originalShared4Free x y

  have hsCount : shared4MaskCount free rows s = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = s)).card = 3
    rw [← hAdef]
    exact hAcard
  have htCount : shared4MaskCount free rows t = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = t)).card = 3
    rw [← hBdef]
    exact hBcard
  have huCount : shared4MaskCount free rows u = 3 := by
    change (free.filter (fun p => shared4OmittedMask rows p = u)).card = 3
    rw [← hCdef]
    exact hCcard

  obtain ⟨hInj, hSurj⟩ :=
    original_shared4_realized_triangle_rows_are_bijective
      blocks x y hFour free rows hRows
      s t u d hsCard htCard huCard
      hst hsu htu hds hdt hdu hTriangle
      hsCount htCount huCount

  have hSix (i : Fin 4) :
      (free.filter (fun p => p ∉ rows i)).card = 6 :=
    original_shared4_indexed_six_omissions
      blocks hc x y hxy hFour rows hRows i
  have hDsingle : ∀ p ∈ D,
      shared4OmittedMask rows p = {d} := by
    have h := shared4_triangle_D_points_omit_only_distinguished_row
      free rows s t u d hsCount htCount huCount
      hst hsu htu hds hdt hdu hSix hTriangle
    rw [hDdef]
    exact h

  have hAmask : ∀ p ∈ A, shared4OmittedMask rows p = s := by
    intro p hp
    rw [hAdef] at hp
    exact (Finset.mem_filter.mp hp).2
  have hBmask : ∀ p ∈ B, shared4OmittedMask rows p = t := by
    intro p hp
    rw [hBdef] at hp
    exact (Finset.mem_filter.mp hp).2
  have hCmask : ∀ p ∈ C, shared4OmittedMask rows p = u := by
    intro p hp
    rw [hCdef] at hp
    exact (Finset.mem_filter.mp hp).2

  have hFreeA : ∀ p ∈ A, p ∈ free := by
    intro p hp
    rw [hAdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeB : ∀ p ∈ B, p ∈ free := by
    intro p hp
    rw [hBdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeC : ∀ p ∈ C, p ∈ free := by
    intro p hp
    rw [hCdef] at hp
    exact (Finset.mem_filter.mp hp).1
  have hFreeD : ∀ p ∈ D, p ∈ free := by
    intro p hp
    rw [hDdef] at hp
    exact (Finset.mem_filter.mp hp).1

  have hDifferent (S T : Finset Point)
      (hDisj : Disjoint S T) (p q : Point)
      (hp : p ∈ S) (hq : q ∈ T) : p ≠ q := by
    intro heq
    subst q
    exact (Finset.disjoint_left.mp hDisj) hp hq

  have hOnlyFour :=
    original_degree8_codegree4_has_exactly_four_x_only_rows
      blocks x y hDegree hFour
  have hTen :
      ∀ b ∈ originalXOnlyRows blocks x y,
        ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 10 := by
    intro b hb
    exact original_x_only_row_has_ten_free_points
      blocks hc x y b hb

  refine ⟨A, B, C, D, hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull, hOnlyFour,
    hTen, ?_, ?_, ?_⟩
  · intro p hpD q hqA r hrB
    have hpq : p ≠ q :=
      (hDifferent A D hAD q p hqA hpD).symm
    have hpr : p ≠ r :=
      (hDifferent B D hBD r p hrB hpD).symm
    have hqr : q ≠ r := hDifferent A B hAB q r hqA hrB
    exact original_D_AB_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeA q hqA) (hFreeB r hrB)
      hpq hpr hqr (hDsingle p hpD)
      (hAmask q hqA) (hBmask r hrB)
  · intro p hpD q hqA r hrC
    have hpq : p ≠ q :=
      (hDifferent A D hAD q p hqA hpD).symm
    have hpr : p ≠ r :=
      (hDifferent C D hCD r p hrC hpD).symm
    have hqr : q ≠ r := hDifferent A C hAC q r hqA hrC
    exact original_D_AC_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeA q hqA) (hFreeC r hrC)
      hpq hpr hqr (hDsingle p hpD)
      (hAmask q hqA) (hCmask r hrC)
  · intro p hpD q hqB r hrC
    have hpq : p ≠ q :=
      (hDifferent B D hBD q p hqB hpD).symm
    have hpr : p ≠ r :=
      (hDifferent C D hCD r p hrC hpD).symm
    have hqr : q ≠ r := hDifferent B C hBC q r hqB hrC
    exact original_D_BC_triple_must_use_x_only_block
      blocks hc x y hxy rows hSurj s t u d hTriangle
      p q r (hFreeD p hpD) (hFreeB q hqB) (hFreeC r hrC)
      hpq hpr hqr (hDsingle p hpD)
      (hBmask q hqB) (hCmask r hrC)

-- C17OriginalDegree8IndexedXOnlyRows
theorem original_degree8_shared4_has_genuine_indexed_x_only_rows
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hShared : (originalShared4Rows blocks x y).card = 4) :
    ∃ indexed : Fin 4 → Block,
      Function.Injective indexed ∧
      (∀ i : Fin 4, indexed i ∈ originalXOnlyRows blocks x y) ∧
      (∀ b ∈ originalXOnlyRows blocks x y,
        ∃ i : Fin 4, indexed i = b) ∧
      (∀ i : Fin 4,
        ((originalShared4Free x y).filter
          (fun p => p ∈ indexed i)).card = 10) := by
  classical
  let R : Finset Block := originalXOnlyRows blocks x y
  have hCard : R.card = 4 :=
    original_degree8_codegree4_has_exactly_four_x_only_rows
      blocks x y hDegree hShared
  have hTypeCard : Fintype.card (↥R) = 4 := by
    simpa using hCard
  let e : Fin 4 ≃ ↥R :=
    (Fintype.equivFinOfCardEq hTypeCard).symm
  let indexed : Fin 4 → Block := fun i => (e i).val
  refine ⟨indexed, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    exact hij
  · intro i
    exact (e i).property
  · intro b hb
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro i
    exact original_x_only_row_has_ten_free_points
      blocks hc x y (indexed i) (e i).property

-- C17OriginalDegree8IndexedCrossDemandBridge
theorem original_degree8_shared4_forces_indexed_four_rows_cover_cross_demands
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hShared : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      ∃ rows : Fin 4 → Block,
        Function.Injective rows ∧
        (∀ i : Fin 4, rows i ∈ originalXOnlyRows blocks x y) ∧
        (∀ i : Fin 4,
          ((originalShared4Free x y).filter
            (fun p => p ∈ rows i)).card = 10) ∧
        (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
          ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) ∧
        (∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
          ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) ∧
        (∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
          ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) := by
  classical
  obtain ⟨A, B, C, D,
    hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull,
    _hFourX, _hFreeTen, hABDemand, hACDemand, hBCDemand⟩ :=
    original_degree8_shared4_forces_four_real_ten_rows_cover_cross_demands
      blocks hc x y hxy hDegree hShared
  obtain ⟨rows, hInjective, hRows, hSurj, hTen⟩ :=
    original_degree8_shared4_has_genuine_indexed_x_only_rows
      blocks hc x y hDegree hShared
  refine ⟨A, B, C, D,
    hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull,
    rows, hInjective, hRows, hTen, ?_, ?_, ?_⟩
  · intro p hp q hq r hr
    obtain ⟨b, hb, hpB, hqB, hrB⟩ :=
      hABDemand p hp q hq r hr
    obtain ⟨i, hi⟩ := hSurj b hb
    exact ⟨i, by simpa [hi] using hpB,
      by simpa [hi] using hqB,
      by simpa [hi] using hrB⟩
  · intro p hp q hq r hr
    obtain ⟨b, hb, hpB, hqB, hrB⟩ :=
      hACDemand p hp q hq r hr
    obtain ⟨i, hi⟩ := hSurj b hb
    exact ⟨i, by simpa [hi] using hpB,
      by simpa [hi] using hqB,
      by simpa [hi] using hrB⟩
  · intro p hp q hq r hr
    obtain ⟨b, hb, hpB, hqB, hrB⟩ :=
      hBCDemand p hp q hq r hr
    obtain ⟨i, hi⟩ := hSurj b hb
    exact ⟨i, by simpa [hi] using hpB,
      by simpa [hi] using hqB,
      by simpa [hi] using hrB⟩

-- C17OriginalIndexedRowsCoverFull162DemandFamily
theorem indexed_cross_group_triples_cover_every_real_demand
    (A B C D : Finset Point) (rows : Fin 4 → Block)
    (hAB : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)
    (hAC : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)
    (hBC : ∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i) :
    ∀ t ∈ shared4RealCrossDemands A B C D,
      ∃ i : Fin 4,
        t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i := by
  classical
  intro t ht
  rcases t with ⟨p, q, r⟩
  have hInfo :
      p ∈ D ∧
        (((q ∈ A ∧ r ∈ B) ∨ (q ∈ A ∧ r ∈ C)) ∨
          (q ∈ B ∧ r ∈ C)) := by
    simpa only [shared4RealCrossDemands, shared4RealCrossPairs,
      Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_union] using ht
  obtain ⟨hp, hPair⟩ := hInfo
  rcases hPair with (hPairAB | hPairAC) | hPairBC
  · exact hAB p hp q hPairAB.1 r hPairAB.2
  · exact hAC p hp q hPairAC.1 r hPairAC.2
  · exact hBC p hp q hPairBC.1 r hPairBC.2

theorem original_degree8_shared4_forces_all_real_162_demands_indexed
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      ∃ rows : Fin 4 → Block,
        Function.Injective rows ∧
        (∀ i : Fin 4,
          ((originalShared4Free x y).filter
            (fun p => p ∈ rows i)).card = 10) ∧
        (∀ t ∈ shared4RealCrossDemands A B C D,
          ∃ i : Fin 4,
            t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i) := by
  classical
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hAC, hBC,
    hAD, hBD, hCD, hPart, rows, hInj, _hRows, hTen,
    hCovAB, hCovAC, hCovBC⟩ :=
    original_degree8_shared4_forces_indexed_four_rows_cover_cross_demands
      blocks hc x y hxy hDegree hFour
  exact ⟨A, B, C, D, hA, hB, hC, hD, hAB, hAC, hBC,
    hAD, hBD, hCD, hPart, rows, hInj, hTen,
    indexed_cross_group_triples_cover_every_real_demand
      A B C D rows hCovAB hCovAC hCovBC⟩

-- C17UnindexedThreeGroupTriplesToDemandSet
theorem real_unindexed_three_group_triples_cover_every_demand
    (A B C D : Finset Point) (R : Finset Block)
    (hAB : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ b ∈ R, p ∈ b ∧ q ∈ b ∧ r ∈ b)
    (hAC : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ b ∈ R, p ∈ b ∧ q ∈ b ∧ r ∈ b)
    (hBC : ∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
      ∃ b ∈ R, p ∈ b ∧ q ∈ b ∧ r ∈ b) :
    ∀ t ∈ shared4RealCrossDemands A B C D,
      ∃ b ∈ R, t.1 ∈ b ∧ t.2.1 ∈ b ∧ t.2.2 ∈ b := by
  classical
  intro t ht
  rcases t with ⟨p, q, r⟩
  have hInfo : p ∈ D ∧
      (((q ∈ A ∧ r ∈ B) ∨ (q ∈ A ∧ r ∈ C)) ∨
        (q ∈ B ∧ r ∈ C)) := by
    simpa only [shared4RealCrossDemands, shared4RealCrossPairs,
      Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_union] using ht
  obtain ⟨hp, hPair⟩ := hInfo
  rcases hPair with (hABcase | hACcase) | hBCcase
  · exact hAB p hp q hABcase.1 r hABcase.2
  · exact hAC p hp q hACcase.1 r hACcase.2
  · exact hBC p hp q hBCcase.1 r hBCcase.2

-- C17Genuine162CoverageForcesSumCapacity
theorem genuine_162_cross_demand_coverage_forces_sum_capacity_ge_162
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (rows : ι → Finset Point)
    (A B C D : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hCover : ∀ t ∈ shared4RealCrossDemands A B C D,
      ∃ i ∈ I,
        t.1 ∈ rows i ∧
        t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i) :
    162 ≤ ∑ i ∈ I,
      (genuineCrossDemandsCoveredByRow A B C D (rows i)).card := by
  classical
  let F : ι → Finset (Point × (Point × Point)) :=
    fun i => genuineCrossDemandsCoveredByRow A B C D (rows i)
  have hSubset :
      shared4RealCrossDemands A B C D ⊆ I.biUnion F := by
    intro t ht
    obtain ⟨i, hiI, hp, hq, hr⟩ := hCover t ht
    apply Finset.mem_biUnion.mpr
    exact ⟨i, hiI, Finset.mem_filter.mpr
      ⟨ht, hp, hq, hr⟩⟩
  have hCard : (shared4RealCrossDemands A B C D).card = 162 :=
    shared4_real_cross_demands_have_exactly_162
      A B C D hA hB hC hD hAB hAC hBC
  calc
    162 = (shared4RealCrossDemands A B C D).card := hCard.symm
    _ ≤ (I.biUnion F).card := Finset.card_le_card hSubset
    _ ≤ ∑ i ∈ I, (F i).card := Finset.card_biUnion_le

-- C17OriginalDegree7Shared4Impossible
theorem original_degree7_shared4_impossible
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hSeven : (blocks.filter (fun b => x ∈ b)).card = 7)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    False := by
  classical
  obtain ⟨A, B, C, D, hA, hB, hC, hD,
    hAB, hAC, hBC, hAD, hBD, hCD,
    hPart, hThree, hTen, hCovAB, hCovAC, hCovBC⟩ :=
    original_degree7_shared4_forces_three_real_ten_rows_cover_cross_demands
      blocks hc x y hxy hSeven hFour
  let R : Finset Block := originalXOnlyRows blocks x y
  have hCover :=
    real_unindexed_three_group_triples_cover_every_demand
      A B C D R hCovAB hCovAC hCovBC
  have hLower :
      162 ≤ ∑ b ∈ R,
        (genuineCrossDemandsCoveredByRow A B C D b).card :=
    genuine_162_cross_demand_coverage_forces_sum_capacity_ge_162
      R (fun b : Block => b) A B C D
      hA hB hC hD hAB hAC hBC hCover
  have hUpper :=
    actual_three_ten_free_rows_total_capacity_le_144
      (originalShared4Free x y) A B C D R
      hA hB hC hD hAB hAC hBC hAD hBD hCD
      hPart hThree hTen
  omega

-- C17OriginalPairCodegreeFour
theorem original_cover_pair_codegree_at_least_four
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y) :
    4 ≤ (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card := by
  classical
  let free : Finset Point := ((Finset.univ : Finset Point).erase x).erase y
  let rows : Finset Block := blocks.filter (fun b => x ∈ b ∧ y ∈ b)
  have hyIn : y ∈ ((Finset.univ : Finset Point).erase x) :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hFree : free.card = 15 := by
    have hxErase : ((Finset.univ : Finset Point).erase x).card + 1 =
        (Finset.univ : Finset Point).card :=
      Finset.card_erase_add_one (Finset.mem_univ x)
    have hyErase : free.card + 1 =
        ((Finset.univ : Finset Point).erase x).card :=
      Finset.card_erase_add_one hyIn
    have hAll : (Finset.univ : Finset Point).card = 17 := by simp
    omega
  have hRows :
      ∀ b ∈ rows, (free.filter (fun p => p ∈ b)).card ≤ 9 := by
    intro b hb
    obtain ⟨hbBlocks, ⟨hxb, hyb⟩⟩ :
        b ∈ blocks ∧ (x ∈ b ∧ y ∈ b) :=
      Finset.mem_filter.mp hb
    have hFreeSub : (free.filter (fun p => p ∈ b)) ⊆ (b.erase x).erase y := by
      intro p hp
      obtain ⟨hpFree, hpb⟩ := Finset.mem_filter.mp hp
      have hpNotY : p ≠ y := (Finset.mem_erase.mp hpFree).1
      have hpNotX : p ≠ x :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hpFree).2).1
      exact Finset.mem_erase.mpr
        ⟨hpNotY, Finset.mem_erase.mpr ⟨hpNotX, hpb⟩⟩
    have hCardSub : (free.filter (fun p => p ∈ b)).card ≤
        ((b.erase x).erase y).card := Finset.card_le_card hFreeSub
    have hyAfterX : y ∈ b.erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, hyb⟩
    have hEraseX : (b.erase x).card + 1 = b.card :=
      Finset.card_erase_add_one hxb
    have hEraseY : ((b.erase x).erase y).card + 1 = (b.erase x).card :=
      Finset.card_erase_add_one hyAfterX
    have hSize : b.card = 11 := hCover.1 b hbBlocks
    omega
  have hPairs : ∀ u ∈ free, ∀ v ∈ free, u ≠ v →
      ∃ b ∈ rows, u ∈ b ∧ v ∈ b := by
    intro u hu v hv huv
    have huNotY : u ≠ y := (Finset.mem_erase.mp hu).1
    have huNotX : u ≠ x :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hvNotY : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvNotX : v ≠ x :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hYU : y ≠ u := by
      intro h
      exact huNotY h.symm
    have hYV : y ≠ v := by
      intro h
      exact hvNotY h.symm
    have hXU : x ≠ u := by
      intro h
      exact huNotX h.symm
    have hXV : x ≠ v := by
      intro h
      exact hvNotX h.symm
    have hNoX : x ∉ ({y, u, v} : Finset Point) := by
      simp [hxy, hXU, hXV]
    have hNoY : y ∉ ({u, v} : Finset Point) := by
      simp [hYU, hYV]
    have hNoU : u ∉ ({v} : Finset Point) := by
      simp [huv]
    have hQuad : ({x, y, u, v} : Finset Point).card = 4 := by
      rw [Finset.card_insert_of_notMem hNoX,
          Finset.card_insert_of_notMem hNoY,
          Finset.card_insert_of_notMem hNoU]
      simp
    obtain ⟨b, hb, hSub⟩ := hCover.2 {x, y, u, v} hQuad
    have hxIn : x ∈ b := hSub (by simp)
    have hyInB : y ∈ b := hSub (by simp)
    have huIn : u ∈ b := hSub (by simp)
    have hvIn : v ∈ b := hSub (by simp)
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨hxIn, hyInB⟩⟩,
      huIn, hvIn⟩
  have hFour : 4 ≤ rows.card :=
    abstract_pair_cover_needs_four free rows
      (fun b p => p ∈ b) hFree hRows hPairs
  exact hFour

-- C17OriginalCodegreeSum
theorem original_codegree_sum_ten_times_degree
    (blocks : Finset Block)
    (hSizes : ∀ b ∈ blocks, b.card = 11)
    (x : Point) :
    (∑ y ∈ ((Finset.univ : Finset Point).erase x),
        (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
      10 * (blocks.filter (fun b => x ∈ b)).card := by
  classical
  let withX : Finset Block := blocks.filter (fun b => x ∈ b)
  let other : Finset Point := (Finset.univ : Finset Point).erase x
  have hCodegree (y : Point) :
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card =
        withX.sum (fun b => if y ∈ b then (1 : ℕ) else 0) := by
    have hBoth : withX.filter (fun b => y ∈ b) =
        blocks.filter (fun b => x ∈ b ∧ y ∈ b) := by
      ext b
      simp [withX, and_assoc]
    rw [←hBoth]
    exact (Finset.sum_boole (R := ℕ) (fun b : Block => y ∈ b) withX).symm
  change (∑ y ∈ other,
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
    10 * withX.card
  calc
    (∑ y ∈ other, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
        other.sum (fun y => withX.sum (fun b => if y ∈ b then (1 : ℕ) else 0)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact hCodegree y
    _ = withX.sum (fun b => other.sum (fun y => if y ∈ b then (1 : ℕ) else 0)) := by
          rw [Finset.sum_comm]
    _ = withX.sum (fun _ => (10 : ℕ)) := by
          apply Finset.sum_congr rfl
          intro b hb
          have hxb : x ∈ b := (Finset.mem_filter.mp hb).2
          have hb0 : b ∈ blocks := (Finset.mem_filter.mp hb).1
          have hFilter : other.filter (fun y => y ∈ b) = b.erase x := by
            ext y
            simp [other, and_comm]
          have hCount : other.sum (fun y => if y ∈ b then (1 : ℕ) else 0) =
              (b.erase x).card := by
            simpa [hFilter] using
              (Finset.sum_boole (R := ℕ) (fun y : Point => y ∈ b) other)
          have hErase : (b.erase x).card + 1 = b.card :=
            Finset.card_erase_add_one hxb
          have hSize : b.card = 11 := hSizes b hb0
          omega
    _ = 10 * withX.card := by simp [mul_comm]

-- C17OriginalDegree7FromCodegree4
theorem original_cover_all_point_degrees_at_least_seven
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x : Point) :
    7 ≤ (blocks.filter (fun b => x ∈ b)).card := by
  classical
  let others : Finset Point := (Finset.univ : Finset Point).erase x
  have hCard : others.card = 16 := by
    have hErase : others.card + 1 =
        (Finset.univ : Finset Point).card :=
      Finset.card_erase_add_one (Finset.mem_univ x)
    have hUniv : (Finset.univ : Finset Point).card = 17 := by simp
    omega
  have hSum :
      (∑ y ∈ others, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
        10 * (blocks.filter (fun b => x ∈ b)).card :=
    original_codegree_sum_ten_times_degree blocks hCover.1 x
  have hLow :
      (∑ _ ∈ others, (4 : ℕ)) ≤
        (∑ y ∈ others, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) := by
    apply Finset.sum_le_sum
    intro y hy
    have hDiff : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    exact original_cover_pair_codegree_at_least_four blocks hCover x y hDiff
  have hFourSum : (∑ _ ∈ others, (4 : ℕ)) = 64 := by
    simp [hCard]
  omega

theorem original_cover_degree_seven_has_pair_codegree_four
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x : Point)
    (hSeven : (blocks.filter (fun b => x ∈ b)).card = 7) :
    ∃ y : Point, x ≠ y ∧
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4 := by
  classical
  let others : Finset Point := (Finset.univ : Finset Point).erase x
  have hCard : others.card = 16 := by
    have hErase : others.card + 1 =
        (Finset.univ : Finset Point).card :=
      Finset.card_erase_add_one (Finset.mem_univ x)
    have hUniv : (Finset.univ : Finset Point).card = 17 := by simp
    omega
  have hSum :
      (∑ y ∈ others, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
        70 := by
    have h := original_codegree_sum_ten_times_degree blocks hCover.1 x
    change (∑ y ∈ others, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) =
      10 * (blocks.filter (fun b => x ∈ b)).card at h
    rw [hSeven] at h
    norm_num at h
    exact h
  by_contra hNone
  have hFive : ∀ y ∈ others,
      5 ≤ (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card := by
    intro y hy
    have hDiff : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hFour : 4 ≤ (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card :=
      original_cover_pair_codegree_at_least_four blocks hCover x y hDiff
    have hNotFour :
        (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card ≠ 4 := by
      intro heq
      exact hNone ⟨y, hDiff, heq⟩
    omega
  have hLow :
      (∑ _ ∈ others, (5 : ℕ)) ≤
        (∑ y ∈ others, (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card) := by
    apply Finset.sum_le_sum
    intro y hy
    exact hFive y hy
  have hFiveSum : (∑ _ ∈ others, (5 : ℕ)) = 80 := by
    simp [hCard]
  omega

-- C17OriginalAllPointDegreeAtLeastEight
theorem original_cover_degree_seven_impossible
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x : Point)
    (hSeven : (blocks.filter (fun b => x ∈ b)).card = 7) :
    False := by
  obtain ⟨y, hxy, hShared⟩ :=
    original_cover_degree_seven_has_pair_codegree_four
      blocks hc x hSeven
  have hFour : (originalShared4Rows blocks x y).card = 4 := by
    simpa [originalShared4Rows] using hShared
  exact original_degree7_shared4_impossible
    blocks hc x y hxy hSeven hFour

theorem original_cover_every_point_degree_at_least_eight
    (blocks : Finset Block) (hc : ValidCover blocks) :
    ∀ x : Point, 8 ≤ (blocks.filter (fun b => x ∈ b)).card := by
  intro x
  have hSeven :=
    original_cover_all_point_degrees_at_least_seven blocks hc x
  by_contra hn
  have hEq : (blocks.filter (fun b => x ∈ b)).card = 7 := by
    omega
  exact original_cover_degree_seven_impossible blocks hc x hEq

-- C17OriginalDegree8CapacitySumNecessity
theorem original_degree8_shared4_forces_capacity_sum_ge_162
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      ∃ rows : Fin 4 → Block,
        Function.Injective rows ∧
        (∀ i : Fin 4,
          ((originalShared4Free x y).filter
            (fun p => p ∈ rows i)).card = 10) ∧
        (∀ t ∈ shared4RealCrossDemands A B C D,
          ∃ i : Fin 4,
            t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i) ∧
        162 ≤ ∑ i : Fin 4,
          shared4ResidualCapacity
            (D.filter (fun p => p ∈ rows i)).card := by
  classical
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hAC, hBC,
    hAD, hBD, hCD, hPart, rows, hInj, hTen, hCover⟩ :=
    original_degree8_shared4_forces_all_real_162_demands_indexed
      blocks hc x y hxy hDegree hFour
  have hCoverage :
      162 ≤ ∑ i : Fin 4,
        (genuineCrossDemandsCoveredByRow A B C D (rows i)).card := by
    apply genuine_162_cross_demand_coverage_forces_sum_capacity_ge_162
      (Finset.univ : Finset (Fin 4)) rows A B C D
      hA hB hC hD hAB hAC hBC
    intro t ht
    obtain ⟨i, hp, hq, hr⟩ := hCover t ht
    exact ⟨i, Finset.mem_univ i, hp, hq, hr⟩
  have hEach :
      ∀ i : Fin 4,
        (genuineCrossDemandsCoveredByRow A B C D (rows i)).card ≤
        shared4ResidualCapacity
          (D.filter (fun p => p ∈ rows i)).card := by
    intro i
    exact real_residual_ten_row_cross_demand_capacity_le_table
      (originalShared4Free x y) A B C D (rows i)
      hPart hA hB hC hD hAB hAC hBC hAD hBD hCD (hTen i)
  have hTotal :
      (∑ i : Fin 4,
        (genuineCrossDemandsCoveredByRow A B C D (rows i)).card) ≤
      ∑ i : Fin 4,
        shared4ResidualCapacity
          (D.filter (fun p => p ∈ rows i)).card := by
    apply Finset.sum_le_sum
    intro i _
    exact hEach i
  refine ⟨A, B, C, D,
    hA, hB, hC, hD, hAB, hAC, hBC, hAD, hBD, hCD, hPart,
    rows, hInj, hTen, hCover, ?_⟩
  exact hCoverage.trans hTotal

-- C17RealFull162DemandToABCCrossTriples
theorem real_all_162_demands_implies_AB_AC_BC_cover
    (A B C D : Finset Point) (rows : Fin 4 → Block)
    (hCover : ∀ t ∈ shared4RealCrossDemands A B C D,
      ∃ i : Fin 4,
        t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i) :
    (∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i) ∧
    (∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i) ∧
    (∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inl (Or.inl ⟨hu, hv⟩)⟩
    exact hCover _ ht
  · intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inl (Or.inr ⟨hu, hv⟩)⟩
    exact hCover _ ht
  · intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inr ⟨hu, hv⟩⟩
    exact hCover _ ht

-- C17Shared4RealDPointSupportGeometry
def shared4RealResidualSupport (rows : Fin 4 → Block)
    (delta : Point) : Finset (Fin 4) :=
  (Finset.univ : Finset (Fin 4)).filter (fun i => delta ∈ rows i)

theorem shared4_real_D_support_nonempty
    (A B D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hABCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)
    (delta : Point) (hd : delta ∈ D) :
    (shared4RealResidualSupport rows delta).Nonempty := by
  classical
  have hAPos : 0 < A.card := by omega
  have hBPos : 0 < B.card := by omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hAPos
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hBPos
  obtain ⟨i, hi, _, _⟩ := hABCover delta hd q hq r hr
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem shared4_real_singleton_D_support_forces_all_ABC
    (A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hABCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ j : Fin 4, p ∈ rows j ∧ q ∈ rows j ∧ r ∈ rows j)
    (hACCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ j : Fin 4, p ∈ rows j ∧ q ∈ rows j ∧ r ∈ rows j)
    (delta : Point) (hd : delta ∈ D) (i : Fin 4)
    (hUnique : ∀ j : Fin 4, delta ∈ rows j → j = i) :
    A ⊆ rows i ∧ B ⊆ rows i ∧ C ⊆ rows i := by
  classical
  have hAPos : 0 < A.card := by omega
  have hBPos : 0 < B.card := by omega
  obtain ⟨q0, hq0⟩ := Finset.card_pos.mp hAPos
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp hBPos
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hdj, hqj, _⟩ :=
      hABCover delta hd q hq r0 hr0
    simpa [hUnique j hdj] using hqj
  · intro r hr
    obtain ⟨j, hdj, _, hrj⟩ :=
      hABCover delta hd q0 hq0 r hr
    simpa [hUnique j hdj] using hrj
  · intro r hr
    obtain ⟨j, hdj, _, hrj⟩ :=
      hACCover delta hd q0 hq0 r hr
    simpa [hUnique j hdj] using hrj

-- C17RealSingletonDSupportRowOccupancyOne
theorem real_singleton_D_support_forces_row_D_occupancy_one
    (A B C D free : Finset Point)
    (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hAB : Disjoint A B)
    (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D)
    (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPartition : (((A ∪ B) ∪ C) ∪ D) = free)
    (hRowTen : ∀ i : Fin 4,
       (free.filter (fun p => p ∈ rows i)).card = 10)
    (hABCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)
    (hACCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ i : Fin 4, p ∈ rows i ∧ q ∈ rows i ∧ r ∈ rows i)
    (delta : Point) (hd : delta ∈ D) (i : Fin 4)
    (hUnique : ∀ j : Fin 4, delta ∈ rows j → j = i) :
    (D.filter (fun p => p ∈ rows i)).card = 1 := by
  classical
  let ABC : Finset Point := ((A ∪ B) ∪ C)
  obtain ⟨hSubA, hSubB, hSubC⟩ :=
    shared4_real_singleton_D_support_forces_all_ABC
      A B C D rows hA hB hABCover hACCover
      delta hd i hUnique
  have hABCSub : ABC ⊆ rows i := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · exact hSubA hpA
      · exact hSubB hpB
    · exact hSubC hpC
  have hABCfiltered : (ABC.filter (fun p => p ∈ rows i)) = ABC := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hp
      exact ⟨hp, hABCSub hp⟩
  have hABCD : Disjoint ABC D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpD
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · exact (Finset.disjoint_left.mp hAD) hpA hpD
      · exact (Finset.disjoint_left.mp hBD) hpB hpD
    · exact (Finset.disjoint_left.mp hCD) hpC hpD
  have hNine : ABC.card = 9 :=
    real_ABC_three_groups_total_nine A B C
      hA hB hC hAB hAC hBC
  have hTenEq := real_residual_row_ABC_plus_D_occupancy_eq_ten
    free ABC D (rows i) hPartition hABCD (hRowTen i)
  rw [hABCfiltered, hNine] at hTenEq
  omega

-- C17RealABCGenericTwoRowsOmissionsLeThree
theorem real_ABC_two_rows_cross_pair_missing_sum_le_three
    {α : Type*} [DecidableEq α]
    (ABC : Finset α) (grp : α → ℕ)
    (hOther : ∀ u ∈ ABC,
      ∃ v ∈ ABC, grp u ≠ grp v)
    (hClassThree : ∀ u ∈ ABC,
      (ABC.filter (fun v => grp v = grp u)).card = 3)
    (r s : Finset α)
    (hr : (ABC \ r).Nonempty)
    (hs : (ABC \ s).Nonempty)
    (hCover : ∀ u ∈ ABC, ∀ v ∈ ABC,
      grp u ≠ grp v →
      (u ∈ r ∧ v ∈ r) ∨ (u ∈ s ∧ v ∈ s)) :
    (ABC \ r).card + (ABC \ s).card ≤ 3 := by
  classical
  let X : Finset α := ABC \ r
  let Y : Finset α := ABC \ s
  obtain ⟨x, hx⟩ : X.Nonempty := hr
  obtain ⟨y, hy⟩ : Y.Nonempty := hs
  have hxABC : x ∈ ABC := (Finset.mem_sdiff.mp hx).1
  have hyABC : y ∈ ABC := (Finset.mem_sdiff.mp hy).1
  have hSame : ∀ a ∈ X, ∀ b ∈ Y, grp a = grp b := by
    intro a ha b hb
    by_contra hab
    have haABC : a ∈ ABC := (Finset.mem_sdiff.mp ha).1
    have hbABC : b ∈ ABC := (Finset.mem_sdiff.mp hb).1
    rcases hCover a haABC b hbABC hab with hR | hS
    · exact (Finset.mem_sdiff.mp ha).2 hR.1
    · exact (Finset.mem_sdiff.mp hb).2 hS.2
  have hDisjoint : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨v, hvABC, hvOther⟩ :=
      hOther a (Finset.mem_sdiff.mp ha).1
    rcases hCover a (Finset.mem_sdiff.mp ha).1 v hvABC hvOther with hR | hS
    · exact (Finset.mem_sdiff.mp ha).2 hR.1
    · exact (Finset.mem_sdiff.mp hb).2 hS.1
  have hXY : grp x = grp y := hSame x hx y hy
  have hSub :
      X ∪ Y ⊆ ABC.filter (fun v => grp v = grp x) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzX | hzY
    · have hZX : grp z = grp x :=
        (hSame z hzX y hy).trans hXY.symm
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hzX).1, hZX⟩
    · have hZX : grp z = grp x :=
        (hSame x hx z hzY).symm
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hzY).1, hZX⟩
  have hBound : (X ∪ Y).card ≤ 3 := by
    have hCard := Finset.card_le_card hSub
    rw [hClassThree x hxABC] at hCard
    exact hCard
  have hCardXY : (X ∪ Y).card = X.card + Y.card :=
    Finset.card_union_of_disjoint hDisjoint
  change (ABC \ r).card + (ABC \ s).card ≤ 3
  calc
    (ABC \ r).card + (ABC \ s).card = X.card + Y.card := rfl
    _ = (X ∪ Y).card := hCardXY.symm
    _ ≤ 3 := hBound

-- C17RealTwoDSupportRowsOccupancyLeFive
theorem real_two_D_support_rows_force_occupancy_sum_le_five
    (free ABC D : Finset Point) (grp : Point → ℕ)
    (rows : Fin 4 → Block)
    (hPart : ABC ∪ D = free)
    (hDisj : Disjoint ABC D)
    (hNine : ABC.card = 9)
    (hOther : ∀ u ∈ ABC, ∃ v ∈ ABC, grp u ≠ grp v)
    (hClass : ∀ u ∈ ABC,
      (ABC.filter (fun v => grp v = grp u)).card = 3)
    (hTen : ∀ k : Fin 4,
      (free.filter (fun p => p ∈ rows k)).card = 10)
    (delta : Point) (hd : delta ∈ D) (i j : Fin 4)
    (hij : i ≠ j)
    (hSupp : shared4RealResidualSupport rows delta = {i,j})
    (hiAtLeastTwo : 2 ≤ (D.filter (fun p => p ∈ rows i)).card)
    (hjAtLeastTwo : 2 ≤ (D.filter (fun p => p ∈ rows j)).card)
    (hCross : ∀ u ∈ ABC, ∀ v ∈ ABC, grp u ≠ grp v →
      ∃ k : Fin 4, delta ∈ rows k ∧ u ∈ rows k ∧ v ∈ rows k) :
    (D.filter (fun p => p ∈ rows i)).card +
      (D.filter (fun p => p ∈ rows j)).card ≤ 5 := by
  classical
  have hRow (k : Fin 4) :
      (ABC.filter (fun p => p ∈ rows k)).card +
        (D.filter (fun p => p ∈ rows k)).card = 10 :=
    real_residual_row_ABC_plus_D_occupancy_eq_ten
      free ABC D (rows k) hPart hDisj (hTen k)
  have hComp (k : Fin 4) :
      (ABC \ rows k).card +
        (ABC.filter (fun p => p ∈ rows k)).card = 9 := by
    have hc := Finset.card_sdiff_add_card_inter ABC (rows k)
    simpa only [Finset.filter_mem_eq_inter, hNine] using hc
  have hMissI : (ABC \ rows i).Nonempty := by
    have hi := hRow i
    have hc := hComp i
    have hPositive : 0 < (ABC \ rows i).card := by omega
    exact Finset.card_pos.mp hPositive
  have hMissJ : (ABC \ rows j).Nonempty := by
    have hj := hRow j
    have hc := hComp j
    have hPositive : 0 < (ABC \ rows j).card := by omega
    exact Finset.card_pos.mp hPositive
  have hCovTwo :
      ∀ u ∈ ABC, ∀ v ∈ ABC, grp u ≠ grp v →
        (u ∈ rows i ∧ v ∈ rows i) ∨
        (u ∈ rows j ∧ v ∈ rows j) := by
    intro u hu v hv hne
    obtain ⟨k, hdk, huk, hvk⟩ := hCross u hu v hv hne
    have hkSupp : k ∈ shared4RealResidualSupport rows delta :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hdk⟩
    rw [hSupp] at hkSupp
    have hk : k = i ∨ k = j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hkSupp
    rcases hk with rfl | rfl
    · exact Or.inl ⟨huk, hvk⟩
    · exact Or.inr ⟨huk, hvk⟩
  have hThree := real_ABC_two_rows_cross_pair_missing_sum_le_three
    ABC grp hOther hClass (rows i) (rows j)
    hMissI hMissJ hCovTwo
  have hi := hRow i
  have hj := hRow j
  have hci := hComp i
  have hcj := hComp j
  omega

-- C17GenuineABCGroupsCanonicalLabels
def genuineABCGroupLabel (A B : Finset Point) (p : Point) : ℕ :=
  if p ∈ A then 0 else if p ∈ B then 1 else 2

theorem genuine_ABC_group_labels_are_real_three_point_classes
    (A B C : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (∀ u ∈ (A ∪ B) ∪ C,
      (((A ∪ B) ∪ C).filter
        (fun v => genuineABCGroupLabel A B v =
          genuineABCGroupLabel A B u)).card = 3) ∧
    (∀ u ∈ (A ∪ B) ∪ C,
      ∃ v ∈ (A ∪ B) ∪ C,
        genuineABCGroupLabel A B u ≠ genuineABCGroupLabel A B v) := by
  classical
  let ABC : Finset Point := (A ∪ B) ∪ C
  have hLabelA : ∀ u ∈ A, genuineABCGroupLabel A B u = 0 := by
    intro u hu
    simp [genuineABCGroupLabel, hu]
  have hLabelB : ∀ u ∈ B, genuineABCGroupLabel A B u = 1 := by
    intro u hu
    have hnA : u ∉ A := by
      intro hau
      exact (Finset.disjoint_left.mp hAB) hau hu
    simp [genuineABCGroupLabel, hnA, hu]
  have hLabelC : ∀ u ∈ C, genuineABCGroupLabel A B u = 2 := by
    intro u hu
    have hnA : u ∉ A := by
      intro hau
      exact (Finset.disjoint_left.mp hAC) hau hu
    have hnB : u ∉ B := by
      intro hbu
      exact (Finset.disjoint_left.mp hBC) hbu hu
    simp [genuineABCGroupLabel, hnA, hnB]
  have hClassA :
      ABC.filter (fun v => genuineABCGroupLabel A B v = 0) = A := by
    ext v
    constructor
    · intro hv
      have hvLabel := (Finset.mem_filter.mp hv).2
      by_contra hvNotA
      have hL : genuineABCGroupLabel A B v ≠ 0 := by
        by_cases hvB : v ∈ B
        · simp [genuineABCGroupLabel, hvNotA, hvB]
        · simp [genuineABCGroupLabel, hvNotA, hvB]
      exact hL hvLabel
    · intro hv
      exact Finset.mem_filter.mpr
        ⟨by simp [ABC, hv], hLabelA v hv⟩
  have hClassB :
      ABC.filter (fun v => genuineABCGroupLabel A B v = 1) = B := by
    ext v
    constructor
    · intro hv
      have hvLabel := (Finset.mem_filter.mp hv).2
      by_cases hvA : v ∈ A
      · rw [hLabelA v hvA] at hvLabel
        norm_num at hvLabel
      · by_cases hvB : v ∈ B
        · exact hvB
        · have hL : genuineABCGroupLabel A B v = 2 := by
            simp [genuineABCGroupLabel, hvA, hvB]
          rw [hL] at hvLabel
          norm_num at hvLabel
    · intro hv
      exact Finset.mem_filter.mpr
        ⟨by simp [ABC, hv], hLabelB v hv⟩
  have hClassC :
      ABC.filter (fun v => genuineABCGroupLabel A B v = 2) = C := by
    ext v
    constructor
    · intro hv
      have hvABC := (Finset.mem_filter.mp hv).1
      have hvLabel := (Finset.mem_filter.mp hv).2
      by_cases hvA : v ∈ A
      · rw [hLabelA v hvA] at hvLabel
        norm_num at hvLabel
      · by_cases hvB : v ∈ B
        · rw [hLabelB v hvB] at hvLabel
          norm_num at hvLabel
        · rcases Finset.mem_union.mp hvABC with hvAB | hvC
          · rcases Finset.mem_union.mp hvAB with hvA' | hvB'
            · exact False.elim (hvA hvA')
            · exact False.elim (hvB hvB')
          · exact hvC
    · intro hv
      exact Finset.mem_filter.mpr
        ⟨by simp [ABC, hv], hLabelC v hv⟩
  have hBPos : B.Nonempty := Finset.card_pos.mp (by omega)
  have hAPos : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a0, ha0⟩ := hAPos
  obtain ⟨b0, hb0⟩ := hBPos
  constructor
  · intro u hu
    change u ∈ ABC at hu
    rcases Finset.mem_union.mp hu with huAB | huC
    · rcases Finset.mem_union.mp huAB with huA | huB
      · rw [hLabelA u huA, hClassA]
        exact hA
      · rw [hLabelB u huB, hClassB]
        exact hB
    · rw [hLabelC u huC, hClassC]
      exact hC
  · intro u hu
    change u ∈ ABC at hu
    rcases Finset.mem_union.mp hu with huAB | huC
    · rcases Finset.mem_union.mp huAB with huA | huB
      · refine ⟨b0, ?_, ?_⟩
        · simp [hb0]
        · rw [hLabelA u huA, hLabelB b0 hb0]
          decide
      · refine ⟨a0, ?_, ?_⟩
        · simp [ha0]
        · rw [hLabelB u huB, hLabelA a0 ha0]
          decide
    · refine ⟨a0, ?_, ?_⟩
      · simp [ha0]
      · rw [hLabelC u huC, hLabelA a0 ha0]
        decide

theorem genuine_ABC_distinct_labels_are_cross_group_pairs
    (A B C : Finset Point)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (u v : Point) (hu : u ∈ (A ∪ B) ∪ C)
    (hv : v ∈ (A ∪ B) ∪ C)
    (hne : genuineABCGroupLabel A B u ≠ genuineABCGroupLabel A B v) :
    (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) ∨
    (u ∈ A ∧ v ∈ C) ∨ (u ∈ C ∧ v ∈ A) ∨
    (u ∈ B ∧ v ∈ C) ∨ (u ∈ C ∧ v ∈ B) := by
  classical
  have hLA : ∀ w ∈ A, genuineABCGroupLabel A B w = 0 := by
    intro w hw
    simp [genuineABCGroupLabel, hw]
  have hLB : ∀ w ∈ B, genuineABCGroupLabel A B w = 1 := by
    intro w hw
    have hnA : w ∉ A := by
      intro h
      exact (Finset.disjoint_left.mp hAB) h hw
    simp [genuineABCGroupLabel, hnA, hw]
  have hLC : ∀ w ∈ C, genuineABCGroupLabel A B w = 2 := by
    intro w hw
    have hnA : w ∉ A := by
      intro h
      exact (Finset.disjoint_left.mp hAC) h hw
    have hnB : w ∉ B := by
      intro h
      exact (Finset.disjoint_left.mp hBC) h hw
    simp [genuineABCGroupLabel, hnA, hnB]
  rcases Finset.mem_union.mp hu with huAB | huC
  · rcases Finset.mem_union.mp huAB with huA | huB
    · rcases Finset.mem_union.mp hv with hvAB | hvC
      · rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact False.elim (hne ((hLA u huA).trans (hLA v hvA).symm))
        · exact Or.inl ⟨huA, hvB⟩
      · exact Or.inr (Or.inr (Or.inl ⟨huA, hvC⟩))
    · rcases Finset.mem_union.mp hv with hvAB | hvC
      · rcases Finset.mem_union.mp hvAB with hvA | hvB
        · exact Or.inr (Or.inl ⟨huB, hvA⟩)
        · exact False.elim (hne ((hLB u huB).trans (hLB v hvB).symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨huB, hvC⟩))))
  · rcases Finset.mem_union.mp hv with hvAB | hvC
    · rcases Finset.mem_union.mp hvAB with hvA | hvB
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨huC, hvA⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨huC, hvB⟩))))
    · exact False.elim (hne ((hLC u huC).trans (hLC v hvC).symm))

-- C17ActualTwoDSupportOccupancyBoundFromCover
theorem actual_two_support_D_point_forces_rows_occupancy_sum_le_five
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ k : Fin 4,
      (free.filter (fun p => p ∈ rows k)).card = 10)
    (hABCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ k : Fin 4, p ∈ rows k ∧ q ∈ rows k ∧ r ∈ rows k)
    (hACCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ k : Fin 4, p ∈ rows k ∧ q ∈ rows k ∧ r ∈ rows k)
    (hBCCover : ∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
      ∃ k : Fin 4, p ∈ rows k ∧ q ∈ rows k ∧ r ∈ rows k)
    (delta : Point) (hd : delta ∈ D)
    (i j : Fin 4) (hij : i ≠ j)
    (hSupp : shared4RealResidualSupport rows delta = {i,j})
    (hiTwo : 2 ≤ (D.filter (fun p => p ∈ rows i)).card)
    (hjTwo : 2 ≤ (D.filter (fun p => p ∈ rows j)).card) :
    (D.filter (fun p => p ∈ rows i)).card +
      (D.filter (fun p => p ∈ rows j)).card ≤ 5 := by
  classical
  let ABC : Finset Point := (A ∪ B) ∪ C
  let grp : Point → ℕ := genuineABCGroupLabel A B
  have hClassAndOther :=
    genuine_ABC_group_labels_are_real_three_point_classes
      A B C hA hB hC hAB hAC hBC
  have hClass : ∀ u ∈ ABC,
      (ABC.filter (fun v => grp v = grp u)).card = 3 :=
    hClassAndOther.1
  have hOther : ∀ u ∈ ABC, ∃ v ∈ ABC, grp u ≠ grp v :=
    hClassAndOther.2
  have hNine : ABC.card = 9 :=
    real_ABC_three_groups_total_nine A B C hA hB hC hAB hAC hBC
  have hDisj : Disjoint ABC D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpD
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · exact (Finset.disjoint_left.mp hAD) hpA hpD
      · exact (Finset.disjoint_left.mp hBD) hpB hpD
    · exact (Finset.disjoint_left.mp hCD) hpC hpD
  have hCross : ∀ u ∈ ABC, ∀ v ∈ ABC, grp u ≠ grp v →
      ∃ k : Fin 4, delta ∈ rows k ∧
        u ∈ rows k ∧ v ∈ rows k := by
    intro u hu v hv hne
    have hPair :=
      genuine_ABC_distinct_labels_are_cross_group_pairs
        A B C hAB hAC hBC u v hu hv hne
    rcases hPair with hABp | hBAp | hACp | hCAp | hBCp | hCBp
    · exact hABCover delta hd u hABp.1 v hABp.2
    · obtain ⟨k, hδ, hvk, huk⟩ :=
        hABCover delta hd v hBAp.2 u hBAp.1
      exact ⟨k, hδ, huk, hvk⟩
    · exact hACCover delta hd u hACp.1 v hACp.2
    · obtain ⟨k, hδ, hvk, huk⟩ :=
        hACCover delta hd v hCAp.2 u hCAp.1
      exact ⟨k, hδ, huk, hvk⟩
    · exact hBCCover delta hd u hBCp.1 v hBCp.2
    · obtain ⟨k, hδ, hvk, huk⟩ :=
        hBCCover delta hd v hCBp.2 u hCBp.1
      exact ⟨k, hδ, huk, hvk⟩
  exact real_two_D_support_rows_force_occupancy_sum_le_five
    free ABC D grp rows hPart hDisj hNine
    hOther hClass hTen delta hd i j hij hSupp
    hiTwo hjTwo hCross

-- C17ActualComplementaryDPairOccupancy
theorem real_D_complement_pair_from_support_constraints
    (D : Finset Point) (rows : Fin 4 → Block)
    (hD : D.card = 6)
    (hNonempty : ∀ delta ∈ D,
      (shared4RealResidualSupport rows delta).Nonempty)
    (hSingleton : ∀ delta ∈ D, ∀ t : Fin 4,
      (∀ u : Fin 4, delta ∈ rows u → u = t) →
        (D.filter (fun p => p ∈ rows t)).card = 1)
    (hTwo : ∀ delta ∈ D, ∀ (u v : Fin 4), u ≠ v →
      shared4RealResidualSupport rows delta = {u, v} →
      2 ≤ (D.filter (fun p => p ∈ rows u)).card →
      2 ≤ (D.filter (fun p => p ∈ rows v)).card →
      (D.filter (fun p => p ∈ rows u)).card +
        (D.filter (fun p => p ∈ rows v)).card ≤ 5)
    (i j k l : Fin 4)
    (hAll : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l)
    (hkl : k ≠ l)
    (hkTwo : 2 ≤ (D.filter (fun p => p ∈ rows k)).card)
    (hlTwo : 2 ≤ (D.filter (fun p => p ∈ rows l)).card)
    (hklSix : 6 ≤ (D.filter (fun p => p ∈ rows k)).card +
      (D.filter (fun p => p ∈ rows l)).card) :
    6 ≤ (D.filter (fun p => p ∈ rows i)).card +
      (D.filter (fun p => p ∈ rows j)).card := by
  classical
  have hEvery : ∀ delta ∈ D,
      delta ∈ rows i ∨ delta ∈ rows j := by
    intro delta hd
    by_contra hnot
    have hnotI : delta ∉ rows i := by
      intro hi
      exact hnot (Or.inl hi)
    have hnotJ : delta ∉ rows j := by
      intro hj
      exact hnot (Or.inr hj)
    have hKorl : delta ∈ rows k ∨ delta ∈ rows l := by
      obtain ⟨t, ht⟩ := hNonempty delta hd
      have htRow : delta ∈ rows t :=
        (Finset.mem_filter.mp ht).2
      rcases hAll t with hti | htj | htk | htl
      · exact False.elim (hnotI (hti ▸ htRow))
      · exact False.elim (hnotJ (htj ▸ htRow))
      · exact Or.inl (htk ▸ htRow)
      · exact Or.inr (htl ▸ htRow)
    by_cases hk : delta ∈ rows k
    · by_cases hl : delta ∈ rows l
      · have hSupport :
            shared4RealResidualSupport rows delta = {k, l} := by
          ext t
          simp only [shared4RealResidualSupport, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro ht
            rcases hAll t with hti | htj | htk | htl
            · exact False.elim (hnotI (hti ▸ ht))
            · exact False.elim (hnotJ (htj ▸ ht))
            · exact Or.inl htk
            · exact Or.inr htl
          · intro ht
            rcases ht with rfl | rfl
            · exact hk
            · exact hl
        have hBound := hTwo delta hd k l hkl hSupport hkTwo hlTwo
        omega
      · have hUnique : ∀ t : Fin 4, delta ∈ rows t → t = k := by
          intro t ht
          rcases hAll t with hti | htj | htk | htl
          · exact False.elim (hnotI (hti ▸ ht))
          · exact False.elim (hnotJ (htj ▸ ht))
          · exact htk
          · exact False.elim (hl (htl ▸ ht))
        have hOne := hSingleton delta hd k hUnique
        omega
    · have hl : delta ∈ rows l := hKorl.resolve_left hk
      have hUnique : ∀ t : Fin 4, delta ∈ rows t → t = l := by
        intro t ht
        rcases hAll t with hti | htj | htk | htl
        · exact False.elim (hnotI (hti ▸ ht))
        · exact False.elim (hnotJ (htj ▸ ht))
        · exact False.elim (hk (htk ▸ ht))
        · exact htl
      have hOne := hSingleton delta hd l hUnique
      omega
  have hSub :
      D ⊆ (D.filter (fun p => p ∈ rows i)) ∪
        (D.filter (fun p => p ∈ rows j)) := by
    intro delta hd
    rcases hEvery delta hd with hi | hj
    · exact Finset.mem_union.mpr
        (Or.inl (Finset.mem_filter.mpr ⟨hd, hi⟩))
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_filter.mpr ⟨hd, hj⟩))
  have hCard := Finset.card_le_card hSub
  have hUnionLe := Finset.card_union_le
    (D.filter (fun p => p ∈ rows i))
    (D.filter (fun p => p ∈ rows j))
  omega

theorem actual_complementary_D_pair_occupancy_ge_six
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ t : Fin 4,
      (free.filter (fun p => p ∈ rows t)).card = 10)
    (hABCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ B,
      ∃ t : Fin 4, p ∈ rows t ∧ q ∈ rows t ∧ r ∈ rows t)
    (hACCover : ∀ p ∈ D, ∀ q ∈ A, ∀ r ∈ C,
      ∃ t : Fin 4, p ∈ rows t ∧ q ∈ rows t ∧ r ∈ rows t)
    (hBCCover : ∀ p ∈ D, ∀ q ∈ B, ∀ r ∈ C,
      ∃ t : Fin 4, p ∈ rows t ∧ q ∈ rows t ∧ r ∈ rows t)
    (i j k l : Fin 4)
    (hAll : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l)
    (hkl : k ≠ l)
    (hkTwo : 2 ≤ (D.filter (fun p => p ∈ rows k)).card)
    (hlTwo : 2 ≤ (D.filter (fun p => p ∈ rows l)).card)
    (hklSix : 6 ≤ (D.filter (fun p => p ∈ rows k)).card +
      (D.filter (fun p => p ∈ rows l)).card) :
    6 ≤ (D.filter (fun p => p ∈ rows i)).card +
      (D.filter (fun p => p ∈ rows j)).card := by
  classical
  have hNonempty : ∀ delta ∈ D,
      (shared4RealResidualSupport rows delta).Nonempty := by
    intro delta hd
    exact shared4_real_D_support_nonempty
      A B D rows hA hB hABCover delta hd
  have hSingleton : ∀ delta ∈ D, ∀ t : Fin 4,
      (∀ u : Fin 4, delta ∈ rows u → u = t) →
        (D.filter (fun p => p ∈ rows t)).card = 1 := by
    intro delta hd t hu
    exact real_singleton_D_support_forces_row_D_occupancy_one
      A B C D free rows hA hB hC hAB hAC hBC
      hAD hBD hCD hPart hTen hABCover hACCover
      delta hd t hu
  have hTwo : ∀ delta ∈ D, ∀ (u v : Fin 4), u ≠ v →
      shared4RealResidualSupport rows delta = {u, v} →
      2 ≤ (D.filter (fun p => p ∈ rows u)).card →
      2 ≤ (D.filter (fun p => p ∈ rows v)).card →
      (D.filter (fun p => p ∈ rows u)).card +
        (D.filter (fun p => p ∈ rows v)).card ≤ 5 := by
    intro delta hd u v huv hsupp hu hv
    exact actual_two_support_D_point_forces_rows_occupancy_sum_le_five
      free A B C D rows hA hB hC hAB hAC hBC
      hAD hBD hCD hPart hTen hABCover hACCover hBCCover
      delta hd u v huv hsupp hu hv
  exact real_D_complement_pair_from_support_constraints
    D rows hD hNonempty hSingleton hTwo
    i j k l hAll hkl hkTwo hlTwo hklSix

-- C17UnsortedComplementMinOccupancy
private theorem cap_le_48_of_le_six (p : ℕ) (hp : p ≤ 6) :
    shared4ResidualCapacity p ≤ 48 := by
  interval_cases p <;> decide

private theorem cap_le_42_of_le_two (p : ℕ) (hp : p ≤ 2) :
    shared4ResidualCapacity p ≤ 42 := by
  interval_cases p <;> decide

private theorem cap_le_40_of_five_to_six (p : ℕ)
    (hlo : 5 ≤ p) (hhi : p ≤ 6) :
    shared4ResidualCapacity p ≤ 40 := by
  interval_cases p <;> decide

theorem shared4_unsorted_complement_forces_first_D_ge_two
    (a b c d : ℕ)
    (ha6 : a ≤ 6) (hb6 : b ≤ 6)
    (hc6 : c ≤ 6) (hd6 : d ≤ 6)
    (hcap : 162 ≤
      shared4ResidualCapacity a + shared4ResidualCapacity b +
      shared4ResidualCapacity c + shared4ResidualCapacity d)
    (hbc : 3 ≤ b → 3 ≤ c → 6 ≤ a + d)
    (hbd : 3 ≤ b → 3 ≤ d → 6 ≤ a + c)
    (hcd : 3 ≤ c → 3 ≤ d → 6 ≤ a + b) :
    2 ≤ a := by
  by_contra hnot
  have haLow : a ≤ 1 := by omega
  by_cases ha0 : a = 0
  · have h0 : shared4ResidualCapacity a = 0 := by
      simp [shared4ResidualCapacity, ha0]
    have hB := cap_le_48_of_le_six b hb6
    have hC := cap_le_48_of_le_six c hc6
    have hD := cap_le_48_of_le_six d hd6
    omega
  · have ha1 : a = 1 := by omega
    have h1 : shared4ResidualCapacity a = 27 := by
      simp [shared4ResidualCapacity, ha1]
    have hBC : 3 ≤ b ∨ 3 ≤ c := by
      by_contra h
      have hb2 : b ≤ 2 := by omega
      have hc2 : c ≤ 2 := by omega
      have hB := cap_le_42_of_le_two b hb2
      have hC := cap_le_42_of_le_two c hc2
      have hD := cap_le_48_of_le_six d hd6
      omega
    have hBD : 3 ≤ b ∨ 3 ≤ d := by
      by_contra h
      have hb2 : b ≤ 2 := by omega
      have hd2 : d ≤ 2 := by omega
      have hB := cap_le_42_of_le_two b hb2
      have hD := cap_le_42_of_le_two d hd2
      have hC := cap_le_48_of_le_six c hc6
      omega
    have hCD : 3 ≤ c ∨ 3 ≤ d := by
      by_contra h
      have hc2 : c ≤ 2 := by omega
      have hd2 : d ≤ 2 := by omega
      have hC := cap_le_42_of_le_two c hc2
      have hD := cap_le_42_of_le_two d hd2
      have hB := cap_le_48_of_le_six b hb6
      omega
    have hTwoHigh :
        (3 ≤ b ∧ 3 ≤ c) ∨ (3 ≤ b ∧ 3 ≤ d) ∨
          (3 ≤ c ∧ 3 ≤ d) := by
      omega
    have hAllThree : 3 ≤ b ∧ 3 ≤ c ∧ 3 ≤ d := by
      rcases hTwoHigh with h | h | h
      · have hdFive : 5 ≤ d := by
          have := hbc h.1 h.2
          omega
        omega
      · have hcFive : 5 ≤ c := by
          have := hbd h.1 h.2
          omega
        omega
      · have hbFive : 5 ≤ b := by
          have := hcd h.1 h.2
          omega
        omega
    have hbFive : 5 ≤ b := by
      have := hcd hAllThree.2.1 hAllThree.2.2
      omega
    have hcFive : 5 ≤ c := by
      have := hbd hAllThree.1 hAllThree.2.2
      omega
    have hdFive : 5 ≤ d := by
      have := hbc hAllThree.1 hAllThree.2.1
      omega
    have hB := cap_le_40_of_five_to_six b hbFive hb6
    have hC := cap_le_40_of_five_to_six c hcFive hc6
    have hD := cap_le_40_of_five_to_six d hdFive hd6
    omega

-- C17IndexedComplementEveryDOccupancyTwo
theorem shared4_indexed_complement_forces_every_D_occupancy_two
    (p : Fin 4 → ℕ)
    (hpSix : ∀ i : Fin 4, p i ≤ 6)
    (hcap : 162 ≤ ∑ i : Fin 4, shared4ResidualCapacity (p i))
    (hComplement :
      ∀ i j k l : Fin 4,
        (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) →
        k ≠ l → 2 ≤ p k → 2 ≤ p l → 6 ≤ p k + p l →
          6 ≤ p i + p j) :
    ∀ i : Fin 4, 2 ≤ p i := by
  classical
  have hCap4 :
      162 ≤ shared4ResidualCapacity (p 0) +
        shared4ResidualCapacity (p 1) +
        shared4ResidualCapacity (p 2) +
        shared4ResidualCapacity (p 3) := by
    simpa only [Fin.sum_univ_four] using hcap
  have hUse (i j k l : Fin 4)
      (hAll : ∀ t : Fin 4,
        t = i ∨ t = j ∨ t = k ∨ t = l)
      (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
      (hCapOrder :
        162 ≤ shared4ResidualCapacity (p i) +
          shared4ResidualCapacity (p j) +
          shared4ResidualCapacity (p k) +
          shared4ResidualCapacity (p l)) :
      2 ≤ p i := by
    apply shared4_unsorted_complement_forces_first_D_ge_two
      (p i) (p j) (p k) (p l)
      (hpSix i) (hpSix j) (hpSix k) (hpSix l) hCapOrder
    · intro hj hc
      have hAll' : ∀ t : Fin 4,
          t = i ∨ t = l ∨ t = j ∨ t = k := by
        intro t
        rcases hAll t with hi | hj' | hk' | hl'
        · exact Or.inl hi
        · exact Or.inr (Or.inr (Or.inl hj'))
        · exact Or.inr (Or.inr (Or.inr hk'))
        · exact Or.inr (Or.inl hl')
      exact hComplement i l j k hAll' hjk
        (by omega) (by omega) (by omega)
    · intro hj hd
      have hAll' : ∀ t : Fin 4,
          t = i ∨ t = k ∨ t = j ∨ t = l := by
        intro t
        rcases hAll t with hi | hj' | hk' | hl'
        · exact Or.inl hi
        · exact Or.inr (Or.inr (Or.inl hj'))
        · exact Or.inr (Or.inl hk')
        · exact Or.inr (Or.inr (Or.inr hl'))
      exact hComplement i k j l hAll' hjl
        (by omega) (by omega) (by omega)
    · intro hc hd
      exact hComplement i j k l hAll hkl
        (by omega) (by omega) (by omega)
  intro i
  fin_cases i
  · exact hUse 0 1 2 3
      (by intro t; fin_cases t <;> decide)
      (by decide) (by decide) (by decide) hCap4
  · have hc :
        162 ≤ shared4ResidualCapacity (p 1) +
          shared4ResidualCapacity (p 0) +
          shared4ResidualCapacity (p 2) +
          shared4ResidualCapacity (p 3) := by omega
    exact hUse 1 0 2 3
      (by intro t; fin_cases t <;> decide)
      (by decide) (by decide) (by decide) hc
  · have hc :
        162 ≤ shared4ResidualCapacity (p 2) +
          shared4ResidualCapacity (p 0) +
          shared4ResidualCapacity (p 1) +
          shared4ResidualCapacity (p 3) := by omega
    exact hUse 2 0 1 3
      (by intro t; fin_cases t <;> decide)
      (by decide) (by decide) (by decide) hc
  · have hc :
        162 ≤ shared4ResidualCapacity (p 3) +
          shared4ResidualCapacity (p 0) +
          shared4ResidualCapacity (p 1) +
          shared4ResidualCapacity (p 2) := by omega
    exact hUse 3 0 1 2
      (by intro t; fin_cases t <;> decide)
      (by decide) (by decide) (by decide) hc

-- C17ActualFourRowsEachDOccupancyTwo
theorem actual_four_residual_rows_each_have_two_D_points
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ t : Fin 4,
      (free.filter (fun z => z ∈ rows t)).card = 10)
    (hCover : ∀ t ∈ shared4RealCrossDemands A B C D,
      ∃ i : Fin 4,
        t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i)
    (hCap : 162 ≤ ∑ i : Fin 4,
      shared4ResidualCapacity
        (D.filter (fun z => z ∈ rows i)).card) :
    ∀ i : Fin 4,
      2 ≤ (D.filter (fun z => z ∈ rows i)).card := by
  classical
  have hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ i : Fin 4, delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i := by
    intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inl (Or.inl ⟨hu, hv⟩)⟩
    exact hCover _ ht
  have hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ i : Fin 4, delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i := by
    intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inl (Or.inr ⟨hu, hv⟩)⟩
    exact hCover _ ht
  have hBCCover : ∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ i : Fin 4, delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i := by
    intro delta hd u hu v hv
    have ht : (delta, (u,v)) ∈ shared4RealCrossDemands A B C D := by
      simp only [shared4RealCrossDemands, shared4RealCrossPairs,
        Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union]
      exact ⟨hd, Or.inr ⟨hu, hv⟩⟩
    exact hCover _ ht
  let p : Fin 4 → ℕ := fun i =>
    (D.filter (fun z => z ∈ rows i)).card
  have hpBound : ∀ i : Fin 4, p i ≤ 6 := by
    intro i
    dsimp [p]
    have hSub : D.filter (fun z => z ∈ rows i) ⊆ D :=
      Finset.filter_subset _ _
    have hBound := Finset.card_le_card hSub
    omega
  have hComplement :
      ∀ i j k l : Fin 4,
        (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) →
        k ≠ l → 2 ≤ p k → 2 ≤ p l →
        6 ≤ p k + p l → 6 ≤ p i + p j := by
    intro i j k l hAll hkl hk hl hsum
    exact actual_complementary_D_pair_occupancy_ge_six
      free A B C D rows hA hB hC hD
      hAB hAC hBC hAD hBD hCD hPart hTen
      hABCover hACCover hBCCover
      i j k l hAll hkl hk hl hsum
  have hCapP : 162 ≤ ∑ i : Fin 4,
      shared4ResidualCapacity (p i) := hCap
  exact shared4_indexed_complement_forces_every_D_occupancy_two
    p hpBound hCapP hComplement

-- C17RealDSupportAtLeastTwoFromOccupancy
theorem real_all_D_points_have_two_row_support_of_occupancy_two
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ i : Fin 4,
      (free.filter (fun z => z ∈ rows i)).card = 10)
    (hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hEveryTwo : ∀ i : Fin 4,
      2 ≤ (D.filter (fun z => z ∈ rows i)).card) :
    ∀ delta ∈ D, 2 ≤ (shared4RealResidualSupport rows delta).card := by
  classical
  intro delta hd
  have hNonempty := shared4_real_D_support_nonempty
    A B D rows hA hB hABCover delta hd
  have hPos : 0 < (shared4RealResidualSupport rows delta).card :=
    Finset.card_pos.mpr hNonempty
  by_contra hNotTwo
  have hOne : (shared4RealResidualSupport rows delta).card = 1 := by
    omega
  obtain ⟨i, hiSingleton⟩ := Finset.card_eq_one.mp hOne
  have hUnique : ∀ j : Fin 4, delta ∈ rows j → j = i := by
    intro j hj
    have hjSupport : j ∈ shared4RealResidualSupport rows delta :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hiSingleton] at hjSupport
    simpa only [Finset.mem_singleton] using hjSupport
  have hOneRow := real_singleton_D_support_forces_row_D_occupancy_one
    A B C D free rows hA hB hC hAB hAC hBC
    hAD hBD hCD hPart hTen hABCover hACCover
    delta hd i hUnique
  have hRow := hEveryTwo i
  omega

-- C17IndexedComplementEveryPairSix
theorem shared4_indexed_complement_forces_any_pair_six
    (p : Fin 4 → ℕ)
    (hEach : ∀ i : Fin 4, 2 ≤ p i)
    (hSum : 12 ≤ ∑ i : Fin 4, p i)
    (hComplement :
      ∀ i j k l : Fin 4,
        (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) →
        k ≠ l → 2 ≤ p k → 2 ≤ p l →
        6 ≤ p k + p l → 6 ≤ p i + p j) :
    ∀ i j : Fin 4, i ≠ j → 6 ≤ p i + p j := by
  classical
  have hSumFour :
      12 ≤ p 0 + p 1 + p 2 + p 3 := by
    simpa only [Fin.sum_univ_four] using hSum
  have hPair (i j k l : Fin 4)
      (hAll : ∀ t : Fin 4,
        t = i ∨ t = j ∨ t = k ∨ t = l)
      (hkl : k ≠ l)
      (hSumEq : p i + p j + p k + p l =
        p 0 + p 1 + p 2 + p 3) :
      6 ≤ p i + p j := by
    have hImp : 6 ≤ p k + p l → 6 ≤ p i + p j :=
      hComplement i j k l hAll hkl (hEach k) (hEach l)
    by_contra hn
    have hOther : 6 ≤ p k + p l := by omega
    exact hn (hImp hOther)
  have h01 : 6 ≤ p 0 + p 1 :=
    hPair 0 1 2 3
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have h02 : 6 ≤ p 0 + p 2 :=
    hPair 0 2 1 3
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have h03 : 6 ≤ p 0 + p 3 :=
    hPair 0 3 1 2
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have h12 : 6 ≤ p 1 + p 2 :=
    hPair 1 2 0 3
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have h13 : 6 ≤ p 1 + p 3 :=
    hPair 1 3 0 2
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have h23 : 6 ≤ p 2 + p 3 :=
    hPair 2 3 0 1
      (by intro t; fin_cases t <;> decide) (by decide) (by omega)
  have hAllOrderedPairs :
      ∀ i j : Fin 4, i ≠ j →
        (i = 0 ∧ j = 1) ∨
        (i = 0 ∧ j = 2) ∨
        (i = 0 ∧ j = 3) ∨
        (i = 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 2) ∨
        (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 0) ∨
        (i = 2 ∧ j = 1) ∨
        (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 0) ∨
        (i = 3 ∧ j = 1) ∨
        (i = 3 ∧ j = 2) := by
    decide
  intro i j hij
  rcases hAllOrderedPairs i j hij with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals omega

-- C17ActualDSupportThreeFromPairSix
theorem actual_D_points_all_have_three_row_support
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ i : Fin 4,
      (free.filter (fun z => z ∈ rows i)).card = 10)
    (hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hBCCover : ∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hEveryTwo : ∀ i : Fin 4,
      2 ≤ (D.filter (fun z => z ∈ rows i)).card)
    (hSupportTwo : ∀ delta ∈ D,
      2 ≤ (shared4RealResidualSupport rows delta).card)
    (hPairSix : ∀ i j : Fin 4, i ≠ j →
      6 ≤ (D.filter (fun z => z ∈ rows i)).card +
        (D.filter (fun z => z ∈ rows j)).card) :
    ∀ delta ∈ D,
      3 ≤ (shared4RealResidualSupport rows delta).card := by
  classical
  intro delta hd
  by_contra hNot
  have hCardTwo :
      (shared4RealResidualSupport rows delta).card = 2 := by
    have := hSupportTwo delta hd
    omega
  obtain ⟨i, j, hij, hSupport⟩ := Finset.card_eq_two.mp hCardTwo
  have hLeFive := actual_two_support_D_point_forces_rows_occupancy_sum_le_five
    free A B C D rows hA hB hC hAB hAC hBC
    hAD hBD hCD hPart hTen
    hABCover hACCover hBCCover delta hd i j hij hSupport
    (hEveryTwo i) (hEveryTwo j)
  have hGeSix := hPairSix i j hij
  omega

-- C17RealDSupportIncidenceDoubleCount
theorem real_six_D_support_at_least_two_forces_twelve
    (D : Finset Point) (rows : Fin 4 → Block)
    (hSix : D.card = 6)
    (hTwice : ∀ delta ∈ D,
      2 ≤ (shared4RealResidualSupport rows delta).card) :
    12 ≤ ∑ i : Fin 4,
      (D.filter (fun delta => delta ∈ rows i)).card := by
  classical
  have hLeft : (∑ delta ∈ D, (2 : ℕ)) ≤
      ∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card := by
    apply Finset.sum_le_sum
    intro delta hd
    exact hTwice delta hd
  have hLower : 12 ≤
      ∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card := by
    simpa [hSix] using hLeft
  have hDoubleCount :
      (∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card) =
      ∑ i : Fin 4,
        (D.filter (fun delta => delta ∈ rows i)).card := by
    simpa only [shared4RealResidualSupport,
      Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (delta : Point) (i : Fin 4) => delta ∈ rows i)
        (s := D) (t := (Finset.univ : Finset (Fin 4))))
  rw [hDoubleCount] at hLower
  exact hLower

theorem real_six_D_support_at_least_three_forces_eighteen
    (D : Finset Point) (rows : Fin 4 → Block)
    (hSix : D.card = 6)
    (hTriple : ∀ delta ∈ D,
      3 ≤ (shared4RealResidualSupport rows delta).card) :
    18 ≤ ∑ i : Fin 4,
      (D.filter (fun delta => delta ∈ rows i)).card := by
  classical
  have hLeft : (∑ delta ∈ D, (3 : ℕ)) ≤
      ∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card := by
    apply Finset.sum_le_sum
    intro delta hd
    exact hTriple delta hd
  have hLower : 18 ≤
      ∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card := by
    simpa [hSix] using hLeft
  have hDoubleCount :
      (∑ delta ∈ D,
        (shared4RealResidualSupport rows delta).card) =
      ∑ i : Fin 4,
        (D.filter (fun delta => delta ∈ rows i)).card := by
    simpa only [shared4RealResidualSupport,
      Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (delta : Point) (i : Fin 4) => delta ∈ rows i)
        (s := D) (t := (Finset.univ : Finset (Fin 4))))
  rw [hDoubleCount] at hLower
  exact hLower

-- C17ActualFourRowsDSupportThreeAndSum18
theorem actual_four_rows_force_all_D_support_three_and_sum_eighteen
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ i : Fin 4,
      (free.filter (fun z => z ∈ rows i)).card = 10)
    (hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hBCCover : ∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ i : Fin 4,
        delta ∈ rows i ∧ u ∈ rows i ∧ v ∈ rows i)
    (hCap : 162 ≤ ∑ i : Fin 4,
      shared4ResidualCapacity
        (D.filter (fun z => z ∈ rows i)).card) :
    (∀ i : Fin 4,
      2 ≤ (D.filter (fun z => z ∈ rows i)).card) ∧
    (∀ delta ∈ D,
      3 ≤ (shared4RealResidualSupport rows delta).card) ∧
    (18 ≤ ∑ i : Fin 4,
      (D.filter (fun z => z ∈ rows i)).card) := by
  classical
  have hCover := indexed_cross_group_triples_cover_every_real_demand
    A B C D rows hABCover hACCover hBCCover
  have hEach := actual_four_residual_rows_each_have_two_D_points
    free A B C D rows hA hB hC hD
    hAB hAC hBC hAD hBD hCD hPart hTen hCover hCap
  have hSuppTwo := real_all_D_points_have_two_row_support_of_occupancy_two
    free A B C D rows hA hB hC
    hAB hAC hBC hAD hBD hCD hPart
    hTen hABCover hACCover hEach
  have hSumTwelve := real_six_D_support_at_least_two_forces_twelve
    D rows hD hSuppTwo
  let p : Fin 4 → ℕ :=
    fun i => (D.filter (fun z => z ∈ rows i)).card
  have hComplement :
      ∀ i j k l : Fin 4,
        (∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) →
        k ≠ l → 2 ≤ p k → 2 ≤ p l →
        6 ≤ p k + p l → 6 ≤ p i + p j := by
    intro i j k l hAll hkl hk hl hsum
    exact actual_complementary_D_pair_occupancy_ge_six
      free A B C D rows hA hB hC hD
      hAB hAC hBC hAD hBD hCD hPart hTen
      hABCover hACCover hBCCover
      i j k l hAll hkl hk hl hsum
  have hEachP : ∀ i : Fin 4, 2 ≤ p i := hEach
  have hSumP : 12 ≤ ∑ i : Fin 4, p i := hSumTwelve
  have hPairP := shared4_indexed_complement_forces_any_pair_six
    p hEachP hSumP hComplement
  have hPairs : ∀ i j : Fin 4, i ≠ j →
      6 ≤ (D.filter (fun z => z ∈ rows i)).card +
        (D.filter (fun z => z ∈ rows j)).card := hPairP
  have hSuppThree := actual_D_points_all_have_three_row_support
    free A B C D rows hA hB hC
    hAB hAC hBC hAD hBD hCD hPart hTen
    hABCover hACCover hBCCover hEach hSuppTwo hPairs
  have hSumEighteen := real_six_D_support_at_least_three_forces_eighteen
    D rows hD hSuppThree
  exact ⟨hEach, hSuppThree, hSumEighteen⟩

-- C17OriginalDegree8DSupportThreeAndSum18
theorem original_degree8_shared4_forces_D_support_three_and_sum_eighteen
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ A B C D : Finset Point,
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y ∧
      ∃ rows : Fin 4 → Block,
        Function.Injective rows ∧
        (∀ i : Fin 4,
          ((originalShared4Free x y).filter
            (fun p => p ∈ rows i)).card = 10) ∧
        (∀ t ∈ shared4RealCrossDemands A B C D,
          ∃ i : Fin 4,
            t.1 ∈ rows i ∧ t.2.1 ∈ rows i ∧ t.2.2 ∈ rows i) ∧
        (162 ≤ ∑ i : Fin 4,
          shared4ResidualCapacity
            (D.filter (fun p => p ∈ rows i)).card) ∧
        (∀ delta ∈ D,
          3 ≤ (shared4RealResidualSupport rows delta).card) ∧
        (18 ≤ ∑ i : Fin 4,
          (D.filter (fun p => p ∈ rows i)).card) := by
  classical
  obtain ⟨A, B, C, D, hA, hB, hC, hD,
    hAB, hAC, hBC, hAD, hBD, hCD,
    hPart, rows, hInj, hTen, hCover, hCap⟩ :=
    original_degree8_shared4_forces_capacity_sum_ge_162
      blocks hc x y hxy hDegree hFour
  obtain ⟨hABCover, hACCover, hBCCover⟩ :=
    real_all_162_demands_implies_AB_AC_BC_cover
      A B C D rows hCover
  obtain ⟨_hEach, hSuppThree, hEighteen⟩ :=
    actual_four_rows_force_all_D_support_three_and_sum_eighteen
      (originalShared4Free x y) A B C D rows
      hA hB hC hD hAB hAC hBC hAD hBD hCD
      hPart hTen hABCover hACCover hBCCover hCap
  exact ⟨A, B, C, D, hA, hB, hC, hD,
    hAB, hAC, hBC, hAD, hBD, hCD,
    hPart, rows, hInj, hTen, hCover, hCap, hSuppThree, hEighteen⟩

-- C17HighSupportNoSortingDistinguishedRow
private theorem genuine_capacity_plus_eight_D_le_eighty
    (v : Fin 7) :
    shared4ResidualCapacity v.val + 8 * v.val ≤ 80 := by
  have hTable : ∀ v : Fin 7,
      shared4ResidualCapacity v.val + 8 * v.val ≤ 80 := by
    decide
  exact hTable v

private theorem genuine_capacity_weighted_small_le_fifty_eight
    (v : Fin 7) (hv : v.val ≤ 2) :
    shared4ResidualCapacity v.val + 8 * v.val ≤ 58 := by
  have hTable : ∀ v : Fin 7, v.val ≤ 2 →
      shared4ResidualCapacity v.val + 8 * v.val ≤ 58 := by
    decide
  exact hTable v hv

private theorem genuine_capacity_weighted_three_le_seventy_two
    (v : Fin 7) (hv : v.val = 3) :
    shared4ResidualCapacity v.val + 8 * v.val ≤ 72 := by
  have hTable : ∀ v : Fin 7, v.val = 3 →
      shared4ResidualCapacity v.val + 8 * v.val ≤ 72 := by
    decide
  exact hTable v hv

private theorem genuine_capacity_five_to_six_le_forty
    (v : Fin 7) (hv : 5 ≤ v.val) :
    shared4ResidualCapacity v.val ≤ 40 := by
  have hTable : ∀ v : Fin 7, 5 ≤ v.val →
      shared4ResidualCapacity v.val ≤ 40 := by
    decide
  exact hTable v hv

theorem shared4_high_support_unsorted_has_distinguished_small_D_row
    (p : Fin 4 → Fin 7)
    (hTotal : 18 ≤ ∑ i : Fin 4, (p i).val)
    (hCapacity : 162 ≤ ∑ i : Fin 4,
      shared4ResidualCapacity (p i).val) :
    ∃ i : Fin 4,
      (p i).val ≤ 4 ∧
      (∀ j : Fin 4, j ≠ i → 4 ≤ (p j).val) := by
  classical
  have hw0 := genuine_capacity_plus_eight_D_le_eighty (p 0)
  have hw1 := genuine_capacity_plus_eight_D_le_eighty (p 1)
  have hw2 := genuine_capacity_plus_eight_D_le_eighty (p 2)
  have hw3 := genuine_capacity_plus_eight_D_le_eighty (p 3)
  have hWeighted :
      306 ≤ (shared4ResidualCapacity (p 0).val + 8 * (p 0).val) +
        (shared4ResidualCapacity (p 1).val + 8 * (p 1).val) +
        (shared4ResidualCapacity (p 2).val + 8 * (p 2).val) +
        (shared4ResidualCapacity (p 3).val + 8 * (p 3).val) := by
    have hc := hCapacity
    have ht := hTotal
    simp only [Fin.sum_univ_four] at hc ht
    omega
  have hIndexCases : ∀ i : Fin 4,
      i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    decide
  have hAllThree : ∀ i : Fin 4, 3 ≤ (p i).val := by
    intro i
    by_contra hn
    have hlow := genuine_capacity_weighted_small_le_fifty_eight
      (p i) (by omega)
    rcases hIndexCases i with rfl | rfl | rfl | rfl <;> omega
  have hAtMostOneThree :
      ∀ i j : Fin 4, i ≠ j →
        ¬ ((p i).val = 3 ∧ (p j).val = 3) := by
    intro i j hij hboth
    have hi := genuine_capacity_weighted_three_le_seventy_two
      (p i) hboth.1
    have hj := genuine_capacity_weighted_three_le_seventy_two
      (p j) hboth.2
    rcases hIndexCases i with rfl | rfl | rfl | rfl <;>
      rcases hIndexCases j with rfl | rfl | rfl | rfl <;>
        first | exact False.elim (hij rfl) | omega
  have hSmallExists : ∃ i : Fin 4, (p i).val ≤ 4 := by
    by_contra hn
    have hAllFive : ∀ i : Fin 4, 5 ≤ (p i).val := by
      intro i
      by_contra hni
      exact hn ⟨i, by omega⟩
    have hc0 := genuine_capacity_five_to_six_le_forty (p 0) (hAllFive 0)
    have hc1 := genuine_capacity_five_to_six_le_forty (p 1) (hAllFive 1)
    have hc2 := genuine_capacity_five_to_six_le_forty (p 2) (hAllFive 2)
    have hc3 := genuine_capacity_five_to_six_le_forty (p 3) (hAllFive 3)
    have hc := hCapacity
    simp only [Fin.sum_univ_four] at hc
    omega
  by_cases hHasThree : ∃ i : Fin 4, (p i).val = 3
  · obtain ⟨i, hiThree⟩ := hHasThree
    refine ⟨i, by omega, ?_⟩
    intro j hji
    by_contra hjNot
    have hjThree : (p j).val = 3 := by
      have := hAllThree j
      omega
    exact hAtMostOneThree i j (Ne.symm hji) ⟨hiThree, hjThree⟩
  · obtain ⟨i, hiSmall⟩ := hSmallExists
    refine ⟨i, hiSmall, ?_⟩
    intro j _hji
    have hgj := hAllThree j
    have hnThree : (p j).val ≠ 3 := by
      intro hThree
      exact hHasThree ⟨j, hThree⟩
    omega

-- C17ActualSixDHasOmittedPointInSmallRow
theorem genuine_six_D_has_point_outside_row_of_occupancy_le_four
    (D : Finset Point) (row : Block)
    (hSix : D.card = 6)
    (hSmall : (D.filter (fun delta => delta ∈ row)).card ≤ 4) :
    ∃ delta ∈ D, delta ∉ row := by
  classical
  by_contra hn
  push_neg at hn
  have hFiltered :
      D.filter (fun delta => delta ∈ row) = D := by
    ext delta
    simp only [Finset.mem_filter]
    constructor
    · exact And.left
    · intro hd
      exact ⟨hd, hn delta hd⟩
  rw [hFiltered, hSix] at hSmall
  omega

-- C17ActualOmittedDPointThreeRowsCrossPairs
theorem real_omitted_D_point_forces_ABC_cross_pairs_on_other_rows
    (A B C D : Finset Point) (rows : Fin 4 → Block)
    (hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ t : Fin 4,
        delta ∈ rows t ∧ u ∈ rows t ∧ v ∈ rows t)
    (hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ t : Fin 4,
        delta ∈ rows t ∧ u ∈ rows t ∧ v ∈ rows t)
    (hBCCover : ∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ t : Fin 4,
        delta ∈ rows t ∧ u ∈ rows t ∧ v ∈ rows t)
    (delta : Point) (hd : delta ∈ D)
    (i : Fin 4) (hNot : delta ∉ rows i) :
    (∀ u ∈ A, ∀ v ∈ B,
      ∃ t ∈ (Finset.univ : Finset (Fin 4)).erase i,
        u ∈ rows t ∧ v ∈ rows t) ∧
    (∀ u ∈ A, ∀ v ∈ C,
      ∃ t ∈ (Finset.univ : Finset (Fin 4)).erase i,
        u ∈ rows t ∧ v ∈ rows t) ∧
    (∀ u ∈ B, ∀ v ∈ C,
      ∃ t ∈ (Finset.univ : Finset (Fin 4)).erase i,
        u ∈ rows t ∧ v ∈ rows t) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨t, hdelta, htu, htv⟩ := hABCover delta hd u hu v hv
    have hne : t ≠ i := by
      intro heq
      exact hNot (heq ▸ hdelta)
    exact ⟨t, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩,
      htu, htv⟩
  · intro u hu v hv
    obtain ⟨t, hdelta, htu, htv⟩ := hACCover delta hd u hu v hv
    have hne : t ≠ i := by
      intro heq
      exact hNot (heq ▸ hdelta)
    exact ⟨t, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩,
      htu, htv⟩
  · intro u hu v hv
    obtain ⟨t, hdelta, htu, htv⟩ := hBCCover delta hd u hu v hv
    have hne : t ≠ i := by
      intro heq
      exact hNot (heq ▸ hdelta)
    exact ⟨t, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ t⟩,
      htu, htv⟩

-- C17FinFourEraseABCIncidenceUpperSixteen
theorem fin_four_erase_ABC_incidence_le_sixteen
    (p q : Fin 4 → ℕ)
    (hTen : ∀ j : Fin 4, p j + q j = 10)
    (hDTotal : 18 ≤ ∑ j : Fin 4, p j)
    (i : Fin 4) (hi : p i ≤ 4) :
    (∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, q j) ≤ 16 := by
  classical
  have hSumTen : (∑ j : Fin 4, (p j + q j)) = 40 := by
    calc
      (∑ j : Fin 4, (p j + q j)) =
          ∑ j : Fin 4, (10 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact hTen j
      _ = 40 := by norm_num [Fin.sum_univ_four]
  have hBoth :
      (∑ j : Fin 4, p j) + (∑ j : Fin 4, q j) = 40 := by
    simpa only [Finset.sum_add_distrib] using hSumTen
  have hErase :
      (∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, q j) +
        q i = ∑ j : Fin 4, q j := by
    simpa only using
      (Finset.sum_erase_add
        (Finset.univ : Finset (Fin 4)) q
        (Finset.mem_univ i))
  have hiTen := hTen i
  omega

-- C17ThreeSmallRowsVertexAtLeastTwice
theorem three_small_rows_force_vertex_occurs_twice
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (indices : Finset ι) (rows : ι → Finset α)
    (u : α) (neighbors : Finset α)
    (hSix : neighbors.card = 6)
    (hNot : u ∉ neighbors)
    (hSize : ∀ i ∈ indices, (rows i).card ≤ 6)
    (hCover : ∀ v ∈ neighbors,
      ∃ i ∈ indices, u ∈ rows i ∧ v ∈ rows i) :
    2 ≤ (indices.filter (fun i => u ∈ rows i)).card := by
  classical
  let support := indices.filter (fun i => u ∈ rows i)
  have hPositive : support.Nonempty := by
    have hSixPos : 0 < neighbors.card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hSixPos
    obtain ⟨i, hii, hui, _⟩ := hCover v hv
    exact ⟨i, Finset.mem_filter.mpr ⟨hii, hui⟩⟩
  obtain ⟨i, hi⟩ := hPositive
  have hiInd : i ∈ indices := (Finset.mem_filter.mp hi).1
  have hiRow : u ∈ rows i := (Finset.mem_filter.mp hi).2
  by_contra hNotTwice
  have hSmall : support.card ≤ 1 := by
    change ¬ 2 ≤ support.card at hNotTwice
    omega
  have hSingle : support = {i} := by
    have hSub : ({i} : Finset ι) ⊆ support := by
      simpa using hi
    exact (Finset.eq_of_subset_of_card_le hSub
      (by simpa using hSmall)).symm
  have hEveryNeighbour : neighbors ⊆ rows i := by
    intro v hv
    obtain ⟨j, hjInd, huj, hvj⟩ := hCover v hv
    have hj : j ∈ support :=
      Finset.mem_filter.mpr ⟨hjInd, huj⟩
    have hji : j = i := by
      simpa [hSingle] using hj
    simpa [hji] using hvj
  have hSeven : (insert u neighbors).card = 7 := by
    rw [Finset.card_insert_of_notMem hNot]
    omega
  have hSub : insert u neighbors ⊆ rows i := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvN
    · exact hiRow
    · exact hEveryNeighbour hvN
  have hBound := Finset.card_le_card hSub
  have hCap := hSize i hiInd
  omega

-- C17RealThreeABCGroupsSixNeighbours
theorem real_three_ABC_groups_have_six_cross_neighbours
    (A B C : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3) (hC : C.card = 3)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (∀ p ∈ A, (B ∪ C).card = 6 ∧ p ∉ B ∪ C) ∧
    (∀ p ∈ B, (A ∪ C).card = 6 ∧ p ∉ A ∪ C) ∧
    (∀ p ∈ C, (A ∪ B).card = 6 ∧ p ∉ A ∪ B) := by
  classical
  have hBC6 : (B ∪ C).card = 6 := by
    rw [Finset.card_union_of_disjoint hBC, hB, hC]
  have hAC6 : (A ∪ C).card = 6 := by
    rw [Finset.card_union_of_disjoint hAC, hA, hC]
  have hAB6 : (A ∪ B).card = 6 := by
    rw [Finset.card_union_of_disjoint hAB, hA, hB]
  refine ⟨?_, ?_, ?_⟩
  · intro p hpA
    refine ⟨hBC6, ?_⟩
    intro hpBC
    rcases Finset.mem_union.mp hpBC with hpB | hpC
    · exact (Finset.disjoint_left.mp hAB) hpA hpB
    · exact (Finset.disjoint_left.mp hAC) hpA hpC
  · intro p hpB
    refine ⟨hAC6, ?_⟩
    intro hpAC
    rcases Finset.mem_union.mp hpAC with hpA | hpC
    · exact (Finset.disjoint_left.mp hAB) hpA hpB
    · exact (Finset.disjoint_left.mp hBC) hpB hpC
  · intro p hpC
    refine ⟨hAB6, ?_⟩
    intro hpAB
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · exact (Finset.disjoint_left.mp hAC) hpA hpC
    · exact (Finset.disjoint_left.mp hBC) hpB hpC

-- C17RealThreeGroupSmallRowsEachABCVertexTwice
theorem real_three_group_small_rows_force_each_ABC_point_twice
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (rows : ι → Finset Point)
    (A B C : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hABdisj : Disjoint A B) (hACdisj : Disjoint A C)
    (hBCdisj : Disjoint B C)
    (hSize : ∀ i ∈ I, (rows i).card ≤ 6)
    (hABCover : ∀ u ∈ A, ∀ v ∈ B,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (hACCover : ∀ u ∈ A, ∀ v ∈ C,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (hBCCover : ∀ u ∈ B, ∀ v ∈ C,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (u : Point) (hu : u ∈ ((A ∪ B) ∪ C)) :
    2 ≤ (I.filter (fun i => u ∈ rows i)).card := by
  classical
  have hNeighbors := real_three_ABC_groups_have_six_cross_neighbours
    A B C hA hB hC hABdisj hACdisj hBCdisj
  rcases Finset.mem_union.mp hu with huAB | huC
  · rcases Finset.mem_union.mp huAB with huA | huB
    · obtain ⟨hSix, hNot⟩ := hNeighbors.1 u huA
      have hCover : ∀ v ∈ B ∪ C,
          ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvC
        · exact hABCover u huA v hvB
        · exact hACCover u huA v hvC
      exact three_small_rows_force_vertex_occurs_twice
        I rows u (B ∪ C) hSix hNot hSize hCover
    · obtain ⟨hSix, hNot⟩ := hNeighbors.2.1 u huB
      have hCover : ∀ v ∈ A ∪ C,
          ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvC
        · obtain ⟨i, hii, hvi, hui⟩ := hABCover v hvA u huB
          exact ⟨i, hii, hui, hvi⟩
        · exact hBCCover u huB v hvC
      exact three_small_rows_force_vertex_occurs_twice
        I rows u (A ∪ C) hSix hNot hSize hCover
  · obtain ⟨hSix, hNot⟩ := hNeighbors.2.2 u huC
    have hCover : ∀ v ∈ A ∪ B,
        ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvA | hvB
      · obtain ⟨i, hii, hvi, hui⟩ := hACCover v hvA u huC
        exact ⟨i, hii, hui, hvi⟩
      · obtain ⟨i, hii, hvi, hui⟩ := hBCCover v hvB u huC
        exact ⟨i, hii, hui, hvi⟩
    exact three_small_rows_force_vertex_occurs_twice
      I rows u (A ∪ B) hSix hNot hSize hCover

-- C17GenuineABCNineDoubleCount18
theorem genuine_nine_ABC_vertices_double_occurrence_forces_eighteen
    {ι : Type*} [DecidableEq ι]
    (ABC : Finset Point) (I : Finset ι) (rows : ι → Block)
    (hNine : ABC.card = 9)
    (hTwice : ∀ u ∈ ABC,
      2 ≤ (I.filter (fun i => u ∈ rows i)).card) :
    18 ≤ ∑ i ∈ I, (ABC.filter (fun u => u ∈ rows i)).card := by
  classical
  have hLeft : (∑ u ∈ ABC, (2 : ℕ)) ≤
      ∑ u ∈ ABC, (I.filter (fun i => u ∈ rows i)).card := by
    apply Finset.sum_le_sum
    intro u hu
    exact hTwice u hu
  have hLower : 18 ≤
      ∑ u ∈ ABC, (I.filter (fun i => u ∈ rows i)).card := by
    simpa [hNine] using hLeft
  have hDoubleCount :
      (∑ u ∈ ABC, (I.filter (fun i => u ∈ rows i)).card) =
      ∑ i ∈ I, (ABC.filter (fun u => u ∈ rows i)).card := by
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (r := fun (u : Point) (i : ι) => u ∈ rows i)
        (s := ABC) (t := I))
  rw [hDoubleCount] at hLower
  exact hLower

-- C17GenuineSmallABCRows18vs16Impossible
theorem genuine_small_ABC_rows_18_vs_16_impossible
    {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (rows : ι → Finset Point)
    (A B C : Finset Point)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3)
    (hABdisj : Disjoint A B) (hACdisj : Disjoint A C)
    (hBCdisj : Disjoint B C)
    (hSize : ∀ i ∈ I, (rows i).card ≤ 6)
    (hABCover : ∀ u ∈ A, ∀ v ∈ B,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (hACCover : ∀ u ∈ A, ∀ v ∈ C,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (hBCCover : ∀ u ∈ B, ∀ v ∈ C,
      ∃ i ∈ I, u ∈ rows i ∧ v ∈ rows i)
    (hCap : (∑ i ∈ I, (rows i).card) ≤ 16) :
    False := by
  classical
  let ABC : Finset Point := ((A ∪ B) ∪ C)
  have hNine : ABC.card = 9 :=
    real_ABC_three_groups_total_nine
      A B C hA hB hC hABdisj hACdisj hBCdisj
  have hTwice : ∀ u ∈ ABC,
      2 ≤ (I.filter (fun i => u ∈ rows i)).card := by
    intro u hu
    exact real_three_group_small_rows_force_each_ABC_point_twice
      I rows A B C hA hB hC
      hABdisj hACdisj hBCdisj
      hSize hABCover hACCover hBCCover u hu
  have h18 :
      18 ≤ ∑ i ∈ I, (ABC.filter (fun p => p ∈ rows i)).card :=
    genuine_nine_ABC_vertices_double_occurrence_forces_eighteen
      ABC I rows hNine hTwice
  have hFilterLe :
      (∑ i ∈ I, (ABC.filter (fun p => p ∈ rows i)).card) ≤
      (∑ i ∈ I, (rows i).card) := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.card_le_card
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  omega

-- C17ActualFourRowsHighSupportImpossible
theorem actual_four_residual_rows_high_support_impossible
    (free A B C D : Finset Point) (rows : Fin 4 → Block)
    (hA : A.card = 3) (hB : B.card = 3)
    (hC : C.card = 3) (hD : D.card = 6)
    (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C)
    (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hCD : Disjoint C D)
    (hPart : (((A ∪ B) ∪ C) ∪ D) = free)
    (hTen : ∀ j : Fin 4,
      (free.filter (fun z => z ∈ rows j)).card = 10)
    (hABCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ B,
      ∃ j : Fin 4, delta ∈ rows j ∧ u ∈ rows j ∧ v ∈ rows j)
    (hACCover : ∀ delta ∈ D, ∀ u ∈ A, ∀ v ∈ C,
      ∃ j : Fin 4, delta ∈ rows j ∧ u ∈ rows j ∧ v ∈ rows j)
    (hBCCover : ∀ delta ∈ D, ∀ u ∈ B, ∀ v ∈ C,
      ∃ j : Fin 4, delta ∈ rows j ∧ u ∈ rows j ∧ v ∈ rows j)
    (hCap : 162 ≤ ∑ j : Fin 4,
      shared4ResidualCapacity (D.filter (fun z => z ∈ rows j)).card)
    (hDTotal : 18 ≤ ∑ j : Fin 4,
      (D.filter (fun z => z ∈ rows j)).card) :
    False := by
  classical
  let ABC : Finset Point := ((A ∪ B) ∪ C)
  let pNat : Fin 4 → ℕ :=
    fun j => (D.filter (fun z => z ∈ rows j)).card
  let qNat : Fin 4 → ℕ :=
    fun j => (ABC.filter (fun z => z ∈ rows j)).card
  let projected : Fin 4 → Finset Point :=
    fun j => ABC.filter (fun z => z ∈ rows j)
  have hDisj : Disjoint ABC D := by
    apply Finset.disjoint_left.mpr
    intro z hzABC hzD
    rcases Finset.mem_union.mp hzABC with hzAB | hzC
    · rcases Finset.mem_union.mp hzAB with hzA | hzB
      · exact (Finset.disjoint_left.mp hAD) hzA hzD
      · exact (Finset.disjoint_left.mp hBD) hzB hzD
    · exact (Finset.disjoint_left.mp hCD) hzC hzD
  have hTenRows : ∀ j : Fin 4, pNat j + qNat j = 10 := by
    intro j
    have hRow := real_residual_row_ABC_plus_D_occupancy_eq_ten
      free ABC D (rows j) hPart hDisj (hTen j)
    dsimp [pNat, qNat]
    omega
  let pFin : Fin 4 → Fin 7 := fun j =>
    ⟨pNat j, by
      have hSubset :
          D.filter (fun z => z ∈ rows j) ⊆ D :=
        Finset.filter_subset _ _
      have hBound := Finset.card_le_card hSubset
      dsimp [pNat]
      omega⟩
  have hCapFin : 162 ≤ ∑ j : Fin 4,
      shared4ResidualCapacity (pFin j).val := by
    simpa [pFin, pNat] using hCap
  have hTotalFin : 18 ≤ ∑ j : Fin 4, (pFin j).val := by
    simpa [pFin, pNat] using hDTotal
  obtain ⟨i, hiSmall, hOthers⟩ :=
    shared4_high_support_unsorted_has_distinguished_small_D_row
      pFin hTotalFin hCapFin
  have hiNat : pNat i ≤ 4 := by
    change pNat i ≤ 4 at hiSmall
    exact hiSmall
  have hOthersNat : ∀ j : Fin 4, j ≠ i → 4 ≤ pNat j := by
    intro j hne
    have hj := hOthers j hne
    change 4 ≤ pNat j at hj
    exact hj
  obtain ⟨delta, hd, hdeltaNot⟩ :=
    genuine_six_D_has_point_outside_row_of_occupancy_le_four
      D (rows i) hD hiNat
  obtain ⟨hABPairs, hACPairs, hBCPairs⟩ :=
    real_omitted_D_point_forces_ABC_cross_pairs_on_other_rows
      A B C D rows hABCover hACCover hBCCover
      delta hd i hdeltaNot
  let I : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).erase i
  have hSize : ∀ j ∈ I, (projected j).card ≤ 6 := by
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hLarge := hOthersNat j hne
    have hjTen := hTenRows j
    change qNat j ≤ 6
    omega
  have hTotalNat : 18 ≤ ∑ j : Fin 4, pNat j := hDTotal
  have hInc16 : (∑ j ∈ I, (projected j).card) ≤ 16 := by
    change (∑ j ∈
      (Finset.univ : Finset (Fin 4)).erase i, qNat j) ≤ 16
    exact fin_four_erase_ABC_incidence_le_sixteen
      pNat qNat hTenRows hTotalNat i hiNat
  have hProjMember :
      ∀ z : Point, ∀ j : Fin 4,
        z ∈ ABC → z ∈ rows j → z ∈ projected j := by
    intro z j hzABC hzRow
    exact Finset.mem_filter.mpr ⟨hzABC, hzRow⟩
  have hASub : A ⊆ ABC := by
    intro z hz
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inl hz)))
  have hBSub : B ⊆ ABC := by
    intro z hz
    exact Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inr hz)))
  have hCSub : C ⊆ ABC := by
    intro z hz
    exact Finset.mem_union.mpr (Or.inr hz)
  have hABProjected : ∀ u ∈ A, ∀ v ∈ B,
      ∃ j ∈ I, u ∈ projected j ∧ v ∈ projected j := by
    intro u hu v hv
    obtain ⟨j, hj, hju, hjv⟩ := hABPairs u hu v hv
    exact ⟨j, hj,
      hProjMember u j (hASub hu) hju,
      hProjMember v j (hBSub hv) hjv⟩
  have hACProjected : ∀ u ∈ A, ∀ v ∈ C,
      ∃ j ∈ I, u ∈ projected j ∧ v ∈ projected j := by
    intro u hu v hv
    obtain ⟨j, hj, hju, hjv⟩ := hACPairs u hu v hv
    exact ⟨j, hj,
      hProjMember u j (hASub hu) hju,
      hProjMember v j (hCSub hv) hjv⟩
  have hBCProjected : ∀ u ∈ B, ∀ v ∈ C,
      ∃ j ∈ I, u ∈ projected j ∧ v ∈ projected j := by
    intro u hu v hv
    obtain ⟨j, hj, hju, hjv⟩ := hBCPairs u hu v hv
    exact ⟨j, hj,
      hProjMember u j (hBSub hu) hju,
      hProjMember v j (hCSub hv) hjv⟩
  exact genuine_small_ABC_rows_18_vs_16_impossible
    I projected A B C hA hB hC hAB hAC hBC
    hSize hABProjected hACProjected hBCProjected hInc16

-- C17OriginalDegree8Shared4Impossible
theorem original_degree8_shared4_impossible
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hDegree : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    False := by
  classical
  obtain ⟨A, B, C, D, hA, hB, hC, hD,
    hAB, hAC, hBC, hAD, hBD, hCD,
    hPart, rows, _hInj, hTen, hCover, hCapacity,
    _hDTripleSupport, hDTotal⟩ :=
    original_degree8_shared4_forces_D_support_three_and_sum_eighteen
      blocks hc x y hxy hDegree hFour
  obtain ⟨hABCover, hACCover, hBCCover⟩ :=
    real_all_162_demands_implies_AB_AC_BC_cover
      A B C D rows hCover
  exact actual_four_residual_rows_high_support_impossible
    (originalShared4Free x y) A B C D rows
    hA hB hC hD hAB hAC hBC hAD hBD hCD hPart
    hTen hABCover hACCover hBCCover hCapacity hDTotal

-- C17Degree8AllFiveOriginalBridge
/-- If a degree-eight point has no codegree-four partner, all its
sixteen other codegrees equal five, because the sum is 80. -/
theorem original_degree8_no_four_forces_all_five
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x : Point)
    (hEight : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hNoFour : ∀ y : Point, x ≠ y →
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card ≠ 4) :
    ∀ y : Point, x ≠ y →
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 5 := by
  classical
  let others : Finset Point := (Finset.univ : Finset Point).erase x
  let cd : Point → Nat := fun y =>
    (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card
  have hOthersCard : others.card = 16 := by
    have h := Finset.card_erase_add_one (Finset.mem_univ x)
    change others.card + 1 = (Finset.univ : Finset Point).card at h
    have hc : (Finset.univ : Finset Point).card = 17 := by simp
    omega
  have hSum : (∑ y ∈ others, cd y) = 80 := by
    have hs := original_codegree_sum_ten_times_degree blocks hCover.1 x
    change (∑ y ∈ others, cd y) =
      10 * (blocks.filter (fun b => x ∈ b)).card at hs
    rw [hEight] at hs
    norm_num at hs
    exact hs
  have hFiveMin : ∀ y ∈ others, 5 ≤ cd y := by
    intro y hy
    have hDiff : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have h4 : 4 ≤ cd y :=
      original_cover_pair_codegree_at_least_four
        blocks hCover x y hDiff
    have hNot : cd y ≠ 4 := hNoFour y hDiff
    omega
  intro y hxy
  have hy : y ∈ others :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hOtherSum :
      (∑ q ∈ others.erase y, (5 : Nat)) ≤
      (∑ q ∈ others.erase y, cd q) := by
    apply Finset.sum_le_sum
    intro q hq
    exact hFiveMin q (Finset.mem_erase.mp hq).2
  have hCardRest : (others.erase y).card = 15 := by
    have h := Finset.card_erase_add_one hy
    omega
  have hRest75 : (∑ _ ∈ others.erase y, (5 : Nat)) = 75 := by
    simp [hCardRest]
  have hSplit : (∑ q ∈ others.erase y, cd q) + cd y = 80 := by
    have hs := Finset.sum_erase_add others cd hy
    omega
  have hLow : 5 ≤ cd y := hFiveMin y hy
  change cd y = 5
  omega

/-- An original cover with degree-eight x and all codegrees five contains
exactly eight actual x-rows. Each is a free-ten row on the other 16
points, each other point occurs exactly five times, and all free triples
are covered by these eight x-rows. No classification is presumed. -/
theorem original_degree8_allfive_eight_row_input
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x : Point)
    (hEight : (blocks.filter (fun b => x ∈ b)).card = 8)
    (hFive : ∀ y : Point, x ≠ y →
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 5) :
    let xRows := blocks.filter (fun b => x ∈ b)
    xRows.card = 8 ∧
    (∀ b ∈ xRows, (b.erase x).card = 10) ∧
    (∀ y : Point, x ≠ y →
      (xRows.filter (fun b => y ∈ b)).card = 5) ∧
    (∀ t : Finset Point, t.card = 3 → x ∉ t →
      ∃ b ∈ xRows, t ⊆ b) := by
  classical
  dsimp
  refine ⟨hEight, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨hbBlocks, hxb⟩ := Finset.mem_filter.mp hb
    have hSize : b.card = 11 := hCover.1 b hbBlocks
    have hErase := Finset.card_erase_add_one hxb
    omega
  · intro y hxy
    have hEq :
        (blocks.filter (fun b => x ∈ b)).filter (fun b => y ∈ b) =
          blocks.filter (fun b => x ∈ b ∧ y ∈ b) := by
      ext b
      simp [and_assoc]
    rw [hEq]
    exact hFive y hxy
  · intro t h3 hxNot
    have hQuad : (insert x t).card = 4 := by
      rw [Finset.card_insert_of_notMem hxNot]
      omega
    obtain ⟨b, hb, hSub⟩ := hCover.2 (insert x t) hQuad
    have hxMem : x ∈ b := hSub (Finset.mem_insert_self x t)
    have hSubT : t ⊆ b := by
      intro p hp
      exact hSub (Finset.mem_insert_of_mem hp)
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hxMem⟩, hSubT⟩

/-- Genuine full mathematical case split for a degree-eight point:
either an actual shared-four partner exists, or all sixteen other
pair codegrees are exactly five. No computational classification assumed. -/
theorem original_degree8_four_or_allfive_dichotomy
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x : Point)
    (hEight : (blocks.filter (fun b => x ∈ b)).card = 8) :
    (∃ y : Point, x ≠ y ∧
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4) ∨
    (∀ y : Point, x ≠ y →
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 5) := by
  classical
  by_cases hExists :
      ∃ y : Point, x ≠ y ∧
        (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4
  · exact Or.inl hExists
  · right
    exact original_degree8_no_four_forces_all_five
      blocks hCover x hEight
      (by
        intro y hxy hFour
        exact hExists ⟨y, hxy, hFour⟩)

-- C17OriginalDegree8ForcesAllFive
theorem original_degree8_forces_all_pair_codegrees_five
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x : Point)
    (hEight : (blocks.filter (fun b => x ∈ b)).card = 8) :
    ∀ y : Point, x ≠ y →
      (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 5 := by
  apply original_degree8_no_four_forces_all_five
    blocks hc x hEight
  intro y hxy hFour
  have hShared : (originalShared4Rows blocks x y).card = 4 := by
    simpa only [originalShared4Rows] using hFour
  exact original_degree8_shared4_impossible
    blocks hc x y hxy hEight hShared



end C17_11_4

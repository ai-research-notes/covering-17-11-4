module

public import Covering17.C17CoverSpec
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

/-! Common geometry for the four blocks through a pair of points. -/

namespace C17_11_4

-- C17AbstractPairCoverDoubleCount
theorem abstract_pair_cover_point_needs_two
    {P R : Type*}
    (free : Finset P) (rows : Finset R) (contains : R → P → Prop)
    [∀ r : R, DecidablePred (contains r)]
    (hFree : free.card = 15)
    (hRows : ∀ r ∈ rows, (free.filter (fun p => contains r p)).card ≤ 9)
    (hPairs : ∀ p ∈ free, ∀ q ∈ free, p ≠ q →
      ∃ r ∈ rows, contains r p ∧ contains r q)
    (p : P) (hp : p ∈ free) :
    2 ≤ (rows.filter (fun r => contains r p)).card := by
  classical
  have hOther : ∃ q ∈ free, q ≠ p := by
    by_contra h
    have hSmall : free ⊆ ({p} : Finset P) := by
      intro q hq
      have heq : q = p := by
        by_contra hne
        exact h ⟨q, hq, hne⟩
      simp [heq]
    have hBound : free.card ≤ ({p} : Finset P).card :=
      Finset.card_le_card hSmall
    simp [hFree] at hBound
  obtain ⟨q, hq, hqp⟩ := hOther
  obtain ⟨r, hr, hpr, _⟩ := hPairs p hp q hq hqp.symm
  let incident : Finset R := rows.filter (fun s => contains s p)
  have hrInc : r ∈ incident := Finset.mem_filter.mpr ⟨hr, hpr⟩
  by_contra hNot
  have hSmall : incident.card ≤ 1 := by
    change ¬ 2 ≤ incident.card at hNot
    omega
  have hSubOne : ({r} : Finset R) ⊆ incident := by
    simpa using hrInc
  have hSingleton : incident = {r} := by
    exact (Finset.eq_of_subset_of_card_le hSubOne (by simpa using hSmall)).symm
  have hContain : free ⊆ free.filter (fun t => contains r t) := by
    intro t ht
    refine Finset.mem_filter.mpr ⟨ht, ?_⟩
    by_cases htp : t = p
    · simpa [htp] using hpr
    · have hpt : p ≠ t := by
        intro hEq
        exact htp hEq.symm
      obtain ⟨r', hr', hpr', htr'⟩ := hPairs p hp t ht hpt
      have hr'Inc : r' ∈ incident := Finset.mem_filter.mpr ⟨hr', hpr'⟩
      have hEq : r' = r := by
        simpa [hSingleton] using hr'Inc
      simpa [hEq] using htr'
  have h15 : free.card ≤ (free.filter (fun t => contains r t)).card :=
    Finset.card_le_card hContain
  have h9 := hRows r hr
  omega

theorem abstract_pair_cover_needs_four
    {P R : Type*}
    (free : Finset P) (rows : Finset R) (contains : R → P → Prop)
    [∀ r : R, DecidablePred (contains r)]
    (hFree : free.card = 15)
    (hRows : ∀ r ∈ rows, (free.filter (fun p => contains r p)).card ≤ 9)
    (hPairs : ∀ p ∈ free, ∀ q ∈ free, p ≠ q →
      ∃ r ∈ rows, contains r p ∧ contains r q) :
    4 ≤ rows.card := by
  classical
  let rel : P → R → Prop := fun p r => contains r p
  have hBelow : ∀ p ∈ free, 2 ≤ (rows.bipartiteAbove rel p).card := by
    intro p hp
    change 2 ≤ (rows.filter (fun r => contains r p)).card
    exact abstract_pair_cover_point_needs_two
      free rows contains hFree hRows hPairs p hp
  have hAbove : ∀ r ∈ rows, (free.bipartiteBelow rel r).card ≤ 9 := by
    intro r hr
    change (free.filter (fun p => contains r p)).card ≤ 9
    exact hRows r hr
  have hInequality : free.card * 2 ≤ rows.card * 9 :=
    Finset.card_mul_le_card_mul rel hBelow hAbove
  rw [hFree] at hInequality
  omega

-- C17OriginalShared4GenuineGeometry
def originalShared4Free (x y : Point) : Finset Point :=
  ((Finset.univ : Finset Point).erase x).erase y

def originalShared4Rows (blocks : Finset Block) (x y : Point) : Finset Block :=
  blocks.filter (fun b => x ∈ b ∧ y ∈ b)

/-- An actual pair with codegree exactly four produces four actual rows,
each containing exactly nine of the fifteen free points, and together
covering all free unordered pairs. Nothing about the original 14-block
upper bound or a computational certificate is assumed. -/
theorem original_shared4_genuine_free_geometry
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    (originalShared4Free x y).card = 15 ∧
    (originalShared4Rows blocks x y).card = 4 ∧
    (∀ b ∈ originalShared4Rows blocks x y,
      ((originalShared4Free x y).filter (fun p => p ∈ b)).card = 9) ∧
    (∀ u ∈ originalShared4Free x y,
      ∀ v ∈ originalShared4Free x y, u ≠ v →
        ∃ b ∈ originalShared4Rows blocks x y, u ∈ b ∧ v ∈ b) := by
  classical
  have hyErase : y ∈ (Finset.univ : Finset Point).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hEraseX : ((Finset.univ : Finset Point).erase x).card + 1 =
      (Finset.univ : Finset Point).card :=
    Finset.card_erase_add_one (Finset.mem_univ x)
  have hEraseY : (originalShared4Free x y).card + 1 =
      ((Finset.univ : Finset Point).erase x).card :=
    Finset.card_erase_add_one hyErase
  have hUniv : (Finset.univ : Finset Point).card = 17 := by simp
  have hFreeCard : (originalShared4Free x y).card = 15 := by omega
  refine ⟨hFreeCard, hFour, ?_, ?_⟩
  · intro b hb
    obtain ⟨hbBlocks, ⟨hxb, hyb⟩⟩ :
        b ∈ blocks ∧ (x ∈ b ∧ y ∈ b) :=
      Finset.mem_filter.mp hb
    have hSize : b.card = 11 := hCover.1 b hbBlocks
    have hyInErase : y ∈ b.erase x :=
      Finset.mem_erase.mpr ⟨hxy.symm, hyb⟩
    have hEraseB1 : (b.erase x).card + 1 = b.card :=
      Finset.card_erase_add_one hxb
    have hEraseB2 : ((b.erase x).erase y).card + 1 = (b.erase x).card :=
      Finset.card_erase_add_one hyInErase
    have hFreeInBlock :
        (originalShared4Free x y).filter (fun p => p ∈ b) =
          (b.erase x).erase y := by
      ext p
      simp [originalShared4Free, Finset.mem_erase,
        and_assoc, and_left_comm, and_comm]
    rw [hFreeInBlock]
    omega
  · intro u hu v hv huv
    have huNoY : u ≠ y := (Finset.mem_erase.mp hu).1
    have huNoX : u ≠ x :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    have hvNoY : v ≠ y := (Finset.mem_erase.mp hv).1
    have hvNoX : v ≠ x :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    have hNoX : x ∉ ({y, u, v} : Finset Point) := by
      simp [hxy, huNoX.symm, hvNoX.symm]
    have hNoY : y ∉ ({u, v} : Finset Point) := by
      simp [huNoY.symm, hvNoY.symm]
    have hNoU : u ∉ ({v} : Finset Point) := by simp [huv]
    have hQuad : ({x, y, u, v} : Finset Point).card = 4 := by
      rw [Finset.card_insert_of_notMem hNoX,
          Finset.card_insert_of_notMem hNoY,
          Finset.card_insert_of_notMem hNoU]
      simp
    obtain ⟨b, hb, hSub⟩ := hCover.2 {x, y, u, v} hQuad
    have hxb : x ∈ b := hSub (by simp)
    have hyb : y ∈ b := hSub (by simp)
    have hub : u ∈ b := hSub (by simp)
    have hvb : v ∈ b := hSub (by simp)
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, ⟨hxb, hyb⟩⟩, hub, hvb⟩

/-- A genuine original shared-four system contains every free point
in at least two common rows; derives from actual ValidCover pair coverage. -/
theorem original_shared4_every_free_point_in_two_rows
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4)
    (p : Point) (hp : p ∈ originalShared4Free x y) :
    2 ≤ ((originalShared4Rows blocks x y).filter
      (fun b => p ∈ b)).card := by
  classical
  obtain ⟨hFree, _, hSizes, hPairs⟩ :=
    original_shared4_genuine_free_geometry blocks hCover x y hxy hFour
  exact abstract_pair_cover_point_needs_two
    (originalShared4Free x y) (originalShared4Rows blocks x y)
    (fun b p => p ∈ b)
    hFree
    (by
      intro b hb
      exact le_of_eq (hSizes b hb))
    hPairs p hp

/-- As there are exactly four common rows, every free point is
OMITTED by at most two. This yields the geometric mask size bound
without asserting the 3+3+3+6 normal form prematurely. -/
theorem original_shared4_free_point_omitted_at_most_two
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4)
    (p : Point) (hp : p ∈ originalShared4Free x y) :
    ((originalShared4Rows blocks x y).filter
      (fun b => p ∉ b)).card ≤ 2 := by
  classical
  have hTwo := original_shared4_every_free_point_in_two_rows
    blocks hCover x y hxy hFour p hp
  have hBoth :=
    Finset.card_filter_add_card_filter_not
      (s := originalShared4Rows blocks x y)
      (fun b : Block => p ∈ b)
  omega

/-- Two distinct free vertices always have a shared common row
which omits NEITHER of them. In omission-mask language, the union of
their omission subsets is strictly smaller than the four-row set. -/
theorem original_shared4_omission_masks_cannot_fill_four
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4)
    (u v : Point)
    (hu : u ∈ originalShared4Free x y)
    (hv : v ∈ originalShared4Free x y) (huv : u ≠ v) :
    ¬ originalShared4Rows blocks x y ⊆
      ((originalShared4Rows blocks x y).filter (fun b => u ∉ b)) ∪
      ((originalShared4Rows blocks x y).filter (fun b => v ∉ b)) := by
  classical
  intro hAll
  obtain ⟨_, _, _, hPairs⟩ :=
    original_shared4_genuine_free_geometry blocks hCover x y hxy hFour
  obtain ⟨b, hb, hub, hvb⟩ := hPairs u hu v hv huv
  have hbUnion := Finset.mem_union.mp (hAll hb)
  rcases hbUnion with hbLeft | hbRight
  · exact (Finset.mem_filter.mp hbLeft).2 hub
  · exact (Finset.mem_filter.mp hbRight).2 hvb

-- C17OriginalShared4IndexedRows
theorem original_shared4_has_four_indexed_rows
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ indexed : Fin 4 → Block,
      Function.Injective indexed ∧
      (∀ i : Fin 4, indexed i ∈ originalShared4Rows blocks x y) ∧
      (∀ b ∈ originalShared4Rows blocks x y,
        ∃ i : Fin 4, indexed i = b) ∧
      (∀ i : Fin 4,
        ((originalShared4Free x y).filter
          (fun p => p ∈ indexed i)).card = 9) ∧
      (∀ u ∈ originalShared4Free x y,
        ∀ v ∈ originalShared4Free x y, u ≠ v →
          ∃ i : Fin 4, u ∈ indexed i ∧ v ∈ indexed i) := by
  classical
  let R : Finset Block := originalShared4Rows blocks x y
  have hCard : R.card = 4 := hFour
  have hTypeCard : Fintype.card (↥R) = 4 := by
    simpa using hCard
  let e : Fin 4 ≃ ↥R :=
    (Fintype.equivFinOfCardEq hTypeCard).symm
  let indexed : Fin 4 → Block := fun i => (e i).val
  obtain ⟨_, _, hNine, hPairs⟩ :=
    original_shared4_genuine_free_geometry
      blocks hCover x y hxy hFour
  refine ⟨indexed, ?_, ?_, ?_, ?_, ?_⟩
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
    exact hNine (indexed i) (e i).property
  · intro u hu v hv huv
    obtain ⟨b, hb, hub, hvb⟩ := hPairs u hu v hv huv
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    have hIb : indexed i = b := congrArg Subtype.val hi
    refine ⟨i, ?_, ?_⟩
    · simpa [hIb] using hub
    · simpa [hIb] using hvb

-- C17OriginalShared4OppositeMasks
def shared4OmittedMask (indexed : Fin 4 → Block) (p : Point) :
    Finset (Fin 4) :=
  (Finset.univ : Finset (Fin 4)).filter (fun i => p ∉ indexed i)

def shared4MaskCount (free : Finset Point) (indexed : Fin 4 → Block)
    (s : Finset (Fin 4)) : ℕ :=
  (free.filter (fun p => shared4OmittedMask indexed p = s)).card

/-- Every two distinct free points have a common row, so their
sets of missing row indices cannot jointly occupy all four indices. -/
theorem shared4_no_two_masks_cover_all_rows
    (free : Finset Point) (indexed : Fin 4 → Block)
    (hPairs : ∀ u ∈ free, ∀ v ∈ free, u ≠ v →
      ∃ i : Fin 4, u ∈ indexed i ∧ v ∈ indexed i)
    (u v : Point) (hu : u ∈ free) (hv : v ∈ free)
    (huv : u ≠ v) :
    shared4OmittedMask indexed u ∪ shared4OmittedMask indexed v ≠
      (Finset.univ : Finset (Fin 4)) := by
  intro hFull
  obtain ⟨i, hui, hvi⟩ := hPairs u hu v hv huv
  have hi : i ∈
      shared4OmittedMask indexed u ∪ shared4OmittedMask indexed v := by
    rw [hFull]
    exact Finset.mem_univ i
  rcases Finset.mem_union.mp hi with hUi | hVi
  · exact (Finset.mem_filter.mp hUi).2 hui
  · exact (Finset.mem_filter.mp hVi).2 hvi

/-- Different complementary omission-mask classes cannot both
contain points if every free pair is actually covered. -/
theorem shared4_complementary_mask_counts_excluded
    (free : Finset Point) (indexed : Fin 4 → Block)
    (hPairs : ∀ u ∈ free, ∀ v ∈ free, u ≠ v →
      ∃ i : Fin 4, u ∈ indexed i ∧ v ∈ indexed i)
    (s t : Finset (Fin 4))
    (hDiff : s ≠ t)
    (hFull : s ∪ t = (Finset.univ : Finset (Fin 4))) :
    shared4MaskCount free indexed s = 0 ∨
      shared4MaskCount free indexed t = 0 := by
  classical
  by_contra hNot
  have hNonS : shared4MaskCount free indexed s ≠ 0 := by
    intro hs
    exact hNot (Or.inl hs)
  have hNonT : shared4MaskCount free indexed t ≠ 0 := by
    intro ht
    exact hNot (Or.inr ht)
  have hPosS : 0 < shared4MaskCount free indexed s := Nat.pos_of_ne_zero hNonS
  have hPosT : 0 < shared4MaskCount free indexed t := Nat.pos_of_ne_zero hNonT
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hPosS
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hPosT
  have huFree : u ∈ free := (Finset.mem_filter.mp hu).1
  have hvFree : v ∈ free := (Finset.mem_filter.mp hv).1
  have huMask : shared4OmittedMask indexed u = s :=
    (Finset.mem_filter.mp hu).2
  have hvMask : shared4OmittedMask indexed v = t :=
    (Finset.mem_filter.mp hv).2
  have huv : u ≠ v := by
    intro heq
    have hSame : s = t := huMask.symm.trans (by simpa [heq] using hvMask)
    exact hDiff hSame
  have hNo := shared4_no_two_masks_cover_all_rows
    free indexed hPairs u v huFree hvFree huv
  apply hNo
  rw [huMask, hvMask]
  exact hFull

/-- From the actual original ValidCover, obtain a faithfully indexed
four-row system and all THREE opposite two-mask exclusions.
These are the premises h01_23, h02_13 and h03_12 of the
already kernel-verified triangle arithmetic theorem. -/
theorem original_shared4_three_opposite_mask_constraints
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    ∃ indexed : Fin 4 → Block,
      (∀ i : Fin 4, indexed i ∈ originalShared4Rows blocks x y) ∧
      (∀ u ∈ originalShared4Free x y,
        ∀ v ∈ originalShared4Free x y, u ≠ v →
          ∃ i : Fin 4, u ∈ indexed i ∧ v ∈ indexed i) ∧
      (shared4MaskCount (originalShared4Free x y) indexed {0,1} = 0 ∨
       shared4MaskCount (originalShared4Free x y) indexed {2,3} = 0) ∧
      (shared4MaskCount (originalShared4Free x y) indexed {0,2} = 0 ∨
       shared4MaskCount (originalShared4Free x y) indexed {1,3} = 0) ∧
      (shared4MaskCount (originalShared4Free x y) indexed {0,3} = 0 ∨
       shared4MaskCount (originalShared4Free x y) indexed {1,2} = 0) := by
  classical
  obtain ⟨indexed, _, hRows, _, _, hPairs⟩ :=
    original_shared4_has_four_indexed_rows
      blocks hCover x y hxy hFour
  refine ⟨indexed, hRows, hPairs, ?_, ?_, ?_⟩
  · exact shared4_complementary_mask_counts_excluded
      (originalShared4Free x y) indexed hPairs {0,1} {2,3}
      (by decide) (by decide)
  · exact shared4_complementary_mask_counts_excluded
      (originalShared4Free x y) indexed hPairs {0,2} {1,3}
      (by decide) (by decide)
  · exact shared4_complementary_mask_counts_excluded
      (originalShared4Free x y) indexed hPairs {0,3} {1,2}
      (by decide) (by decide)

-- C17Shared4TrianglePartitionFromCounts
theorem shared4_three_triangle_classes_partition_free
    (free : Finset Point) (rows : Fin 4 → Block)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hFree : free.card = 15)
    (hS : shared4MaskCount free rows s = 3)
    (hT : shared4MaskCount free rows t = 3)
    (hU : shared4MaskCount free rows u = 3)
    (hD : (free.filter (fun p => p ∉ rows d)).card = 6)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hds : d ∉ s) (hdt : d ∉ t) (hdu : d ∉ u) :
    ∃ A B C D : Finset Point,
      A = free.filter (fun p => shared4OmittedMask rows p = s) ∧
      B = free.filter (fun p => shared4OmittedMask rows p = t) ∧
      C = free.filter (fun p => shared4OmittedMask rows p = u) ∧
      D = free.filter (fun p => p ∉ rows d) ∧
      A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
      (((A ∪ B) ∪ C) ∪ D) = free := by
  classical
  let A : Finset Point :=
    free.filter (fun p => shared4OmittedMask rows p = s)
  let B : Finset Point :=
    free.filter (fun p => shared4OmittedMask rows p = t)
  let C : Finset Point :=
    free.filter (fun p => shared4OmittedMask rows p = u)
  let D : Finset Point := free.filter (fun p => p ∉ rows d)

  have hAcard : A.card = 3 := hS
  have hBcard : B.card = 3 := hT
  have hCcard : C.card = 3 := hU
  have hDcard : D.card = 6 := hD

  have hClassDisjoint (v w : Finset (Fin 4)) (hvw : v ≠ w) :
      Disjoint (free.filter (fun p => shared4OmittedMask rows p = v))
        (free.filter (fun p => shared4OmittedMask rows p = w)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hv : shared4OmittedMask rows p = v :=
      (Finset.mem_filter.mp hp).2
    have hw : shared4OmittedMask rows p = w :=
      (Finset.mem_filter.mp hq).2
    exact hvw (hv.symm.trans hw)

  have hClassD (v : Finset (Fin 4)) (hdv : d ∉ v) :
      Disjoint (free.filter (fun p => shared4OmittedMask rows p = v)) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpD
    have hpMask : shared4OmittedMask rows p = v :=
      (Finset.mem_filter.mp hp).2
    have hpNot : p ∉ rows d := (Finset.mem_filter.mp hpD).2
    have hdMask : d ∈ shared4OmittedMask rows p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpNot⟩
    rw [hpMask] at hdMask
    exact hdv hdMask

  have hAB : Disjoint A B := hClassDisjoint s t hst
  have hAC : Disjoint A C := hClassDisjoint s u hsu
  have hBC : Disjoint B C := hClassDisjoint t u htu
  have hAD : Disjoint A D := hClassD s hds
  have hBD : Disjoint B D := hClassD t hdt
  have hCD : Disjoint C D := hClassD u hdu
  have hABC : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hpc
    rcases Finset.mem_union.mp hp with hpa | hpb
    · exact (Finset.disjoint_left.mp hAC) hpa hpc
    · exact (Finset.disjoint_left.mp hBC) hpb hpc
  have hABCD : Disjoint ((A ∪ B) ∪ C) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hpd
    rcases Finset.mem_union.mp hp with hpAB | hpC
    · rcases Finset.mem_union.mp hpAB with hpA | hpB
      · exact (Finset.disjoint_left.mp hAD) hpA hpd
      · exact (Finset.disjoint_left.mp hBD) hpB hpd
    · exact (Finset.disjoint_left.mp hCD) hpC hpd

  have hSubset : (((A ∪ B) ∪ C) ∪ D) ⊆ free := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpABC | hpD
    · rcases Finset.mem_union.mp hpABC with hpAB | hpC
      · rcases Finset.mem_union.mp hpAB with hpA | hpB
        · exact (Finset.mem_filter.mp hpA).1
        · exact (Finset.mem_filter.mp hpB).1
      · exact (Finset.mem_filter.mp hpC).1
    · exact (Finset.mem_filter.mp hpD).1
  have hCard : (((A ∪ B) ∪ C) ∪ D).card = 15 := by
    rw [Finset.card_union_of_disjoint hABCD,
      Finset.card_union_of_disjoint hABC,
      Finset.card_union_of_disjoint hAB]
    omega
  have hFull : (((A ∪ B) ∪ C) ∪ D) = free := by
    exact Finset.eq_of_subset_of_card_le hSubset (by omega)
  exact ⟨A, B, C, D, rfl, rfl, rfl, rfl,
    hAcard, hBcard, hCcard, hDcard,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull⟩

-- C17OriginalShared4IndexedSixOmissions
theorem original_shared4_indexed_six_omissions
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4)
    (rows : Fin 4 → Block)
    (hRows : ∀ i, rows i ∈ originalShared4Rows blocks x y)
    (i : Fin 4) :
    ((originalShared4Free x y).filter (fun p => p ∉ rows i)).card = 6 := by
  classical
  obtain ⟨h15, _, h9, _⟩ :=
    original_shared4_genuine_free_geometry blocks hc x y hxy h4
  have ha := h9 (rows i) (hRows i)
  have hb := Finset.card_filter_add_card_filter_not
    (s := originalShared4Free x y) (fun p : Point => p ∈ rows i)
  omega

-- C17Shared4ThreeMaskRowInequality
theorem shared4_three_mask_counts_le_row
    (free : Finset Point) (indexed : Fin 4 → Block)
    (i : Fin 4) (s t u : Finset (Fin 4))
    (his : i ∈ s) (hit : i ∈ t) (hiu : i ∈ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    shared4MaskCount free indexed s +
    shared4MaskCount free indexed t +
    shared4MaskCount free indexed u ≤
      (free.filter (fun p => p ∉ indexed i)).card := by
  classical
  let S := free.filter (fun p => shared4OmittedMask indexed p = s)
  let T := free.filter (fun p => shared4OmittedMask indexed p = t)
  let U := free.filter (fun p => shared4OmittedMask indexed p = u)
  have hDisj (a b : Finset (Fin 4)) (hab : a ≠ b) :
      Disjoint (free.filter (fun p => shared4OmittedMask indexed p = a))
        (free.filter (fun p => shared4OmittedMask indexed p = b)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hab ((Finset.mem_filter.mp hp).2.symm.trans
      (Finset.mem_filter.mp hq).2)
  have hST : Disjoint S T := hDisj s t hst
  have hSU : Disjoint S U := hDisj s u hsu
  have hTU : Disjoint T U := hDisj t u htu
  have hSTU : Disjoint (S ∪ T) U := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases Finset.mem_union.mp hp with hpS | hpT
    · exact (Finset.disjoint_left.mp hSU) hpS hq
    · exact (Finset.disjoint_left.mp hTU) hpT hq
  have hSub : (S ∪ T) ∪ U ⊆
      free.filter (fun p => p ∉ indexed i) := by
    intro p hp
    have hOcc : p ∈ free ∧ i ∈ shared4OmittedMask indexed p := by
      rcases Finset.mem_union.mp hp with hpST | hpU
      · rcases Finset.mem_union.mp hpST with hpS | hpT
        · obtain ⟨hf, he⟩ := Finset.mem_filter.mp hpS
          exact ⟨hf, he.symm ▸ his⟩
        · obtain ⟨hf, he⟩ := Finset.mem_filter.mp hpT
          exact ⟨hf, he.symm ▸ hit⟩
      · obtain ⟨hf, he⟩ := Finset.mem_filter.mp hpU
        exact ⟨hf, he.symm ▸ hiu⟩
    exact Finset.mem_filter.mpr
      ⟨hOcc.1, (Finset.mem_filter.mp hOcc.2).2⟩
  have hc := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hSTU,
    Finset.card_union_of_disjoint hST] at hc
  exact hc

-- C17OriginalShared4GenuineRowTripleBound
theorem original_shared4_three_mask_counts_le_six
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4)
    (rows : Fin 4 → Block)
    (hRows : ∀ i, rows i ∈ originalShared4Rows blocks x y)
    (i : Fin 4) (s t u : Finset (Fin 4))
    (his : i ∈ s) (hit : i ∈ t) (hiu : i ∈ u)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    shared4MaskCount (originalShared4Free x y) rows s +
    shared4MaskCount (originalShared4Free x y) rows t +
    shared4MaskCount (originalShared4Free x y) rows u ≤ 6 := by
  have hBound := shared4_three_mask_counts_le_row
    (originalShared4Free x y) rows i s t u
    his hit hiu hst hsu htu
  rw [original_shared4_indexed_six_omissions
    blocks hc x y hxy h4 rows hRows i] at hBound
  exact hBound

-- C17OriginalShared4Omission24
theorem original_shared4_total_missing_incidence_twentyfour
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    (∑ p ∈ originalShared4Free x y,
      ((originalShared4Rows blocks x y).filter
        (fun b => p ∉ b)).card) = 24 := by
  classical
  let free : Finset Point := originalShared4Free x y
  let rows : Finset Block := originalShared4Rows blocks x y
  obtain ⟨hFifteen, hRowsFour, hNine, _⟩ :=
    original_shared4_genuine_free_geometry blocks hCover x y hxy hFour
  have hSix : ∀ b ∈ rows,
      (free.filter (fun p => p ∉ b)).card = 6 := by
    intro b hb
    have hNine' : (free.filter (fun p => p ∈ b)).card = 9 :=
      hNine b hb
    have hPartition := Finset.card_filter_add_card_filter_not
      (s := free) (fun p : Point => p ∈ b)
    have hFreeCard : free.card = 15 := hFifteen
    omega
  have hSwap :
      (∑ p ∈ free, (rows.filter (fun b => p ∉ b)).card) =
      (∑ b ∈ rows, (free.filter (fun p => p ∉ b)).card) := by
    calc
      (∑ p ∈ free, (rows.filter (fun b => p ∉ b)).card) =
          (∑ p ∈ free,
            ∑ b ∈ rows, if p ∉ b then (1 : ℕ) else 0) := by
            apply Finset.sum_congr rfl
            intro p hp
            exact (Finset.sum_boole (R := ℕ)
              (fun b : Block => p ∉ b) rows).symm
      _ = (∑ b ∈ rows,
             ∑ p ∈ free, if p ∉ b then (1 : ℕ) else 0) := by
            rw [Finset.sum_comm]
      _ = (∑ b ∈ rows, (free.filter (fun p => p ∉ b)).card) := by
            apply Finset.sum_congr rfl
            intro b hb
            exact Finset.sum_boole (R := ℕ)
              (fun p : Point => p ∉ b) free
  change (∑ p ∈ free, (rows.filter (fun b => p ∉ b)).card) = 24
  rw [hSwap]
  calc
    (∑ b ∈ rows, (free.filter (fun p => p ∉ b)).card) =
        (∑ _b ∈ rows, (6 : ℕ)) := by
          apply Finset.sum_congr rfl
          intro b hb
          exact hSix b hb
    _ = 24 := by
      have hRowsCard : rows.card = 4 := hRowsFour
      simp [hRowsCard]

/-- At least nine of the fifteen free points are omitted by exactly
two of the four common rows. This is the next genuine ingredient
in the triangle-vs-star 3+3+3+6 normalization. -/
theorem original_shared4_at_least_nine_double_omitted_points
    (blocks : Finset Block) (hCover : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (hFour : (originalShared4Rows blocks x y).card = 4) :
    9 ≤ ((originalShared4Free x y).filter
      (fun p => ((originalShared4Rows blocks x y).filter
        (fun b => p ∉ b)).card = 2)).card := by
  classical
  let free : Finset Point := originalShared4Free x y
  let rows : Finset Block := originalShared4Rows blocks x y
  let omissionCount : Point → ℕ := fun p =>
    (rows.filter (fun b => p ∉ b)).card
  have hFree : free.card = 15 :=
    (original_shared4_genuine_free_geometry blocks hCover x y hxy hFour).1
  have hTotal : (∑ p ∈ free, omissionCount p) = 24 :=
    original_shared4_total_missing_incidence_twentyfour
      blocks hCover x y hxy hFour
  have hMax : ∀ p ∈ free, omissionCount p ≤ 2 := by
    intro p hp
    exact original_shared4_free_point_omitted_at_most_two
      blocks hCover x y hxy hFour p hp
  have hPt : ∀ p ∈ free,
      omissionCount p ≤ (1 + if omissionCount p = 2 then 1 else 0) := by
    intro p hp
    by_cases heq : omissionCount p = 2
    · simp [heq]
    · have hAtMostOne : omissionCount p ≤ 1 := by
        have hBound := hMax p hp
        omega
      simpa [heq] using hAtMostOne
  have hSumBound :
      (∑ p ∈ free, omissionCount p) ≤
        (∑ p ∈ free,
          (1 + if omissionCount p = 2 then (1 : ℕ) else 0)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact hPt p hp
  have hIf :
      (∑ p ∈ free,
        if omissionCount p = 2 then (1 : ℕ) else 0) =
      (free.filter (fun p => omissionCount p = 2)).card :=
    Finset.sum_boole (R := ℕ)
      (fun p : Point => omissionCount p = 2) free
  have hConst : (∑ _p ∈ free, (1 : ℕ)) = free.card := by simp
  have hExpand :
      (∑ p ∈ free,
        (1 + if omissionCount p = 2 then (1 : ℕ) else 0)) =
      (∑ _p ∈ free, (1 : ℕ)) +
      (∑ p ∈ free,
        if omissionCount p = 2 then (1 : ℕ) else 0) := by
    rw [Finset.sum_add_distrib]
  change 9 ≤ (free.filter (fun p => omissionCount p = 2)).card
  omega

-- C17OriginalShared4IndexedNineDouble
theorem original_shared4_indexed_at_least_nine_double_omitted
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4)
    (rows : Fin 4 → Block) (hInj : Function.Injective rows)
    (hSurj : ∀ b ∈ originalShared4Rows blocks x y,
       ∃ i : Fin 4, rows i = b)
    (hRows : ∀ i : Fin 4, rows i ∈ originalShared4Rows blocks x y) :
    9 ≤ ((originalShared4Free x y).filter
      (fun p => (shared4OmittedMask rows p).card = 2)).card := by
  classical
  let free := originalShared4Free x y
  let shared := originalShared4Rows blocks x y
  have hImage (p : Point) :
      (shared4OmittedMask rows p).image rows =
        shared.filter (fun b => p ∉ b) := by
    ext b
    constructor
    · intro hb
      obtain ⟨i, hi, hib⟩ := Finset.mem_image.mp hb
      have hiMissing : p ∉ rows i :=
        (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr
        ⟨by simpa [← hib] using hRows i,
         by simpa [← hib] using hiMissing⟩
    · intro hb
      obtain ⟨i, hib⟩ := hSurj b (Finset.mem_filter.mp hb).1
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr
           ⟨Finset.mem_univ i,
            by simpa [hib] using (Finset.mem_filter.mp hb).2⟩,
         hib⟩
  have hCard (p : Point) :
      (shared4OmittedMask rows p).card =
        (shared.filter (fun b => p ∉ b)).card := by
    calc
      (shared4OmittedMask rows p).card =
          ((shared4OmittedMask rows p).image rows).card :=
        (Finset.card_image_of_injective _ hInj).symm
      _ = (shared.filter (fun b => p ∉ b)).card :=
        congrArg Finset.card (hImage p)
  have hFilter :
      (free.filter (fun p => (shared4OmittedMask rows p).card = 2)) =
      (free.filter (fun p => (shared.filter (fun b => p ∉ b)).card = 2)) := by
    ext p
    simp only [Finset.mem_filter]
    rw [hCard p]
  have hNine := original_shared4_at_least_nine_double_omitted_points
    blocks hc x y hxy h4
  change 9 ≤ (free.filter
    (fun p => (shared4OmittedMask rows p).card = 2)).card
  rw [hFilter]
  exact hNine

-- C17Shared4TwoMaskClassification
theorem shared4_two_missing_indices_have_six_types
    (s : Finset (Fin 4)) (hTwo : s.card = 2) :
    s = ({0,1} : Finset (Fin 4)) ∨
    s = ({0,2} : Finset (Fin 4)) ∨
    s = ({0,3} : Finset (Fin 4)) ∨
    s = ({1,2} : Finset (Fin 4)) ∨
    s = ({1,3} : Finset (Fin 4)) ∨
    s = ({2,3} : Finset (Fin 4)) := by
  have hFinite : ∀ t : Finset (Fin 4), t.card = 2 →
      t = ({0,1} : Finset (Fin 4)) ∨
      t = ({0,2} : Finset (Fin 4)) ∨
      t = ({0,3} : Finset (Fin 4)) ∨
      t = ({1,2} : Finset (Fin 4)) ∨
      t = ({1,3} : Finset (Fin 4)) ∨
      t = ({2,3} : Finset (Fin 4)) := by
    decide
  exact hFinite s hTwo

-- C17Shared4SixMaskFiberCount
def shared4TwoMasks : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => s.card = 2)

theorem shared4TwoMasks_eq_six :
    shared4TwoMasks =
      ({({0,1} : Finset (Fin 4)), {0,2}, {0,3},
        {1,2}, {1,3}, {2,3}} : Finset (Finset (Fin 4))) := by
  decide

theorem shared4_fiberwise_two_mask_count
    (free : Finset Point) (rows : Fin 4 → Block) :
    (∑ s ∈ shared4TwoMasks, shared4MaskCount free rows s) =
      (free.filter (fun p => (shared4OmittedMask rows p).card = 2)).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter
    free shared4TwoMasks (shared4OmittedMask rows)
  simpa [shared4TwoMasks, shared4MaskCount] using h

/-- Explicit named count exactly matches the six original row-pair
frequency variables used by the already kernel-proven theorem T. -/
theorem shared4_six_named_counts_eq_double_omission
    (free : Finset Point) (rows : Fin 4 → Block) :
    shared4MaskCount free rows {0,1} +
    shared4MaskCount free rows {0,2} +
    shared4MaskCount free rows {0,3} +
    shared4MaskCount free rows {1,2} +
    shared4MaskCount free rows {1,3} +
    shared4MaskCount free rows {2,3} =
      (free.filter (fun p => (shared4OmittedMask rows p).card = 2)).card := by
  have hf := shared4_fiberwise_two_mask_count free rows
  rw [shared4TwoMasks_eq_six] at hf
  -- Every side condition is decided on concrete subsets of Fin 4.
  -- A plain 'simp' cannot safely unfold a finite sum if these
  -- non-membership obligations have not first been discharged.
  have h01 : ({0,1} : Finset (Fin 4)) ∉
      ({({0,2} : Finset (Fin 4)), {0,3}, {1,2}, {1,3}, {2,3}} :
        Finset (Finset (Fin 4))) := by decide
  have h02 : ({0,2} : Finset (Fin 4)) ∉
      ({({0,3} : Finset (Fin 4)), {1,2}, {1,3}, {2,3}} :
        Finset (Finset (Fin 4))) := by decide
  have h03 : ({0,3} : Finset (Fin 4)) ∉
      ({({1,2} : Finset (Fin 4)), {1,3}, {2,3}} :
        Finset (Finset (Fin 4))) := by decide
  have h12 : ({1,2} : Finset (Fin 4)) ∉
      ({({1,3} : Finset (Fin 4)), {2,3}} :
        Finset (Finset (Fin 4))) := by decide
  have h13 : ({1,3} : Finset (Fin 4)) ∉
      ({({2,3} : Finset (Fin 4))} :
        Finset (Finset (Fin 4))) := by decide
  rw [Finset.sum_insert h01, Finset.sum_insert h02,
      Finset.sum_insert h03, Finset.sum_insert h12,
      Finset.sum_insert h13, Finset.sum_singleton] at hf
  simpa only [add_assoc] using hf

-- C17Shared4TriangleArithmetic
theorem shared4_missing_pair_counts_force_four_triangles
    (a01 a02 a03 a12 a13 a23 : ℕ)
    (h01_23 : a01 = 0 ∨ a23 = 0)
    (h02_13 : a02 = 0 ∨ a13 = 0)
    (h03_12 : a03 = 0 ∨ a12 = 0)
    (hRow0 : a01 + a02 + a03 ≤ 6)
    (hRow1 : a01 + a12 + a13 ≤ 6)
    (hRow2 : a02 + a12 + a23 ≤ 6)
    (hRow3 : a03 + a13 + a23 ≤ 6)
    (hNine : 9 ≤ a01 + a02 + a03 + a12 + a13 + a23) :
    (a01 = 3 ∧ a02 = 3 ∧ a12 = 3 ∧
      a03 = 0 ∧ a13 = 0 ∧ a23 = 0) ∨
    (a01 = 3 ∧ a03 = 3 ∧ a13 = 3 ∧
      a02 = 0 ∧ a12 = 0 ∧ a23 = 0) ∨
    (a02 = 3 ∧ a03 = 3 ∧ a23 = 3 ∧
      a01 = 0 ∧ a12 = 0 ∧ a13 = 0) ∨
    (a12 = 3 ∧ a13 = 3 ∧ a23 = 3 ∧
      a01 = 0 ∧ a02 = 0 ∧ a03 = 0) := by
  rcases h01_23 with h01 | h23
  · rcases h02_13 with h02 | h13
    · rcases h03_12 with h03 | h12
      · omega
      · omega
    · rcases h03_12 with h03 | h12
      · omega
      · omega
  · rcases h02_13 with h02 | h13
    · rcases h03_12 with h03 | h12
      · omega
      · omega
    · rcases h03_12 with h03 | h12
      · omega
      · omega

-- C17OriginalShared4TriangleIntegration
theorem original_shared4_real_mask_counts_are_four_triangles
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4) :
    ∃ rows : Fin 4 → Block,
      (∀ i : Fin 4, rows i ∈ originalShared4Rows blocks x y) ∧
      let free := originalShared4Free x y
      let a01 := shared4MaskCount free rows {0,1}
      let a02 := shared4MaskCount free rows {0,2}
      let a03 := shared4MaskCount free rows {0,3}
      let a12 := shared4MaskCount free rows {1,2}
      let a13 := shared4MaskCount free rows {1,3}
      let a23 := shared4MaskCount free rows {2,3}
      (a01 = 3 ∧ a02 = 3 ∧ a12 = 3 ∧
       a03 = 0 ∧ a13 = 0 ∧ a23 = 0) ∨
      (a01 = 3 ∧ a03 = 3 ∧ a13 = 3 ∧
       a02 = 0 ∧ a12 = 0 ∧ a23 = 0) ∨
      (a02 = 3 ∧ a03 = 3 ∧ a23 = 3 ∧
       a01 = 0 ∧ a12 = 0 ∧ a13 = 0) ∨
      (a12 = 3 ∧ a13 = 3 ∧ a23 = 3 ∧
       a01 = 0 ∧ a02 = 0 ∧ a03 = 0) := by
  classical
  obtain ⟨rows, hInj, hRows, hSurj, _, hPairs⟩ :=
    original_shared4_has_four_indexed_rows
      blocks hc x y hxy h4
  let free : Finset Point := originalShared4Free x y
  let a01 : ℕ := shared4MaskCount free rows {0,1}
  let a02 : ℕ := shared4MaskCount free rows {0,2}
  let a03 : ℕ := shared4MaskCount free rows {0,3}
  let a12 : ℕ := shared4MaskCount free rows {1,2}
  let a13 : ℕ := shared4MaskCount free rows {1,3}
  let a23 : ℕ := shared4MaskCount free rows {2,3}

  have h01_23 : a01 = 0 ∨ a23 = 0 :=
    shared4_complementary_mask_counts_excluded
      free rows hPairs {0,1} {2,3} (by decide) (by decide)
  have h02_13 : a02 = 0 ∨ a13 = 0 :=
    shared4_complementary_mask_counts_excluded
      free rows hPairs {0,2} {1,3} (by decide) (by decide)
  have h03_12 : a03 = 0 ∨ a12 = 0 :=
    shared4_complementary_mask_counts_excluded
      free rows hPairs {0,3} {1,2} (by decide) (by decide)

  have hRow0 : a01 + a02 + a03 ≤ 6 :=
    original_shared4_three_mask_counts_le_six
      blocks hc x y hxy h4 rows hRows
      0 {0,1} {0,2} {0,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hRow1 : a01 + a12 + a13 ≤ 6 :=
    original_shared4_three_mask_counts_le_six
      blocks hc x y hxy h4 rows hRows
      1 {0,1} {1,2} {1,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hRow2 : a02 + a12 + a23 ≤ 6 :=
    original_shared4_three_mask_counts_le_six
      blocks hc x y hxy h4 rows hRows
      2 {0,2} {1,2} {2,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hRow3 : a03 + a13 + a23 ≤ 6 :=
    original_shared4_three_mask_counts_le_six
      blocks hc x y hxy h4 rows hRows
      3 {0,3} {1,3} {2,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

  have hNineIndexed := original_shared4_indexed_at_least_nine_double_omitted
    blocks hc x y hxy h4 rows hInj hSurj hRows
  have hSixSum := shared4_six_named_counts_eq_double_omission free rows
  have hNine : 9 ≤ a01 + a02 + a03 + a12 + a13 + a23 := by
    change 9 ≤ shared4MaskCount free rows {0,1} +
      shared4MaskCount free rows {0,2} +
      shared4MaskCount free rows {0,3} +
      shared4MaskCount free rows {1,2} +
      shared4MaskCount free rows {1,3} +
      shared4MaskCount free rows {2,3}
    rw [hSixSum]
    exact hNineIndexed

  have hCases := shared4_missing_pair_counts_force_four_triangles
    a01 a02 a03 a12 a13 a23
    h01_23 h02_13 h03_12
    hRow0 hRow1 hRow2 hRow3 hNine
  refine ⟨rows, hRows, ?_⟩
  dsimp
  exact hCases

-- C17OriginalShared4Actual3336Partition
theorem original_shared4_genuine_3336_mask_partition_with_avoids
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4) :
    ∃ rows : Fin 4 → Block,
      (∀ i : Fin 4, rows i ∈ originalShared4Rows blocks x y) ∧
      ∃ (d : Fin 4) (s t u : Finset (Fin 4))
        (A B C D : Finset Point),
        s.card = 2 ∧ t.card = 2 ∧ u.card = 2 ∧
        s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
        d ∉ s ∧ d ∉ t ∧ d ∉ u ∧
        (∀ i : Fin 4, i ≠ d →
          (i ∈ s ∧ i ∈ t) ∨
          (i ∈ s ∧ i ∈ u) ∨
          (i ∈ t ∧ i ∈ u)) ∧
        A = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = s) ∧
        B = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = t) ∧
        C = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = u) ∧
        D = (originalShared4Free x y).filter (fun p => p ∉ rows d) ∧
        A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
        (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y := by
  classical
  obtain ⟨rows, hRows, hProfile⟩ :=
    original_shared4_real_mask_counts_are_four_triangles
      blocks hc x y hxy h4
  let free : Finset Point := originalShared4Free x y
  have hFree : free.card = 15 :=
    (original_shared4_genuine_free_geometry
      blocks hc x y hxy h4).1
  have hR6 (i : Fin 4) :
      (free.filter (fun p => p ∉ rows i)).card = 6 :=
    original_shared4_indexed_six_omissions
      blocks hc x y hxy h4 rows hRows i

  have hBuild
      (d : Fin 4) (s t u : Finset (Fin 4))
      (hsCard : s.card = 2) (htCard : t.card = 2)
      (huCard : u.card = 2)
      (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
      (hds : d ∉ s) (hdt : d ∉ t) (hdu : d ∉ u)
      (hTriangle : ∀ i : Fin 4, i ≠ d →
        (i ∈ s ∧ i ∈ t) ∨
        (i ∈ s ∧ i ∈ u) ∨
        (i ∈ t ∧ i ∈ u))
      (hsCount : shared4MaskCount free rows s = 3)
      (htCount : shared4MaskCount free rows t = 3)
      (huCount : shared4MaskCount free rows u = 3) :
      ∃ (d' : Fin 4) (s' t' u' : Finset (Fin 4))
        (A B C D : Finset Point),
        s'.card = 2 ∧ t'.card = 2 ∧ u'.card = 2 ∧
        s' ≠ t' ∧ s' ≠ u' ∧ t' ≠ u' ∧
        d' ∉ s' ∧ d' ∉ t' ∧ d' ∉ u' ∧
        (∀ i : Fin 4, i ≠ d' →
          (i ∈ s' ∧ i ∈ t') ∨
          (i ∈ s' ∧ i ∈ u') ∨
          (i ∈ t' ∧ i ∈ u')) ∧
        A = free.filter (fun p => shared4OmittedMask rows p = s') ∧
        B = free.filter (fun p => shared4OmittedMask rows p = t') ∧
        C = free.filter (fun p => shared4OmittedMask rows p = u') ∧
        D = free.filter (fun p => p ∉ rows d') ∧
        A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
        (((A ∪ B) ∪ C) ∪ D) = free := by
    obtain ⟨A, B, C, D, hA, hB, hC, hD, hAc, hBc, hCc, hDc,
      hAB, hAC, hBC, hAD, hBD, hCD, hUnion⟩ :=
      shared4_three_triangle_classes_partition_free
        free rows s t u d hFree hsCount htCount huCount (hR6 d)
        hst hsu htu hds hdt hdu
    exact ⟨d, s, t, u, A, B, C, D,
      hsCard, htCard, huCard, hst, hsu, htu, hds, hdt, hdu,
      hTriangle, hA, hB, hC, hD, hAc, hBc, hCc, hDc,
      hAB, hAC, hBC, hAD, hBD, hCD, hUnion⟩

  refine ⟨rows, hRows, ?_⟩
  dsimp only at hProfile
  rcases hProfile with hFirst | hSecond | hThird | hFourth
  · rcases hFirst with ⟨h01, h02, h12, _, _, _⟩
    exact hBuild 3 {0,1} {0,2} {1,2}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide)
      h01 h02 h12
  · rcases hSecond with ⟨h01, h03, h13, _, _, _⟩
    exact hBuild 2 {0,1} {0,3} {1,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide)
      h01 h03 h13
  · rcases hThird with ⟨h02, h03, h23, _, _, _⟩
    exact hBuild 1 {0,2} {0,3} {2,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide)
      h02 h03 h23
  · rcases hFourth with ⟨h12, h13, h23, _, _, _⟩
    exact hBuild 0 {1,2} {1,3} {2,3}
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide)
      h12 h13 h23

/-! The original weaker theorem statement is preserved literally.
The stronger certificate above also records the actual exclusion of the
distinguished row from all three triangle omission masks. -/

theorem original_shared4_genuine_3336_mask_partition
    (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y)
    (h4 : (originalShared4Rows blocks x y).card = 4) :
    ∃ rows : Fin 4 → Block,
      (∀ i : Fin 4, rows i ∈ originalShared4Rows blocks x y) ∧
      ∃ (d : Fin 4) (s t u : Finset (Fin 4))
        (A B C D : Finset Point),
        s.card = 2 ∧ t.card = 2 ∧ u.card = 2 ∧
        s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
        (∀ i : Fin 4, i ≠ d →
          (i ∈ s ∧ i ∈ t) ∨
          (i ∈ s ∧ i ∈ u) ∨
          (i ∈ t ∧ i ∈ u)) ∧
        A = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = s) ∧
        B = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = t) ∧
        C = (originalShared4Free x y).filter
          (fun p => shared4OmittedMask rows p = u) ∧
        D = (originalShared4Free x y).filter (fun p => p ∉ rows d) ∧
        A.card = 3 ∧ B.card = 3 ∧ C.card = 3 ∧ D.card = 6 ∧
        Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        Disjoint A D ∧ Disjoint B D ∧ Disjoint C D ∧
        (((A ∪ B) ∪ C) ∪ D) = originalShared4Free x y := by
  obtain ⟨rows, hRows, d, s, t, u, A, B, C, D,
    hsCard, htCard, huCard, hst, hsu, htu,
    _hds, _hdt, _hdu, hTriangle,
    hA, hB, hC, hD, hAc, hBc, hCc, hDc,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull⟩ :=
    original_shared4_genuine_3336_mask_partition_with_avoids blocks hc x y hxy h4
  exact ⟨rows, hRows, d, s, t, u, A, B, C, D,
    hsCard, htCard, huCard, hst, hsu, htu, hTriangle,
    hA, hB, hC, hD, hAc, hBc, hCc, hDc,
    hAB, hAC, hBC, hAD, hBD, hCD, hFull⟩

-- C17Shared4TriangleMaskIndexSeparation
theorem shared4_triangle_mask_membership_separates_indices
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hsCard : s.card = 2) (htCard : t.card = 2)
    (huCard : u.card = 2)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hds : d ∉ s) (hdt : d ∉ t) (hdu : d ∉ u)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (i j : Fin 4)
    (his : i ∈ s ↔ j ∈ s)
    (hit : i ∈ t ↔ j ∈ t)
    (hiu : i ∈ u ↔ j ∈ u) :
    i = j := by
  classical
  by_contra hij
  by_cases hid : i = d
  · subst i
    have hjd : j ≠ d := by
      intro hj
      exact hij hj.symm
    rcases hTriangle j hjd with hST | hSU | hTU
    · exact hds (his.mpr hST.1)
    · exact hds (his.mpr hSU.1)
    · exact hdt (hit.mpr hTU.1)
  by_cases hjd : j = d
  · subst j
    rcases hTriangle i hid with hST | hSU | hTU
    · exact hds (his.mp hST.1)
    · exact hds (his.mp hSU.1)
    · exact hdt (hit.mp hTU.1)

  have hEqualTwo (v w : Finset (Fin 4))
      (hvCard : v.card = 2) (hwCard : w.card = 2)
      (hiv : i ∈ v) (hjv : j ∈ v)
      (hiw : i ∈ w) (hjw : j ∈ w) :
      v = w := by
    have hPairCard : ({i,j} : Finset (Fin 4)).card = 2 := by
      simp [hij]
    have hPV : ({i,j} : Finset (Fin 4)) ⊆ v := by
      intro z hz
      have hzij : z = i ∨ z = j := by simpa using hz
      rcases hzij with rfl | rfl
      · exact hiv
      · exact hjv
    have hPW : ({i,j} : Finset (Fin 4)) ⊆ w := by
      intro z hz
      have hzij : z = i ∨ z = j := by simpa using hz
      rcases hzij with rfl | rfl
      · exact hiw
      · exact hjw
    have heqV : ({i,j} : Finset (Fin 4)) = v :=
      Finset.eq_of_subset_of_card_le hPV (by omega)
    have heqW : ({i,j} : Finset (Fin 4)) = w :=
      Finset.eq_of_subset_of_card_le hPW (by omega)
    exact heqV.symm.trans heqW

  rcases hTriangle i hid with hST | hSU | hTU
  · exact hst (hEqualTwo s t hsCard htCard
      hST.1 (his.mp hST.1) hST.2 (hit.mp hST.2))
  · exact hsu (hEqualTwo s u hsCard huCard
      hSU.1 (his.mp hSU.1) hSU.2 (hiu.mp hSU.2))
  · exact htu (hEqualTwo t u htCard huCard
      hTU.1 (hit.mp hTU.1) hTU.2 (hiu.mp hTU.2))

-- C17OriginalShared4TriangleRowsBijection
theorem original_shared4_realized_triangle_rows_are_bijective
    (blocks : Finset Block) (x y : Point)
    (hFour : (originalShared4Rows blocks x y).card = 4)
    (free : Finset Point) (rows : Fin 4 → Block)
    (hRows : ∀ i : Fin 4, rows i ∈ originalShared4Rows blocks x y)
    (s t u : Finset (Fin 4)) (d : Fin 4)
    (hsCard : s.card = 2) (htCard : t.card = 2) (huCard : u.card = 2)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hds : d ∉ s) (hdt : d ∉ t) (hdu : d ∉ u)
    (hTriangle : ∀ i : Fin 4, i ≠ d →
      (i ∈ s ∧ i ∈ t) ∨
      (i ∈ s ∧ i ∈ u) ∨
      (i ∈ t ∧ i ∈ u))
    (hsCount : shared4MaskCount free rows s = 3)
    (htCount : shared4MaskCount free rows t = 3)
    (huCount : shared4MaskCount free rows u = 3) :
    Function.Injective rows ∧
      (∀ b ∈ originalShared4Rows blocks x y,
        ∃ i : Fin 4, rows i = b) := by
  classical
  have hRealized (w : Finset (Fin 4))
      (hCount : shared4MaskCount free rows w = 3) :
      ∃ p : Point, shared4OmittedMask rows p = w := by
    have hPos : 0 <
        (free.filter (fun p => shared4OmittedMask rows p = w)).card := by
      change 0 < shared4MaskCount free rows w
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hPos
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  obtain ⟨pS, hpS⟩ := hRealized s hsCount
  obtain ⟨pT, hpT⟩ := hRealized t htCount
  obtain ⟨pU, hpU⟩ := hRealized u huCount

  have hInjective : Function.Injective rows := by
    intro i j hij
    have hSignature (p : Point) :
        i ∈ shared4OmittedMask rows p ↔
          j ∈ shared4OmittedMask rows p := by
      simp [shared4OmittedMask, hij]
    have hSi : i ∈ s ↔ j ∈ s := by
      simpa [hpS] using hSignature pS
    have hTi : i ∈ t ↔ j ∈ t := by
      simpa [hpT] using hSignature pT
    have hUi : i ∈ u ↔ j ∈ u := by
      simpa [hpU] using hSignature pU
    exact shared4_triangle_mask_membership_separates_indices
      s t u d hsCard htCard huCard hst hsu htu
      hds hdt hdu hTriangle i j hSi hTi hUi

  have hSubset :
      ((Finset.univ : Finset (Fin 4)).image rows) ⊆
        originalShared4Rows blocks x y := by
    intro b hb
    obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp hb
    simpa [← hEq] using hRows i
  have hImageCard :
      ((Finset.univ : Finset (Fin 4)).image rows).card = 4 := by
    rw [Finset.card_image_of_injective _ hInjective]
    decide
  have hImageEq :
      ((Finset.univ : Finset (Fin 4)).image rows) =
        originalShared4Rows blocks x y :=
    Finset.eq_of_subset_of_card_le hSubset (by omega)
  constructor
  · exact hInjective
  · intro b hb
    have hBelong : b ∈
        (Finset.univ : Finset (Fin 4)).image rows := by
      rw [hImageEq]
      exact hb
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hBelong
    exact ⟨i, hi⟩



end C17_11_4

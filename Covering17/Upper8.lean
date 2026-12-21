module

public import Covering17.C17CoverSpec
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace C17_11_4

/-- The 15 block masks of the known construction. -/
def masks : List Nat :=
  [75695, 64636, 121795, 46074, 126405, 89647, 112215, 18943, 103917,
    32662, 125547, 53177, 96697, 118390, 100318]

def fromMask (m : Nat) : Block :=
  Finset.univ.filter fun i => m.testBit i.val

private theorem mask_size : ∀ m ∈ masks, (fromMask m).card = 11 := by
  decide +kernel

/-- Test each strictly increasing quadruple once. -/
private theorem quads :
    ((List.range 17).all fun d => (List.range d).all fun c =>
      (List.range c).all fun b => (List.range b).all fun a =>
        masks.any fun m => m.testBit a && m.testBit b && m.testBit c && m.testBit d) = true := by
  decide +kernel

theorem upper15_witness : CoverAtMost 15 := by
  refine ⟨masks.toFinset.image fromMask, Finset.card_image_le.trans (by decide), ?_, ?_⟩
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    exact mask_size m (List.mem_toFinset.mp hm)
  · intro t ht
    let e := t.orderEmbOfFin ht
    have hab : e 0 < e 1 := e.strictMono (by decide)
    have hbc : e 1 < e 2 := e.strictMono (by decide)
    have hcd : e 2 < e 3 := e.strictMono (by decide)
    have h3 := List.all_eq_true.mp quads _ (List.mem_range.mpr (e 3).isLt)
    have h2 := List.all_eq_true.mp h3 (e 2).val (List.mem_range.mpr hcd)
    have h1 := List.all_eq_true.mp h2 (e 1).val (List.mem_range.mpr hbc)
    have h0 := List.all_eq_true.mp h1 (e 0).val (List.mem_range.mpr hab)
    obtain ⟨m, hm, hbits⟩ := List.any_eq_true.mp h0
    refine ⟨fromMask m, Finset.mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, rfl⟩, ?_⟩
    have ht' : t = {e 0, e 1, e 2, e 3} := by
      have hu : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
      have hi := Finset.image_orderEmbOfFin_univ t ht
      rw [hu] at hi
      simpa only [Finset.image_insert, Finset.image_singleton] using hi.symm
    rw [ht']
    simp only [Bool.and_eq_true] at hbits
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      fromMask, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hbits.1.1.1, hbits.1.1.2, hbits.1.2, hbits.2⟩

/-- Enlarge a smaller cover inside all legal eleven-subsets. -/
theorem noCoverAtMost14_of_noExact14
    (hNoExact : ∀ blocks : Finset Block, blocks.card = 14 → ¬ ValidCover blocks) :
    ¬ CoverAtMost 14 := by
  rintro ⟨B, hB, hc⟩
  let all := Finset.powersetCard 11 (Finset.univ : Finset Point)
  have sub : B ⊆ all := fun b hb =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc.1 b hb⟩
  have many : 14 ≤ all.card := by
    unfold all
    rw [Finset.card_powersetCard]
    decide +kernel
  obtain ⟨C, hBC, hC, eq⟩ := Finset.exists_subsuperset_card_eq sub hB many
  apply hNoExact C eq
  refine ⟨fun b hb => (Finset.mem_powersetCard.mp (hC hb)).2, ?_⟩
  intro t ht
  obtain ⟨b, hb, ht'⟩ := hc.2 t ht
  exact ⟨b, hBC hb, ht'⟩

end C17_11_4

module

public import Covering17.Spec8

@[expose] public section

namespace Link8

/-- In the first two models, every column has a twin and a third column
    meeting the common mask in exactly two positions. -/
private theorem twins_geometry : ∀ k : Fin 3, k ≠ 2 → ∀ i : Col, ∃ j t : Col,
    i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ (model k i ∩ model k j).card = 3 ∧
    (model k i ∩ model k t).card = 2 ∧ (model k j ∩ model k t).card = 2 := by
  decide +kernel

/-- If a twin omits three remaining rows, the pair partitions the six rows.
    A third column must then omit at least two rows in each of the two halves. -/
theorem twins_cap {k : Fin 3} (hk : k ≠ 2) {b : B}
    (e : Extension (model k) b) : ∀ i, (b i).card ≤ 2 := by
  intro i
  by_contra h
  have hi : (b i).card = 3 := by have := e.cap i; omega
  obtain ⟨j,t,hij,hit,hjt,ij,it,jt⟩ := twins_geometry k hk i
  have uij := e.special i j hij hi
  rw [ij] at uij
  have cu := Finset.card_union_add_card_inter (b i) (b j)
  have cj := e.cap j
  have hj : (b j).card = 3 := by omega
  have dis : b i ∩ b j = ∅ := Finset.card_eq_zero.mp (by omega)
  have uit := e.special i t hit hi
  have ujt := e.special j t hjt hj
  rw [it] at uit
  rw [jt] at ujt
  have sub : (b i ∪ b t) ∩ (b j ∪ b t) ⊆ b t := by
    intro r hr
    obtain ⟨ri, rj⟩ := Finset.mem_inter.mp hr
    rcases Finset.mem_union.mp ri with ri | rt
    · rcases Finset.mem_union.mp rj with rj | rt
      · have hn := Finset.mem_inter.mpr ⟨ri, rj⟩
        rw [dis] at hn
        exact (Finset.notMem_empty _ hn).elim
      · exact rt
    · exact rt
  have hsub := Finset.card_le_card sub
  have ub : ((b i ∪ b t) ∪ (b j ∪ b t)).card ≤ 6 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by decide)
  have eq := Finset.card_union_add_card_inter (b i ∪ b t) (b j ∪ b t)
  have ct := e.cap t
  omega

end Link8

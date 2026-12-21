module

public import Covering17.Data9

@[expose] public section

namespace Link9

def solutions : List (List Nat) :=
  [[480, 480, 464, 396, 267, 263, 139, 135, 76, 76, 76, 50, 50, 49, 49, 16],
   [480, 480, 464, 396, 267, 267, 135, 135, 76, 76, 76, 50, 50, 49, 49, 16],
   [480, 464, 432, 360, 344, 308, 142, 141, 120, 116, 134, 13, 3, 3, 3, 3],
   [480, 464, 432, 368, 270, 269, 232, 216, 180, 116, 14, 13, 3, 3, 3, 3],
   [480, 464, 396, 298, 278, 166, 154, 259, 131, 76, 76, 76, 49, 49, 49, 65],
   [480, 464, 424, 408, 120, 78, 77, 259, 259, 131, 131, 70, 52, 52, 13, 48],
   [480, 464, 424, 408, 120, 78, 77, 259, 259, 131, 131, 70, 52, 52, 52, 9],
   [480, 464, 424, 408, 120, 78, 77, 259, 259, 131, 131, 74, 52, 52, 52, 5],
   [480, 464, 424, 408, 120, 78, 77, 259, 259, 131, 131, 76, 52, 52, 52, 3],
   [480, 464, 424, 408, 120, 78, 77, 259, 259, 131, 131, 112, 52, 52, 14, 5],
   [480, 464, 424, 408, 120, 78, 77, 322, 259, 131, 131, 52, 52, 52, 13, 3]]

/-- The only possible small column has index 15. -/
abbrev LastOnly (a : Table) : Prop :=
  ∀ i : Col, i ≠ 15 → 3 ≤ (a i).card

private theorem single_of_last {a : Table} (h : LastOnly a) : Single a := by
  intro i j hi hj
  have e : ∀ k : Col, (a k).card ≤ 2 → k = 15 := by
    intro k hk
    by_contra hn
    have := h k hn
    omega
  exact (e i hi).trans (e j hj).symm

/-- Distinct fork centres i and j witness each other, with auxiliary columns k and t. -/
abbrev Witness (a : Table) (r : Nat) (i j k t : Col) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ j ≠ t ∧ i ≠ t ∧
  r ≤ (a i ∩ a j).card ∧ 3 ≤ (a i ∩ a k).card ∧ 3 ≤ (a j ∩ a t).card

private theorem witness_forks {a : Table} {r : Nat} {i j k t : Col}
    (h : Witness a r i j k t) : Forks a r := by
  obtain ⟨hij, hik, hjk, hjt, hit, h1, h2, h3⟩ := h
  refine ⟨i, j, hij, ⟨j, k, hij, hik, hjk, h1, h2⟩, i, t, hij.symm, hjt, hit, ?_, h3⟩
  rwa [Finset.inter_comm]

abbrev Cert (a : Table) : Prop :=
  (LastOnly a ∧ Witness a 4 0 1 2 2) ∨
  ((∀ i : Col, 2 ≤ (a i).card) ∧
    ((a 12 = a 13 ∧ a 12 = a 14 ∧ (a 12).card = 2) ∨
     (LastOnly a ∧ (Witness a 3 9 10 11 11 ∨ Witness a 3 0 1 2 3))))

private theorem cert_sound {a : Table} (cert : Cert a) : Concl a := by
  rcases cert with ⟨hl, hw⟩ | ⟨h2, ht | ⟨hl, hw⟩⟩
  · exact ⟨fun _ => ⟨single_of_last hl, witness_forks hw⟩,
      fun _ => Or.inl ⟨0, 1, hw.1, hw.2.2.2.2.2.1⟩⟩
  · constructor
    · rintro ⟨i, hi⟩
      have := h2 i
      omega
    · intro _
      exact Or.inr (Or.inl ⟨12, 13, 14, by decide, by decide, by decide, ht⟩)
  · constructor
    · rintro ⟨i, hi⟩
      have := h2 i
      omega
    · intro _
      exact Or.inr (Or.inr ⟨single_of_last hl, hw.elim witness_forks witness_forks⟩)

set_option maxRecDepth 4096 in
private theorem certified : ∀ l ∈ solutions, Cert (readTable l) := by
  decide +kernel

theorem terminal {l : List Nat} (h : Candidate l) : l ∉ solutions :=
  fun hm => h.bad (cert_sound (certified l hm))

end Link9

module

public import Covering17.C17CoverSpec
public import Covering17.Spec8
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
The eight rows containing a degree-eight pivot, and the remaining six rows,
are indexed separately. The other sixteen points have the same indexing on
both sides. This is preserved when applying the eight-row classification.
-/

namespace C17_11_4.Link8Bridge
open Finset Link8

/-- Transport the remaining six rows along the very same column permutation
    that puts the first eight rows in canonical form. -/
theorem impossible (classify : Classification) (exclude : ∀ k, Exclude k)
    (a : A) (b : B) (good : Good a) (extn : Extension a b) : False := by
  obtain ⟨k, p, q, he⟩ := classify a good
  apply exclude k (fun i => b (p i))
  constructor
  · intro i
    exact extn.cap (p i)
  · intro r
    refine Eq.trans (card_equiv p ?_) (extn.rows r)
    intro i
    simp
  · intro i j m n h
    have full : a (p i) ∪ a (p j) ∪ a (p m) ∪ a (p n) = univ := by
      apply map_injective q.toEmbedding
      rw [map_union, map_union, map_union, he, he, he, he, map_univ_equiv]
      exact h
    exact extn.four _ _ _ _ full
  · intro i j hij hi
    rw [← he i, ← he j, ← map_inter, card_map]
    exact extn.special _ _ (p.injective.ne hij) hi

private theorem covers (blocks : Finset Block) (hc : ValidCover blocks) (x y z w : Point) :
    ∃ r ∈ blocks, x ∈ r ∧ y ∈ r ∧ z ∈ r ∧ w ∈ r := by
  let s : Block := {x,y,z,w}
  have hs : s.card ≤ 4 := by
    have a := card_insert_le x ({y,z,w} : Block)
    have b := card_insert_le y ({z,w} : Block)
    have c := card_insert_le z ({w} : Block)
    rw [card_singleton] at c
    unfold s
    omega
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simp [Point])
  obtain ⟨r, hr, htr⟩ := hc.2 t ht
  have hsr := hst.trans htr
  exact ⟨r, hr, hsr (by simp [s]), hsr (by simp [s]), hsr (by simp [s]), hsr (by simp [s])⟩

private theorem card_transport {α β : Type} [Fintype α] {S : Finset β}
    (e : α ≃ ↥S) (p : β → Prop) [DecidablePred p] :
    (univ.filter fun i => p (e i).val).card = (S.filter p).card := by
  refine card_bij (fun i _ => (e i).val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
  · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
  · intro r hr
    obtain ⟨hrS, hp⟩ := mem_filter.mp hr
    obtain ⟨i, hi⟩ := e.surjective ⟨r, hrS⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact hp⟩, by rw [hi]⟩

def omitted {n : Nat} {P : Finset Block}
    (e : Fin n ≃ ↥P) (y : Point) : Finset (Fin n) :=
  univ.filter (fun r => y ∉ (e r).val)

private theorem row_count {n : Nat} {P : Finset Block}
    (e : Fin n ≃ ↥P) (x : Point) (c : Col ≃ ↥((univ : Finset Point).erase x))
    (r : Fin n) (hr : (e r).val.card = 11) :
    (univ.filter (fun i => r ∈ omitted e (c i).val)).card =
      if x ∈ (e r).val then 6 else 5 := by
  have eq : univ.filter (fun i => r ∈ omitted e (c i).val) =
      univ.filter (fun i => (c i).val ∉ (e r).val) := by
    ext i
    simp [omitted]
  rw [eq, card_transport c (fun y => y ∉ (e r).val), filter_erase]
  have size : (univ.filter (fun y => y ∉ (e r).val)).card = 6 := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), hr]
    simp [Point]
  by_cases hx : x ∈ (e r).val
  · rw [erase_eq_of_notMem (by simp [hx]), size, ite_eq_left hx]
  · rw [card_erase_of_mem (by simp [hx]), size, ite_eq_right hx]

private theorem column_count {n : Nat} {P : Finset Block} (e : Fin n ≃ ↥P) (x : Point) :
    (P.filter (fun r => x ∈ r)).card + (omitted e x).card = P.card := by
  unfold omitted
  rw [card_transport e (fun r => x ∉ r)]
  exact card_filter_add_card_filter_not _

private theorem pair_count {n : Nat} {P : Finset Block} (e : Fin n ≃ ↥P) (x y : Point) :
    (P.filter (fun r => x ∈ r ∧ y ∈ r)).card +
      (omitted e x ∪ omitted e y).card = P.card := by
  have eq : omitted e x ∪ omitted e y = univ.filter
      (fun i => ¬(x ∈ (e i).val ∧ y ∈ (e i).val)) := by
    ext i
    simp only [omitted, mem_union, mem_filter, mem_univ, true_and, not_and_or]
  rw [eq, card_transport e (fun r => ¬(x ∈ r ∧ y ∈ r))]
  exact card_filter_add_card_filter_not _

private theorem split_count (blocks : Finset Block) (x : Point) (p : Block → Prop)
    [DecidablePred p] :
    ((blocks.filter (fun r => x ∈ r)).filter p).card +
    ((blocks.filter (fun r => x ∉ r)).filter p).card =
    (blocks.filter p).card := by
  have t := card_filter_add_card_filter_not (s := blocks.filter p) (fun r => x ∈ r)
  simp only [filter_filter] at t ⊢
  simpa only [and_comm] using t

/-- Project one concrete degree-eight point without changing any other point.
    Multiplicities of equal columns are retained by the equivalence c. -/
theorem project (blocks : Finset Block) (hc : ValidCover blocks) (h14 : blocks.card = 14)
    (h8 : ∀ x : Point, 8 ≤ (blocks.filter (fun r => x ∈ r)).card)
    (h5 : ∀ x : Point, (blocks.filter (fun r => x ∈ r)).card = 8 →
      ∀ y : Point, x ≠ y → (blocks.filter (fun r => x ∈ r ∧ y ∈ r)).card = 5)
    (x : Point) (hx : (blocks.filter (fun r => x ∈ r)).card = 8) :
    ∃ (a : A) (b : B), Good a ∧ Extension a b := by
  let P := blocks.filter (fun r => x ∈ r)
  let Q := blocks.filter (fun r => x ∉ r)
  have hp : P.card = 8 := hx
  have hq : Q.card = 6 := by
    have h : P.card + Q.card = blocks.card := card_filter_add_card_filter_not _
    omega
  let c : Col ≃ ↥((univ : Finset Point).erase x) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _)]
    simp [Point, Col])
  let e : Fin 8 ≃ ↥P := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hp])
  let f : Fin 6 ≃ ↥Q := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin, hq])
  let v : Col → Point := fun i => (c i).val
  let a : A := fun i => omitted e (v i)
  let b : B := fun i => omitted f (v i)
  have wt (i : Col) : (a i).card = 3 := by
    have count : (P.filter (fun r => v i ∈ r)).card = 5 := by
      unfold P
      rw [filter_filter]
      exact h5 x hx (v i) (mem_erase.mp (c i).property).1.symm
    have t := column_count e (v i)
    change (omitted e (v i)).card = 3
    omega
  have total (i : Col) :
      (blocks.filter (fun r => v i ∈ r)).card + (b i).card = 11 := by
    have t : (P.filter (fun r => v i ∈ r)).card +
        (Q.filter (fun r => v i ∈ r)).card = (blocks.filter (fun r => v i ∈ r)).card :=
      split_count blocks x _
    have ha : (P.filter (fun r => v i ∈ r)).card + (a i).card = P.card := column_count e _
    have hb : (Q.filter (fun r => v i ∈ r)).card + (b i).card = Q.card := column_count f _
    have w := wt i
    omega
  refine ⟨a,b,⟨wt,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  · intro r
    have hr := mem_filter.mp (e r).property
    exact (row_count e x c r (hc.1 _ hr.1)).trans (ite_eq_left hr.2)
  · intro i j k full
    obtain ⟨r,hr,hrx,hi,hj,hk⟩ := covers blocks hc x (v i) (v j) (v k)
    obtain ⟨u,hu⟩ := e.surjective ⟨r, mem_filter.mpr ⟨hr,hrx⟩⟩
    have hm : u ∈ a i ∪ a j ∪ a k := by rw [full]; exact mem_univ _
    simp [a, omitted, hu,hi,hj,hk] at hm
  · intro i
    have t := total i
    have hi := h8 (v i)
    omega
  · intro r
    have hr := mem_filter.mp (f r).property
    exact (row_count f x c r (hc.1 _ hr.1)).trans (ite_eq_right hr.2)
  · intro i j k l full gone
    obtain ⟨r,hr,hi,hj,hk,hl⟩ := covers blocks hc (v i) (v j) (v k) (v l)
    by_cases hrx : x ∈ r
    · obtain ⟨u,hu⟩ := e.surjective ⟨r, mem_filter.mpr ⟨hr,hrx⟩⟩
      have hm : u ∈ a i ∪ a j ∪ a k ∪ a l := by rw [full]; exact mem_univ _
      simp [a, omitted, hu,hi,hj,hk,hl] at hm
    · obtain ⟨u,hu⟩ := f.surjective ⟨r, mem_filter.mpr ⟨hr,hrx⟩⟩
      have hm : u ∈ b i ∪ b j ∪ b k ∪ b l := by rw [gone]; exact mem_univ _
      simp [b, omitted, hu,hi,hj,hk,hl] at hm
  · intro i j hij hi
    have hi8 : (blocks.filter (fun r => v i ∈ r)).card = 8 := by
      have t := total i
      omega
    have ne : v i ≠ v j := fun h => hij (c.injective (Subtype.ext h))
    let both := fun r : Block => v i ∈ r ∧ v j ∈ r
    have pair : (blocks.filter both).card = 5 := h5 (v i) hi8 (v j) ne
    have split : (P.filter both).card + (Q.filter both).card = (blocks.filter both).card :=
      split_count blocks x both
    have pa : (P.filter both).card + (a i ∪ a j).card = P.card := pair_count e _ _
    have pb : (Q.filter both).card + (b i ∪ b j).card = Q.card := pair_count f _ _
    have union := card_union_add_card_inter (a i) (a j)
    have wi := wt i
    have wj := wt j
    omega

theorem minimumNine (blocks : Finset Block) (hc : ValidCover blocks) (h14 : blocks.card = 14)
    (h8 : ∀ x : Point, 8 ≤ (blocks.filter (fun r => x ∈ r)).card)
    (h5 : ∀ x : Point, (blocks.filter (fun r => x ∈ r)).card = 8 →
      ∀ y : Point, x ≠ y → (blocks.filter (fun r => x ∈ r ∧ y ∈ r)).card = 5)
    (classify : Classification) (exclude : ∀ k, Exclude k) :
    ∀ x : Point, 9 ≤ (blocks.filter (fun r => x ∈ r)).card := by
  intro x
  by_contra h
  have he : (blocks.filter (fun r => x ∈ r)).card = 8 := by
    have lo := h8 x
    omega
  obtain ⟨a,b,good,extn⟩ := project blocks hc h14 h8 h5 x he
  exact impossible classify exclude a b good extn

end C17_11_4.Link8Bridge

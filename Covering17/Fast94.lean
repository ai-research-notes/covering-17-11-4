module

public import Covering17.Fast94Terminal
public import Covering17.GeoPrelude

@[expose] public section

/-!
# From an actual shared-four pair to two coupled five-row systems

Only the old four-row geometry and the original definition of a cover are
used. Both sides are indexed against one and the same set of free points.
The finite search uses only the consequences packaged in `Joint`.
-/

namespace C17_11_4.Fast94

private theorem indexSet {α : Type} (S : Finset α) {n : ℕ} (h : S.card = n) :
    ∃ x : Fin n → α, (∀ i, x i ∈ S) ∧ (∀ p ∈ S, ∃ i, x i = p) ∧
      (∀ f : α → ℕ, (∑ i, f (x i)) = ∑ p ∈ S, f p) := by
  let e : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using h : Fintype.card ↥S = n)).symm
  refine ⟨fun i => (e i).val, fun i => (e i).property, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · intro f
    calc
      _ = ∑ p : ↥S, f p.val := e.sum_comp (fun p => f p.val)
      _ = _ := (Finset.sum_subtype S (fun p => Iff.rfl) f).symm

structure Grid (blocks : Finset Block) (x y : Point) where
  D : Fin 6 → Point
  A : Fin 3 → Fin 3 → Point
  sum : ∀ f : Point → ℕ, (∑ d, f (D d)) + (∑ g, ∑ a, f (A g a)) =
    ∑ p ∈ originalShared4Free x y, f p
  pno : ∀ g a, 2 ≤ ((originalShared4Rows blocks x y).filter (fun b => A g a ∉ b)).card
  dno : ∀ d, 1 ≤ ((originalShared4Rows blocks x y).filter (fun b => D d ∉ b)).card
  no : ∀ d g a h b, g ≠ h → ∀ R ∈ originalShared4Rows blocks x y,
    D d ∈ R → A g a ∈ R → A h b ∈ R → False

private theorem twoOfThree (s t u : Finset (Fin 4)) (i : Fin 4)
    (hi : i ∈ s ∧ i ∈ t ∨ i ∈ s ∧ i ∈ u ∨ i ∈ t ∧ i ∈ u)
    (g h : Fin 3) (gh : g ≠ h) :
    i ∈ ![s,t,u] g ∨ i ∈ ![s,t,u] h := by
  fin_cases g <;> fin_cases h <;> simp at gh ⊢ <;> tauto

private theorem getGrid (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y) (h4 : (originalShared4Rows blocks x y).card = 4) :
    Nonempty (Grid blocks x y) := by
  obtain ⟨rows, hr, j, s, t, u, A, B, C, D, hs, ht, hu, hst, hsu, htu,
    hjs, hjt, hju, tri, adef, bdef, cdef, ddef, ca, cb, cc, cd, ab, ac, bc,
    ad, bd, cD, full⟩ :=
    original_shared4_genuine_3336_mask_partition_with_avoids blocks hc x y hxy h4
  obtain ⟨hinj, hall⟩ := original_shared4_realized_triangle_rows_are_bijective
    blocks x y h4 (originalShared4Free x y) rows hr s t u j
    hs ht hu hst hsu htu hjs hjt hju tri
    (by rw [adef] at ca; exact ca)
    (by rw [bdef] at cb; exact cb)
    (by rw [cdef] at cc; exact cc)
  obtain ⟨a, ha, _, sa⟩ := indexSet A ca
  obtain ⟨b, hb, _, sb⟩ := indexSet B cb
  obtain ⟨c, hc', _, sc⟩ := indexSet C cc
  obtain ⟨d, hd, _, sd⟩ := indexSet D cd
  let G : Fin 3 → Fin 3 → Point := ![a,b,c]
  have hm (g k : Fin 3) : shared4OmittedMask rows (G g k) = ![s,t,u] g := by
    fin_cases g
    · exact (Finset.mem_filter.mp (adef ▸ ha k :
        a k ∈ (originalShared4Free x y).filter (fun p => shared4OmittedMask rows p = s))).2
    · exact (Finset.mem_filter.mp (bdef ▸ hb k :
        b k ∈ (originalShared4Free x y).filter (fun p => shared4OmittedMask rows p = t))).2
    · exact (Finset.mem_filter.mp (cdef ▸ hc' k :
        c k ∈ (originalShared4Free x y).filter (fun p => shared4OmittedMask rows p = u))).2
  have hdj (k : Fin 6) : d k ∉ rows j := by
    have h := hd k
    rw [ddef] at h
    exact (Finset.mem_filter.mp h).2
  refine ⟨⟨d, G, ?_, ?_, ?_, ?_⟩⟩
  · intro f
    have abc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨ac, bc⟩
    have abcd : Disjoint (A ∪ B ∪ C) D :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨ad,bd⟩, cD⟩
    rw [← full, Finset.sum_union abcd, Finset.sum_union abc,
      Finset.sum_union ab, sd, Fin.sum_univ_three]
    change (∑ p ∈ D, f p) + ((∑ k, f (a k)) + (∑ k, f (b k)) + (∑ k, f (c k))) = _
    rw [sa, sb, sc, add_comm]
  · intro g k
    have hcard : (shared4OmittedMask rows (G g k)).card = 2 := by
      rw [hm]; fin_cases g
      · exact hs
      · exact ht
      · exact hu
    rw [← hcard, ← Finset.card_image_of_injective _ hinj]
    apply Finset.card_le_card
    intro R hR
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hR
    exact Finset.mem_filter.mpr ⟨hr i, (Finset.mem_filter.mp hi).2⟩
  · intro k
    exact Finset.card_pos.mpr ⟨rows j, Finset.mem_filter.mpr ⟨hr j, hdj k⟩⟩
  · intro k g r h q gh R hR hdR hgR hhR
    obtain ⟨i,rfl⟩ := hall R hR
    have hij : i ≠ j := by rintro rfl; exact hdj k hdR
    have he := twoOfThree s t u i (tri i hij) g h gh
    rw [← hm g r, ← hm h q] at he
    rcases he with hi | hi
    · exact (Finset.mem_filter.mp hi).2 hgR
    · exact (Finset.mem_filter.mp hi).2 hhR

def arm (blocks : Finset Block) (x y : Point) :=
  blocks.filter (fun b => x ∈ b ∧ y ∉ b)

private theorem armCard (blocks : Finset Block) (x y : Point)
    (hx : (blocks.filter (fun b => x ∈ b)).card = 9)
    (h4 : (originalShared4Rows blocks x y).card = 4) :
    (arm blocks x y).card = 5 := by
  have hh := Finset.card_filter_add_card_filter_not (s := blocks.filter (fun b => x ∈ b))
    (fun b => y ∈ b)
  rw [Finset.filter_filter, Finset.filter_filter] at hh
  change (originalShared4Rows blocks x y).card + (arm blocks x y).card = _ at hh
  omega

private theorem freeOmissions (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (R : Block) (hR : R ∈ arm blocks x y) :
    ((originalShared4Free x y).filter (fun p => p ∉ R)).card = 5 := by
  obtain ⟨hb, hx, hy⟩ := Finset.mem_filter.mp hR
  have xy : y ≠ x := by rintro rfl; exact hy hx
  have hfree : (originalShared4Free x y).card = 15 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ x)
    have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨xy, Finset.mem_univ y⟩)
    have h3 : (Finset.univ : Finset Point).card = 17 := by simp
    unfold originalShared4Free
    omega
  have he : (originalShared4Free x y).filter (fun p => p ∈ R) = R.erase x := by
    ext p
    simp only [originalShared4Free, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
    exact ⟨fun h => ⟨h.1.2.1,h.2⟩, fun h =>
      ⟨⟨fun hpy => hy (hpy ▸ h.2), h.1, trivial⟩, h.2⟩⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := originalShared4Free x y)
    (fun p => p ∈ R)
  rw [he] at h1
  have h2 := Finset.card_erase_add_one hx
  have h3 := hc.1 R hb
  omega

structure Arms (blocks : Finset Block) (x y : Point) where
  X : Fin 5 → Block
  Y : Fin 5 → Block
  mx : ∀ i, X i ∈ arm blocks x y
  my : ∀ i, Y i ∈ arm blocks y x
  all : ∀ b ∈ blocks, b ∈ originalShared4Rows blocks x y ∨ (∃ i, X i = b) ∨ (∃ i, Y i = b)
  sum : ∀ p : Point, ((originalShared4Rows blocks x y).filter (fun b => p ∉ b)).card +
    (∑ i, if p ∉ X i then 1 else 0) + (∑ i, if p ∉ Y i then 1 else 0) =
    (blocks.filter (fun b => p ∉ b)).card

private theorem getArms (blocks : Finset Block) (x y : Point) (h14 : blocks.card = 14)
    (hx : (blocks.filter (fun b => x ∈ b)).card = 9)
    (hy : (blocks.filter (fun b => y ∈ b)).card = 9)
    (h4 : (originalShared4Rows blocks x y).card = 4) :
    Nonempty (Arms blocks x y) := by
  have cx := armCard blocks x y hx h4
  have cy := armCard blocks y x hy (by simpa only [originalShared4Rows, and_comm] using h4)
  obtain ⟨X, mx, ax, sx⟩ := indexSet _ cx
  obtain ⟨Y, my, ay, sy⟩ := indexSet _ cy
  let H := originalShared4Rows blocks x y
  have dx : Disjoint H (arm blocks x y) := by
    apply Finset.disjoint_left.mpr
    intro b h u
    exact (Finset.mem_filter.mp u).2.2 (Finset.mem_filter.mp h).2.2
  have dy : Disjoint (H ∪ arm blocks x y) (arm blocks y x) := by
    apply Finset.disjoint_left.mpr
    intro b h u
    rcases Finset.mem_union.mp h with h | h <;>
      exact (Finset.mem_filter.mp u).2.2 (Finset.mem_filter.mp h).2.1
  have union : H ∪ arm blocks x y ∪ arm blocks y x = blocks := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rcases Finset.mem_union.mp hb with h | h
      · rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    · rw [Finset.card_union_of_disjoint dy, Finset.card_union_of_disjoint dx, h14, cx, cy]
      rw [show H.card = 4 from h4]
  refine ⟨⟨X,Y,mx,my,?_,?_⟩⟩
  · intro b hb
    have h : b ∈ H ∪ arm blocks x y ∪ arm blocks y x := union.symm ▸ hb
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (ax b h))
    · exact .inr (.inr (ay b h))
  · intro p
    let f : Block → ℕ := fun b => if p ∉ b then 1 else 0
    rw [Finset.card_filter, Finset.card_filter]
    change (∑ b ∈ H, f b) + (∑ i, f (X i)) + (∑ i, f (Y i)) = ∑ b ∈ blocks, f b
    rw [sx, sy, ← Finset.sum_union dx, ← Finset.sum_union dy, union]

def encode {blocks : Finset Block} {x y : Point}
    (G : Grid blocks x y) (R : Fin 5 → Block) : Side where
  T d i := decide (G.D d ∈ R i)
  P g a i := decide (G.A g a ∉ R i)

private theorem loadGeometry {blocks : Finset Block} {x y : Point} (G : Grid blocks x y)
    (R : Fin 5 → Block) (i : Fin 5)
    (h : ((originalShared4Free x y).filter (fun p => p ∉ R i)).card = 5) :
    (∑ d, if (encode G R).T d i then 1 else 0 : ℕ) =
      1 + ∑ g, ∑ a, if (encode G R).P g a i then 1 else 0 := by
  rw [Finset.card_filter] at h
  have hs := G.sum (fun p => if p ∉ R i then 1 else 0)
  rw [h] at hs
  have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun d => G.D d ∈ R i)
  rw [Finset.card_filter, Finset.card_filter, Finset.card_univ, Fintype.card_fin] at ht
  simp only [encode, decide_eq_true_eq]
  omega

private theorem degree {blocks : Finset Block} {x y : Point} (R : Arms blocks x y)
    (h14 : blocks.card = 14)
    (hNine : ∀ p : Point, 9 ≤ (blocks.filter (fun b => p ∈ b)).card) (p : Point) :
    ((originalShared4Rows blocks x y).filter (fun b => p ∉ b)).card +
      (∑ i, if p ∉ R.X i then 1 else 0) + (∑ i, if p ∉ R.Y i then 1 else 0) ≤ 5 := by
  rw [R.sum]
  have h := Finset.card_filter_add_card_filter_not (s := blocks) (fun b => p ∈ b)
  have := hNine p
  omega

private theorem complementary (R : Fin 5 → Block) (p : Point) :
    (∑ i, if p ∈ R i then 1 else 0 : ℕ) + (∑ i, if p ∉ R i then 1 else 0) = 5 := by
  rw [← Finset.card_filter, ← Finset.card_filter, Finset.card_filter_add_card_filter_not]
  simp

/-- The four points may coincide. Extend the specified set to an actual four-set. -/
private theorem coverQuad {blocks : Finset Block} (hc : ValidCover blocks)
    (p q r s : Point) : ∃ b ∈ blocks, p ∈ b ∧ q ∈ b ∧ r ∈ b ∧ s ∈ b := by
  have h : ({p,q,r,s} : Finset Point).card ≤ 4 := by
    have h1 := Finset.card_insert_le p ({q,r,s} : Finset Point)
    have h2 := Finset.card_insert_le q ({r,s} : Finset Point)
    have h3 := Finset.card_insert_le r ({s} : Finset Point)
    have h4 := Finset.card_singleton s
    omega
  obtain ⟨t, st, _, ct⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) h (by simp)
  obtain ⟨b, hb, tb⟩ := hc.2 t ct
  have sb := Finset.Subset.trans st tb
  exact ⟨b, hb, sb (by simp), sb (by simp), sb (by simp), sb (by simp)⟩

private theorem crossQuad {blocks : Finset Block} {x y : Point} (hc : ValidCover blocks)
    (G : Grid blocks x y) (R : Arms blocks x y)
    (d : Fin 6) (g a h b : Fin 3) (gh : g ≠ h) (p : Point) :
    (∃ i, hits (encode G R.X) d g a h b i ∧ p ∈ R.X i) ∨
    (∃ i, hits (encode G R.Y) d g a h b i ∧ p ∈ R.Y i) := by
  obtain ⟨B,hB,hd,hg,hh,hp⟩ := coverQuad hc (G.D d) (G.A g a) (G.A h b) p
  rcases R.all B hB with h4 | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact (G.no d g a h b gh B h4 hd hg hh).elim
  · exact .inl ⟨i, by simp [hits, encode, hd, hg, hh], hp⟩
  · exact .inr ⟨i, by simp [hits, encode, hd, hg, hh], hp⟩

/-- A covering with a shared-four pair supplies one joint assignment.
No independent relabelling of the point sets on the two sides is needed. -/
theorem ofCover (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y) (h14 : blocks.card = 14)
    (hNine : ∀ p : Point, 9 ≤ (blocks.filter (fun r => p ∈ r)).card)
    (hx : (blocks.filter (fun b => x ∈ b)).card = 9)
    (hy : (blocks.filter (fun b => y ∈ b)).card = 9)
    (hFour : (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4) :
    ∃ X Y : Side, Joint X Y := by
  obtain ⟨G⟩ := getGrid blocks hc x y hxy hFour
  obtain ⟨R⟩ := getArms blocks x y h14 hx hy hFour
  let X := encode G R.X
  let Y := encode G R.Y
  have pdeg (g a : Fin 3) : wt (X.P g a) + wt (Y.P g a) ≤ 3 := by
    have h := degree R h14 hNine (G.A g a)
    have := G.pno g a
    simp only [X, Y, wt, encode, decide_eq_true_eq]
    omega
  refine ⟨X,Y,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,pdeg,?_,?_,?_⟩
  · intro i
    exact loadGeometry G R.X i (freeOmissions blocks hc x y _ (R.mx i))
  · intro g a
    exact (Nat.le_add_right _ _).trans (pdeg g a)
  · intro d g a h b gh
    rcases crossQuad hc G R d g a h b gh x with ⟨i,hi,_⟩ | ⟨i,_,hi⟩
    · exact ⟨i,hi⟩
    · exact ((Finset.mem_filter.mp (R.my i)).2.2 hi).elim
  · intro i
    apply loadGeometry G R.Y i
    have e : originalShared4Free x y = originalShared4Free y x := Finset.erase_right_comm
    rw [e]
    exact freeOmissions blocks hc y x _ (R.my i)
  · intro g a
    exact (Nat.le_add_left _ _).trans (pdeg g a)
  · intro d g a h b gh
    rcases crossQuad hc G R d g a h b gh y with ⟨i,_,hi⟩ | ⟨i,hi,_⟩
    · exact ((Finset.mem_filter.mp (R.mx i)).2.2 hi).elim
    · exact ⟨i,hi⟩
  · intro d
    have h := degree R h14 hNine (G.D d)
    have hd := G.dno d
    have hX := complementary R.X (G.D d)
    have hY := complementary R.Y (G.D d)
    simp only [X, Y, wt, encode, decide_eq_true_eq]
    omega
  · intro d e g a h b _ gh
    simpa only [X, Y, encode, decide_eq_true_eq] using
      crossQuad hc G R d g a h b gh (G.D e)
  · intro d g a h b k c gh _ _
    simpa only [X, Y, encode, decide_eq_false_iff_not, not_not] using
      crossQuad hc G R d g a h b gh (G.A k c)


end C17_11_4.Fast94

namespace C17_11_4.Fast94

/-- Every joint assignment admits the same simultaneous relabelling
used in the first-side search, and every remaining lane has a verified
integer obstruction for its second side. -/
theorem noJoint (X Y : Side) (h : Joint X Y) : False := by
  obtain ⟨L,R,hLR,horder,hwt⟩ := normalize X Y h
  obtain ⟨j,hj,hagree⟩ := cover15 ⟨hLR.left,horder,hwt⟩
  exact terminal j hj R ((atLane_eq hagree).symm ▸ hLR)

/-- Two degree-nine points of an alleged fourteen-block covering
cannot share precisely four blocks under the degree-nine floor. -/
theorem exclusion (blocks : Finset Block) (hc : ValidCover blocks)
    (x y : Point) (hxy : x ≠ y) (h14 : blocks.card = 14)
    (hNine : ∀ p : Point, 9 ≤ (blocks.filter (fun r => p ∈ r)).card)
    (hx : (blocks.filter (fun b => x ∈ b)).card = 9)
    (hy : (blocks.filter (fun b => y ∈ b)).card = 9)
    (hFour : (blocks.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4) : False := by
  obtain ⟨X,Y,h⟩ := ofCover blocks hc x y hxy h14 hNine hx hy hFour
  exact noJoint X Y h

end C17_11_4.Fast94

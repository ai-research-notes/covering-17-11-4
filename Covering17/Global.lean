module

public import Covering17.C17CoverSpec
public import Covering17.Link
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Push

@[expose] public section

/-!
A bridge from the nine-row local classification to the original covering problem.
This module is conditional only on the classification and the earlier branch inputs.
-/

namespace C17_11_4.LinkReduction
open Finset Link9

abbrev Family := Finset Block

def inc (B : Family) (x : Point) : Family := B.filter (fun b => x ∈ b)
def deg (B : Family) (x : Point) : ℕ := (inc B x).card
def freq (B : Family) (x y : Point) : ℕ := (inc B x ∩ inc B y).card

variable {B : Family} {x y : Point}

private theorem incident_subset (B : Family) (x : Point) : inc B x ⊆ B := filter_subset _ _

private theorem degree_sum (B : Family) (h : ∀ b ∈ B, b.card = 11) :
    univ.sum (deg B) = B.card * 11 := by
  change ∑ p : Point, deg B p = B.card * 11
  simp only [deg, inc, card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _b ∈ B, (11 : ℕ) := by
      refine sum_congr rfl ?_
      intro b hb
      rw [← card_filter, filter_mem_eq_inter, univ_inter, h b hb]
    _ = _ := by simp

private theorem degree_pattern (hc : ValidCover B) (h14 : B.card = 14)
    (hmin : ∀ x, 9 ≤ deg B x) :
    ∃ e, deg B e = 10 ∧ ∀ x, x ≠ e → deg B x = 9 := by
  have total := degree_sum B hc.1
  rw [h14] at total
  have ex : ∃ e, 10 ≤ deg B e := by
    by_contra! h
    have t := sum_le_card_nsmul (univ : Finset Point) (deg B) 9 (fun x _ => Nat.le_of_lt_succ (h x))
    simp [Point] at t
    omega
  obtain ⟨e, he⟩ := ex
  have cut := sum_erase_add univ (deg B) (mem_univ e)
  change (univ.erase e).sum (deg B) + deg B e = univ.sum (deg B) at cut
  have size : ((univ : Finset Point).erase e).card = 16 := by
    rw [card_erase_of_mem (mem_univ _)]
    simp [Point]
  have low := card_nsmul_le_sum (univ.erase e) (deg B) 9 (fun x _ => hmin x)
  rw [size, smul_eq_mul] at low
  refine ⟨e, by omega, ?_⟩
  intro x hx
  have mn := hmin x
  by_contra ne
  have t := sum_lt_sum (s := univ.erase e) (f := fun _ => (9 : ℕ)) (g := deg B)
    (fun y _ => hmin y) ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩, by omega⟩
  rw [sum_const, size, smul_eq_mul] at t
  change 16 * 9 < (univ.erase e).sum (deg B) at t
  omega

private theorem high_neighbor (hc : ValidCover B) {e : Point} (he : deg B e = 10) :
    ∃ x, x ≠ e ∧ 7 ≤ freq B x e := by
  have total := degree_sum (inc B e) (fun b hb => hc.1 b (incident_subset _ _ hb))
  have self : deg (inc B e) e = 10 := by
    unfold deg inc
    rw [filter_true_of_mem (fun _ hb => (mem_filter.mp hb).2)]
    exact he
  have cut := sum_erase_add univ (deg (inc B e)) (mem_univ e)
  change (univ.erase e).sum (deg (inc B e)) + deg (inc B e) e = univ.sum (deg (inc B e)) at cut
  rw [total, self] at cut
  change (inc B e).card = 10 at he
  rw [he] at cut
  by_contra! h
  have t := sum_le_card_nsmul (univ.erase e) (deg (inc B e)) 6 (by
    intro y hy
    have eq : inc (inc B e) y = inc B y ∩ inc B e := by
      ext b
      simp [inc, and_left_comm, and_comm]
    unfold deg
    rw [eq]
    exact Nat.le_of_lt_succ (h y (mem_erase.mp hy).1))
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at t
  omega

private theorem cover_four (hc : ValidCover B) (x y z w : Point) :
    ∃ b ∈ B, x ∈ b ∧ y ∈ b ∧ z ∈ b ∧ w ∈ b := by
  let s : Block := {x,y,z,w}
  have hs : s.card ≤ 4 := by
    have a := card_insert_le x ({y,z,w} : Block)
    have b := card_insert_le y ({z,w} : Block)
    have c := card_insert_le z ({w} : Block)
    rw [card_singleton] at c
    unfold s
    omega
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simp [Point])
  obtain ⟨b, hb, htb⟩ := hc.2 t ht
  have hsb := hst.trans htb
  exact ⟨b, hb, hsb (by simp [s]), hsb (by simp [s]), hsb (by simp [s]), hsb (by simp [s])⟩

private theorem card_transport {α β : Type} [Fintype α] {S : Finset β}
    (e : α ≃ ↥S) (p : β → Prop) [DecidablePred p] :
    (univ.filter fun i => p (e i).val).card = (S.filter p).card := by
  refine card_bij (fun i _ => (e i).val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(e i).property, (mem_filter.mp hi).2⟩
  · exact fun i _ j _ hij => e.injective (Subtype.ext hij)
  · intro b hb
    obtain ⟨hbS, hp⟩ := mem_filter.mp hb
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hbS⟩
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; exact hp⟩, by rw [hi]⟩

private theorem share_floor (h14 : B.card = 14) :
    deg B x + deg B y ≤ 14 + freq B x y := by
  have h := card_union_add_card_inter (inc B x) (inc B y)
  have t := card_le_card (union_subset (incident_subset B x) (incident_subset B y))
  unfold deg freq
  omega

structure AtPoint (B : Family) (x : Point) where
  c : Col → Point
  inj : Function.Injective c
  avoids : ∀ i, c i ≠ x
  onto : ∀ y, y ≠ x → ∃ i, c i = y
  a : Table
  good : Good a
  exact_count : ∀ i, freq B x (c i) + (a i).card = 9
  shared : ∀ i j, 4 + (a i ∩ a j).card ≤ freq B (c i) (c j)
  same : ∀ i j, a i = a j → inc B x ∩ inc B (c i) = inc B x ∩ inc B (c j)

/-- Delete the pivot and index its nine incident rows. Columns record *omission*. -/
private theorem realize (hc : ValidCover B) (h14 : B.card = 14)
    (hmin : ∀ x, 9 ≤ deg B x)
    (h5 : ∀ x y, x ≠ y → deg B x = 9 → deg B y = 9 → 5 ≤ freq B x y)
    (hx : deg B x = 9) : Nonempty (AtPoint B x) := by
  let S := (univ : Finset Point).erase x
  let P := inc B x
  let ec : Col ≃ ↥S := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe]
    unfold S
    rw [card_erase_of_mem (mem_univ _)]
    simp [Point, Col])
  let er : Row ≃ ↥P := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact hx.symm)
  let c : Col → Point := fun i => (ec i).val
  have avoids : ∀ i, c i ≠ x := fun i => (mem_erase.mp (ec i).property).1
  let a : Table := fun i => univ.filter (fun r => c i ∉ (er r).val)
  have exact_count : ∀ i, freq B x (c i) + (a i).card = 9 := by
    intro i
    have h := card_filter_add_card_filter_not (s := P) (fun b => c i ∈ b)
    have t : (P.filter (fun b => c i ∈ b)) = inc B x ∩ inc B (c i) := by
      ext b
      simp [P, inc, and_left_comm, and_comm]
      exact fun _ h _ => h
    rw [t, ← card_transport er (fun b => c i ∉ b)] at h
    exact h.trans hx
  have good : Good a := by
    constructor
    · intro i
      have hm := hmin (c i)
      have t := exact_count i
      have s := share_floor (x := x) (y := c i) h14
      by_cases hi : deg B (c i) = 9
      · have h := h5 x (c i) (avoids i).symm hx hi
        omega
      · omega
    · intro r
      have hb : (er r).val ∈ inc B x := (er r).property
      obtain ⟨hbB, hbx⟩ := mem_filter.mp hb
      have eq : (univ.filter (fun i => r ∈ a i)) =
          (univ.filter (fun i => (ec i).val ∉ (er r).val)) := by
        ext i
        simp [a, c]
      have gone : S.filter (fun p => p ∉ (er r).val) = univ \ (er r).val := by
        ext p
        simp only [S, mem_filter, mem_erase, mem_univ, mem_sdiff]
        exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨⟨by rintro rfl; exact h.2 hbx, trivial⟩, h.2⟩⟩
      rw [eq, card_transport ec (fun p => p ∉ (er r).val), gone,
        card_sdiff_of_subset (subset_univ _), hc.1 _ hbB]
      simp [Point]
    · intro i j k bad
      obtain ⟨b, hb, hbx, hi, hj, hk⟩ := cover_four hc x (c i) (c j) (c k)
      obtain ⟨r, hr⟩ := er.surjective ⟨b, mem_filter.mpr ⟨hb, hbx⟩⟩
      have miss : r ∈ a i ∪ a j ∪ a k := by rw [bad]; exact mem_univ _
      simp [a, hr, hi, hj, hk] at miss
  refine ⟨⟨c, fun _ _ h => ec.injective (Subtype.ext h), avoids, ?_, a, good,
    exact_count, ?_, ?_⟩⟩
  · intro y hy
    obtain ⟨i, hi⟩ := ec.surjective ⟨y, mem_erase.mpr ⟨hy, mem_univ _⟩⟩
    exact ⟨i, by unfold c; rw [hi]⟩
  · intro i j
    let U := inc B (c i) ∪ inc B (c j)
    have count : (a i ∩ a j).card ≤ (B \ U).card := by
      have eq : a i ∩ a j = univ.filter (fun r => c i ∉ (er r).val ∧ c j ∉ (er r).val) := by
        ext r
        simp [a]
      rw [eq, card_transport er (fun b => c i ∉ b ∧ c j ∉ b)]
      apply card_le_card
      intro b hb
      obtain ⟨hbp, hi, hj⟩ := mem_filter.mp hb
      exact mem_sdiff.mpr ⟨incident_subset _ _ hbp, fun h =>
        (mem_union.mp h).elim (fun t => hi (mem_filter.mp t).2) (fun t => hj (mem_filter.mp t).2)⟩
    have hU : U ⊆ B := union_subset (incident_subset _ _) (incident_subset _ _)
    have small := card_le_card hU
    rw [card_sdiff_of_subset hU, h14] at count
    have eq : U.card + freq B (c i) (c j) = deg B (c i) + deg B (c j) :=
      card_union_add_card_inter _ _
    have u := hmin (c i)
    have v := hmin (c j)
    omega
  · intro i j eq
    ext b
    by_cases hb : b ∈ inc B x
    · obtain ⟨r, hr⟩ := er.surjective ⟨b, hb⟩
      have hiff : r ∈ a i ↔ r ∈ a j := by rw [eq]
      simp [a, hr] at hiff
      have hit : c i ∈ b ↔ c j ∈ b := not_iff_not.mp hiff
      simp [inc, hit]
    · simp [hb]

private theorem outside_large {P A : Family} (ha : 9 ≤ A.card) (he : (P ∩ A).card = 7) :
    2 ≤ (A \ P).card := by
  have h := card_sdiff_add_card_inter A P
  rw [inter_comm A P] at h
  omega

private theorem outside_disjoint {P A D : Family} (he : (P ∩ A).card = 7)
    (h : P ∩ A = P ∩ D) (h7 : (A ∩ D).card ≤ 7) : Disjoint (A \ P) (D \ P) := by
  have sub : P ∩ A ⊆ A ∩ D := by
    intro b hb
    exact mem_inter.mpr ⟨(mem_inter.mp hb).2, (mem_inter.mp (h ▸ hb : b ∈ P ∩ D)).2⟩
  have eq : P ∩ A = A ∩ D := eq_of_subset_of_card_le sub (by omega)
  apply disjoint_left.mpr
  intro b hb hd
  have h' := mem_inter.mpr ⟨(mem_sdiff.mp hb).1, (mem_sdiff.mp hd).1⟩
  rw [← eq] at h'
  exact (mem_sdiff.mp hb).2 (mem_inter.mp h').1

/-- Three equal two-element omission columns would require at least six
    disjoint positions in the five rows outside the pivot. -/
private theorem no_triple (h14 : B.card = 14) (hmin : ∀ x, 9 ≤ deg B x)
    (h7 : ∀ y z, y ≠ z → freq B y z ≤ 7) (hx : deg B x = 9)
    (L : AtPoint B x) : ¬ TripleTwo L.a := by
  rintro ⟨i,j,k,hij,hik,hjk,hij',hik',hi⟩
  let P := inc B x
  let A : Col → Family := fun n => inc B (L.c n)
  have inside : (P ∩ A i).card = 7 := by
    change freq B x (L.c i) = 7
    have h := L.exact_count i
    omega
  have ij : P ∩ A i = P ∩ A j := L.same i j hij'
  have ik : P ∩ A i = P ∩ A k := L.same i k hik'
  have i2 := outside_large (hmin _) inside
  have j2 := outside_large (hmin _) (ij ▸ inside : (P ∩ A j).card = 7)
  have k2 := outside_large (hmin _) (ik ▸ inside : (P ∩ A k).card = 7)
  have dij := outside_disjoint inside ij (h7 _ _ (L.inj.ne hij))
  have dik := outside_disjoint inside ik (h7 _ _ (L.inj.ne hik))
  have djk := outside_disjoint (ij ▸ inside : (P ∩ A j).card = 7)
    (ij.symm.trans ik) (h7 _ _ (L.inj.ne hjk))
  have sub (t) : A t \ P ⊆ B \ P := sdiff_subset_sdiff (incident_subset B _) (Subset.refl _)
  have bound := card_le_card (union_subset (union_subset (sub i) (sub j)) (sub k))
  have size : P.card = 9 := hx
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dik, djk⟩),
    card_union_of_disjoint dij, card_sdiff_of_subset (incident_subset B x),
    h14, size] at bound
  unfold A at bound
  omega

def HasFork (B : Family) (x : Point) (r : ℕ) : Prop :=
  ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ r ≤ freq B x y ∧ 7 ≤ freq B x z

private theorem fork_lift (L : AtPoint B x) {r : ℕ} {i : Col} (h : Fork L.a r i) :
    HasFork B (L.c i) (4 + r) := by
  obtain ⟨j,k,hij,hik,hjk,hj,hk⟩ := h
  exact ⟨L.c j, L.c k, L.inj.ne hij, L.inj.ne hik, L.inj.ne hjk,
    le_trans (Nat.add_le_add_left hj 4) (L.shared i j),
    le_trans (Nat.add_le_add_left hk 4) (L.shared i k)⟩

private theorem ordinary_fork (L : AtPoint B x) {e : Point}
    (ordinary : ∀ z, z ≠ e → deg B z = 9) {r : ℕ} (h : Forks L.a r) :
    ∃ y, deg B y = 9 ∧ HasFork B y (4 + r) := by
  obtain ⟨i,j,hij,hi,hj⟩ := h
  by_cases h : L.c i = e
  · have hjne : L.c j ≠ e := fun eq => hij (L.inj (h.trans eq.symm))
    exact ⟨_, ordinary _ hjne, fork_lift L hj⟩
  · exact ⟨_, ordinary _ h, fork_lift L hi⟩

private theorem single_blocks_fork (L : AtPoint B x) (h : Single L.a) : ¬ HasFork B x 7 := by
  rintro ⟨y,z,hxy,hxz,hyz,hy,hz⟩
  obtain ⟨i, rfl⟩ := L.onto y hxy.symm
  obtain ⟨j, rfl⟩ := L.onto z hxz.symm
  have si := L.exact_count i
  have sj := L.exact_count j
  exact hyz (congrArg L.c (h i j (by omega) (by omega)))

private theorem small_col (L : AtPoint B x) (hne : x ≠ y) {n : ℕ}
    (h : 9 ≤ n + freq B x y) : ∃ i, (L.a i).card ≤ n := by
  obtain ⟨i, rfl⟩ := L.onto y hne.symm
  have hi := L.exact_count i
  exact ⟨i, by omega⟩

/-- A hypothetical 14-block cover with all degrees at least nine and no
ordinary pair sharing only four rows contradicts the local law. -/
theorem exclude (law : LocalLaw) (B : Finset Block) (hc : ValidCover B)
    (h14 : B.card = 14) (hmin : ∀ x, 9 ≤ deg B x)
    (h5 : ∀ x y, x ≠ y → deg B x = 9 → deg B y = 9 → 5 ≤ freq B x y) : False := by
  obtain ⟨e, he, ordinary⟩ := degree_pattern hc h14 hmin
  have lift := fun (x : Point) (hx : deg B x = 9) => realize hc h14 hmin h5 hx
  -- An 8-fold pair at an ordinary point forces another ordinary pivot
  -- simultaneously incident with an 8-fold and a 7-fold pair.
  have no8 (x y : Point) (hx : deg B x = 9) (hxy : x ≠ y) : freq B x y ≤ 7 := by
    by_contra! hi
    obtain ⟨L⟩ := lift x hx
    have col := small_col L hxy (n := 1) (by omega)
    obtain ⟨u, hu, v, w, huv, huw, hvw, hv, hw⟩ :=
      ordinary_fork L ordinary ((law L.a L.good).1 col).2
    obtain ⟨M⟩ := lift u hu
    have col' := small_col M huv (n := 1) (by omega)
    exact single_blocks_fork M ((law M.a M.good).1 col').1
      ⟨v, w, huv, huw, hvw, by omega, hw⟩
  have h7 (x y : Point) (hxy : x ≠ y) : freq B x y ≤ 7 := by
    by_cases hx : x = e
    · have hy : y ≠ e := fun h => hxy (hx.trans h.symm)
      have h := no8 y x (ordinary y hy) hxy.symm
      unfold freq
      rw [inter_comm]
      exact h
    · exact no8 x y (ordinary x hx) hxy
  -- Thus no two columns can share four omissions. Three identical
  -- size-two columns would also contradict the seven-row bound.
  have law7 {x y : Point} (hx : deg B x = 9) (hxy : x ≠ y) (high : 7 ≤ freq B x y)
      (L : AtPoint B x) : Single L.a ∧ Forks L.a 3 := by
    have col := small_col L hxy (n := 2) (by omega)
    rcases (law L.a L.good).2 col with rep | tri | good
    · obtain ⟨i, j, hij, big⟩ := rep
      have lo := L.shared i j
      have up := h7 _ _ (L.inj.ne hij)
      omega
    · exact (no_triple h14 hmin h7 hx L tri).elim
    · exact good
  -- A high neighbor of the unique degree-ten point now forces the
  -- same contradiction for pairs sharing seven rows.
  obtain ⟨x,hxe,hx⟩ := high_neighbor hc he
  have dx := ordinary x hxe
  obtain ⟨L⟩ := lift x dx
  obtain ⟨u, hu, fork⟩ := ordinary_fork L ordinary (law7 dx hxe hx L).2
  obtain ⟨M⟩ := lift u hu
  obtain ⟨v,w,huv,huw,hvw,hv,hw⟩ := fork
  exact single_blocks_fork M (law7 hu huv hv M).1 ⟨v,w,huv,huw,hvw,hv,hw⟩


/-- The original filter-based interface. Its final premise is filled by
`Fast94.exclusion B hc x y hxy h14 hmin hx hy`. -/
theorem excludeFilter (law : LocalLaw) (B : Finset Block) (hc : ValidCover B)
    (h14 : B.card = 14) (hmin : ∀ p : Point, 9 ≤ (B.filter (fun b => p ∈ b)).card)
    (no4 : ∀ x y : Point, x ≠ y →
      (B.filter (fun b => x ∈ b)).card = 9 →
      (B.filter (fun b => y ∈ b)).card = 9 →
      (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = 4 → False) : False := by
  refine exclude law B hc h14 hmin ?_
  intro x y hxy hx hy
  have h := share_floor (x := x) (y := y) h14
  have ne : freq B x y ≠ 4 := by
    have eq : B.filter (fun b => x ∈ b ∧ y ∈ b) = inc B x ∩ inc B y := by
      ext b
      simp only [mem_filter, inc, mem_inter]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    intro four
    apply no4 x y hxy hx hy
    rw [eq]
    exact four
  omega

end C17_11_4.LinkReduction

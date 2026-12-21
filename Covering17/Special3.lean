module

public import Covering17.Spec8

@[expose] public section

/-!
For model 2 (type III), a second degree-eight point gives two complementary
triples of residual rows. Counts of columns crossing individual rows of these
triples form a 3-by-3 matrix with all line sums four. It contains a diagonal
of entries at least 2, 2, 1 in some order. Each of the eight original labels
occurs exactly twice, so these three cells have differently labelled
representatives. Their residual masks cover every row. Any three distinct
labels in model 2 can be extended to cover all eight original rows, giving the
forbidden quadruple.

Only the small fixed identities of the eight labels are computed. In particular,
there is no enumeration of six-row completions.
-/

namespace Link8
namespace S3

abbrev Row := Fin 6
abbrev colour (p : Col) : Nat := code 2 p

def group (i : Col) : Fin 8 := ⟨i.val / 2, by omega⟩
def rep (g : Fin 8) : Col := ⟨2 * g.val, by omega⟩

theorem eq_rep : ∀ p : Col, colour p = colour (rep (group p)) := by decide +kernel

theorem twin_exists : ∀ i : Col, ∃ j : Col, i ≠ j ∧ colour i = colour j := by
  decide +kernel

theorem twice : ∀ i j k : Col, i ≠ j → i ≠ k →
    colour i = colour j → colour i = colour k → j = k := by
  have eq : ∀ i j : Col, colour i = colour j → i.val / 2 = j.val / 2 := by decide +kernel
  intro i j k hij hik cij cik
  have e := eq i j cij
  have f := eq i k cik
  have a : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have b : i.val ≠ k.val := fun h => hik (Fin.ext h)
  apply Fin.ext
  omega

theorem col_size : ∀ i : Col, (model 2 i).card = 3 := by
  decide +kernel

theorem model_eq {i j : Col} (h : colour i = colour j) :
    model 2 i = model 2 j := by
  change code 2 i = code 2 j at h
  unfold model
  rw [h]

theorem common_lt : ∀ i j : Col, colour i ≠ colour j →
    (model 2 i ∩ model 2 j).card ≤ 1 := by
  have h : ∀ i j : Fin 8, colour (rep i) ≠ colour (rep j) →
      (model 2 (rep i) ∩ model 2 (rep j)).card ≤ 1 := by decide +kernel
  intro i j hij
  rw [model_eq (eq_rep i), model_eq (eq_rep j)]
  apply h
  rwa [← eq_rep i, ← eq_rep j]

set_option maxHeartbeats 1000000 in
theorem extend_three : ∀ i j k : Fin 8, colour (rep i) ≠ colour (rep j) →
    colour (rep i) ≠ colour (rep k) → colour (rep j) ≠ colour (rep k) →
    ∃ l : Fin 8, colour (rep i) ||| colour (rep j) ||| colour (rep k) ||| colour (rep l) = 255 := by
  decide +kernel

theorem coverA {i j k : Col} (hij : colour i ≠ colour j)
    (hik : colour i ≠ colour k) (hjk : colour j ≠ colour k) :
    ∃ l : Col, model 2 i ∪ model 2 j ∪ model 2 k ∪ model 2 l = Finset.univ := by
  rw [eq_rep i,eq_rep j] at hij
  rw [eq_rep i,eq_rep k] at hik
  rw [eq_rep j,eq_rep k] at hjk
  obtain ⟨u, h⟩ := extend_three _ _ _ hij hik hjk
  rw [← eq_rep i, ← eq_rep j, ← eq_rep k] at h
  let l := rep u
  refine ⟨l, Finset.eq_univ_iff_forall.mpr ?_⟩
  intro r
  have hb : (colour i ||| colour j ||| colour k ||| colour l).testBit r.val = true := by
    rw [h]
    change (2^8-1 : Nat).testBit r.val = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    exact r.isLt
  simpa [model, colour, Nat.testBit_or, or_assoc] using hb

variable {b : B} {i j : Col}

/-- The residual rows missed by the two copies of a special colour partition the six labels. -/
structure Pair (b : B) (i j : Col) : Prop where
  e : Extension (model 2) b
  ne : i ≠ j
  col : colour i = colour j
  l3 : (b i).card = 3
  r3 : (b j).card = 3
  split : b i ∪ b j = Finset.univ
  sep : Disjoint (b i) (b j)

theorem pair_of (e : Extension (model 2) b) (hi : (b i).card = 3)
    (ne : i ≠ j) (hc : colour i = colour j) : Pair b i j := by
  have h := e.special i j ne hi
  rw [model_eq hc, Finset.inter_self, col_size] at h
  have hcj := e.cap j
  have hh := Finset.card_union_add_card_inter (b i) (b j)
  have hj : (b j).card = 3 := by omega
  refine ⟨e,ne,hc,hi,hj,?_,?_⟩
  · exact (Finset.card_eq_iff_eq_univ _).mp (by simpa using h)
  · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

theorem Pair.swap (h : Pair b i j) : Pair b j i :=
  ⟨h.e,h.ne.symm,h.col.symm,h.r3,h.l3,by rw [Finset.union_comm,h.split],h.sep.symm⟩

/-- Every other column hits either one row on each side or none on either side. -/
theorem Pair.count (h : Pair b i j) {p : Col} (hp : p ≠ i) :
    (b p ∩ b j).card = (model 2 i ∩ model 2 p).card := by
  have eq : b i ∪ b p = b i ∪ (b p ∩ b j) := by
    ext a
    have hu : a ∈ b i ∨ a ∈ b j := Finset.mem_union.mp (h.split.symm ▸ Finset.mem_univ a)
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  have sep : Disjoint (b i) (b p ∩ b j) := by
    exact Finset.disjoint_left.mpr fun _ hi hq =>
      Finset.disjoint_left.mp h.sep hi (Finset.mem_inter.mp hq).2
  have hm := h.e.special _ _ hp.symm h.l3
  rw [eq, Finset.card_union_of_disjoint sep, h.l3] at hm
  exact Nat.add_left_cancel hm

theorem Pair.balanced (h : Pair b i j) {p : Col} (hp : p ≠ i) (hq : p ≠ j) :
    (b p ∩ b i).card = (b p ∩ b j).card ∧ (b p ∩ b i).card ≤ 1 := by
  have diff : colour i ≠ colour p := fun hh => hq (twice i p j hp.symm h.ne hh h.col)
  rw [h.swap.count hq, h.count hp, ← model_eq h.col]
  exact ⟨rfl,common_lt i p diff⟩

def hit (b : B) (x : Row) : Finset Col := Finset.univ.filter fun p => x ∈ b p

def cell (b : B) (x y : Row) : Finset Col := hit b x ∩ hit b y

@[simp] theorem mem_cell {x y : Row} {p : Col} :
    p ∈ cell b x y ↔ x ∈ b p ∧ y ∈ b p := by simp [cell,hit]

theorem cell_comm (b : B) (x y : Row) : cell b x y = cell b y x :=
  Finset.inter_comm _ _

theorem Pair.p_other (h : Pair b i j) {x y : Row} (hx : x ∈ b i) (hy : y ∈ b j)
    {p : Col} (hp : p ∈ cell b x y) : p ≠ i ∧ p ≠ j := by
  rw [mem_cell] at hp
  constructor
  · rintro rfl
    exact Finset.disjoint_left.mp h.sep hp.2 hy
  · rintro rfl
    exact Finset.disjoint_left.mp h.sep hx hp.1

theorem Pair.disjoint (h : Pair b i j) {x y u v : Row}
    (hx : x ∈ b i) (hy : y ∈ b j) (hu : u ∈ b i) (hne : x ≠ u) :
    Disjoint (cell b x y) (cell b u v) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨p1,p2⟩ := h.p_other hx hy hp
  have hm := (h.balanced p1 p2).2
  exact Nat.not_lt_of_le hm (Finset.one_lt_card.mpr
    ⟨x, Finset.mem_inter.mpr ⟨(mem_cell.mp hp).1,hx⟩,
     u, Finset.mem_inter.mpr ⟨(mem_cell.mp hq).1,hu⟩,hne⟩)

theorem Pair.row (h : Pair b i j) {x a c d : Row}
    (hx : x ∈ b i) (ha : b j = {a,c,d}) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    (cell b x a).card + (cell b x c).card + (cell b x d).card = 4 := by
  have hab : a ∈ b j := by simp [ha]
  have hcb : c ∈ b j := by simp [ha]
  have hdb : d ∈ b j := by simp [ha]
  have dis (u v : Row) (hu : u ∈ b j) (hv : v ∈ b j) (hne : u ≠ v) :
      Disjoint (cell b x u) (cell b x v) := by
    rw [cell_comm b x u, cell_comm b x v]
    exact h.swap.disjoint hu hx hv hne
  have eq : cell b x a ∪ cell b x c ∪ cell b x d = (hit b x).erase i := by
    ext p
    simp only [Finset.mem_union, Finset.mem_erase]
    constructor
    · intro hp
      rcases hp with ((p1|p2)|p3)
      · exact ⟨(h.p_other hx hab p1).1,(Finset.mem_inter.mp p1).1⟩
      · exact ⟨(h.p_other hx hcb p2).1,(Finset.mem_inter.mp p2).1⟩
      · exact ⟨(h.p_other hx hdb p3).1,(Finset.mem_inter.mp p3).1⟩
    · rintro ⟨p1,ph⟩
      have hxp : x ∈ b p := (Finset.mem_filter.mp ph).2
      have p2 : p ≠ j := by
        rintro rfl
        exact Finset.disjoint_left.mp h.sep hx hxp
      have pos : 0 < (b p ∩ b j).card := by
        rw [← (h.balanced p1 p2).1]
        exact Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hxp,hx⟩⟩
      obtain ⟨y,hy⟩ := Finset.card_pos.mp pos
      obtain ⟨hyp,hyj⟩ := Finset.mem_inter.mp hy
      simp only [ha, Finset.mem_insert, Finset.mem_singleton] at hyj
      rcases hyj with rfl | rfl | rfl
      · exact .inl (.inl (mem_cell.mpr ⟨hxp,hyp⟩))
      · exact .inl (.inr (mem_cell.mpr ⟨hxp,hyp⟩))
      · exact .inr (mem_cell.mpr ⟨hxp,hyp⟩)
  rw [← Finset.card_union_of_disjoint (dis a c hab hcb hac),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨dis a d hab hdb had, dis c d hcb hdb hcd⟩),
    eq, Finset.card_erase_of_mem (by simp [hit,hx]),hit,h.e.rows]

theorem avoid {X : Finset Col} (hx : 1 < X.card) {k : Col} (hk : k ∉ X) :
    ∃ p ∈ X, colour p ≠ colour k := by
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp hx
  by_cases h : colour p = colour k
  · refine ⟨q,hq,fun hh => ne ?_⟩
    exact twice k p q (fun e => hk (e.symm ▸ hp)) (fun e => hk (e.symm ▸ hq)) h.symm hh.symm
  · exact ⟨p,hp,h⟩

/-- Two double cells and a positive cell have representatives of three colours. -/
theorem rainbow {X Y Z : Finset Col} (xy : Disjoint X Y) (xz : Disjoint X Z)
    (yz : Disjoint Y Z) (hx : 1 < X.card) (hy : 1 < Y.card) (hz : 0 < Z.card) :
    ∃ p ∈ X, ∃ q ∈ Y, ∃ r ∈ Z,
      colour p ≠ colour q ∧ colour p ≠ colour r ∧ colour q ≠ colour r := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hz
  have rx := Finset.disjoint_left.mp xz.symm hr
  have ry := Finset.disjoint_left.mp yz.symm hr
  by_cases hit : ∃ p ∈ X, colour p = colour r
  · obtain ⟨a,ha,ca⟩ := hit
    obtain ⟨p,hp,cp⟩ := avoid hx rx
    obtain ⟨q,hq,cq⟩ := avoid hy (Finset.disjoint_left.mp xy hp)
    refine ⟨p,hp,q,hq,r,hr,Ne.symm cq,cp,fun hc => ?_⟩
    have eq := twice r a q (fun e => rx (e.symm ▸ ha)) (fun e => ry (e.symm ▸ hq))
      ca.symm hc.symm
    exact Finset.disjoint_left.mp xy ha (eq.symm ▸ hq)
  · obtain ⟨q,hq,cq⟩ := avoid hy ry
    obtain ⟨p,hp,cp⟩ := avoid hx (Finset.disjoint_left.mp xy.symm hq)
    exact ⟨p,hp,q,hq,r,hr,cp,fun hh => hit ⟨p,hp,hh⟩,cq⟩

theorem Pair.noDiag (h : Pair b i j) {x y z a c d : Row}
    (hl : b i = {x,y,z}) (hr : b j = {a,c,d})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (h1 : 1 < (cell b x a).card) (h2 : 1 < (cell b y c).card)
    (h3 : 0 < (cell b z d).card) : False := by
  have xi : x ∈ b i := by simp [hl]
  have yi : y ∈ b i := by simp [hl]
  have zi : z ∈ b i := by simp [hl]
  have aj : a ∈ b j := by simp [hr]
  have cj : c ∈ b j := by simp [hr]
  obtain ⟨p,hp,q,hq,r,hr',cpq,cpr,cqr⟩ := rainbow
    (h.disjoint xi aj yi xy) (h.disjoint xi aj zi xz) (h.disjoint yi cj zi yz) h1 h2 h3
  obtain ⟨s,hs⟩ := coverA cpq cpr cqr
  apply h.e.four p q r s hs
  obtain ⟨xp,ap⟩ := mem_cell.mp hp
  obtain ⟨yq,cq⟩ := mem_cell.mp hq
  obtain ⟨zr,dr⟩ := mem_cell.mp hr'
  apply Finset.eq_univ_iff_forall.mpr
  intro t
  have ht : t ∈ b i ∪ b j := by rw [h.split]; exact Finset.mem_univ _
  simp only [hl,hr,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with ((rfl|rfl|rfl)|(rfl|rfl|rfl)) <;>
    simp [xp,ap,yq,cq,zr,dr]

/-- Once a double cell is placed first, the remaining square has sum at
least six, and each of its row and column sums is at least two. -/
theorem matrix {a b c d e f g h i : Nat} (ra : a+b+c=4) (rd : d+e+f=4) (rg : g+h+i=4)
    (ca : a+d+g=4) (cb : b+e+h=4) (ha : 1 < a) :
    (1 < e ∧ 0 < i) ∨ (1 < f ∧ 0 < h) ∨ (1 < h ∧ 0 < f) ∨ (1 < i ∧ 0 < e) := by
  omega

theorem Pair.heavy (h : Pair b i j) {x y z a c d : Row}
    (hl : b i = {x,y,z}) (hr : b j = {a,c,d})
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (heavy : 1 < (cell b x a).card) : False := by
  have row (t : Row) (ht : t ∈ b i) := h.row ht hr ac ad cd
  have col (t : Row) (ht : t ∈ b j) :
      (cell b x t).card + (cell b y t).card + (cell b z t).card = 4 := by
    rw [cell_comm b x t, cell_comm b y t, cell_comm b z t]
    exact h.swap.row ht hl xy xz yz
  have l' : b i = {x,z,y} := by rw [hl,Finset.pair_comm y z]
  have r' : b j = {a,d,c} := by rw [hr,Finset.pair_comm c d]
  have m := matrix (row x (by simp [hl])) (row y (by simp [hl])) (row z (by simp [hl]))
    (col a (by simp [hr])) (col c (by simp [hr])) heavy
  rcases m with ⟨h2,h3⟩|⟨h2,h3⟩|⟨h2,h3⟩|⟨h2,h3⟩
  · exact h.noDiag hl hr xy xz yz heavy h2 h3
  · exact h.noDiag hl r' xy xz yz heavy h2 h3
  · exact h.noDiag l' hr xz xy (Ne.symm yz) heavy h2 h3
  · exact h.noDiag l' r' xz xy (Ne.symm yz) heavy h2 h3

theorem Pair.impossible (h : Pair b i j) : False := by
  obtain ⟨x,y,z,xy,xz,yz,hl⟩ := Finset.card_eq_three.mp h.l3
  obtain ⟨a,c,d,ac,ad,cd,hr⟩ := Finset.card_eq_three.mp h.r3
  have row := h.row (x := x) (by simp [hl]) hr ac ad cd
  have there : 1 < (cell b x a).card ∨ 1 < (cell b x c).card ∨ 1 < (cell b x d).card := by omega
  rcases there with ha | hc | hd
  · exact h.heavy hl hr xy xz yz ac ad cd ha
  · have hr' : b j = {c,a,d} := by rw [hr, Finset.insert_comm a c]
    exact h.heavy hl hr' xy xz yz (Ne.symm ac) cd ad hc
  · have hr' : b j = {d,a,c} := by rw [hr, Finset.pair_comm c d, Finset.insert_comm a d]
    exact h.heavy hl hr' xy xz yz (Ne.symm ad) (Ne.symm cd) ac hd

end S3

/-- Excludes a second degree-eight point in the third local model. -/
theorem special3 (b : B) (e : Extension (model 2) b)
    (h : ∃ i, (b i).card = 3) : False := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,ne,col⟩ := S3.twin_exists i
  exact (S3.pair_of e hi ne col).impossible

end Link8

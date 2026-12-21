module

public import Covering17.Balance
public import Covering17.FastBits9

@[expose] public section

namespace Link9
open Bit

theorem eqWt_test {n : Nat} (hn : n < 512) (w : Nat) :
    (eqWt w).testBit n = true ↔ wt n = w := by
  rw [eqWt,Nat.testBit_and,inv_test hn,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,ge_test hn _ _ _ (by decide),ge_test hn _ _ _ (by decide),pc_mask,pc_wt]
  omega

structure Box where
  rev : List Nat
  ws : List Nat
  dom : Nat
  sy : Nat
  strict : Bool
  deriving DecidableEq, Repr

namespace Box
structure Fits (b : Box) (l : List Nat) : Prop where
  valid : Candidate (b.rev.reverse ++ l)
  weights : l.map wt = b.ws
  allowed : ∀ m ∈ l, b.dom.testBit m = true
  ties : ∀ i, i < 8 → b.sy.testBit i = true →
    ∀ n ∈ b.rev, n.testBit i = n.testBit (i+1)
  uniq : b.strict = true → (l.filter fun m => wt m == 4).Nodup

def Closed (b : Box) : Prop := ∀ l, b.Fits l → False

def init (ws : List Nat) : Box := ⟨[],ws,all,255,ws.all (fun w => 2 ≤ w)⟩

theorem init_fits {l : List Nat} (h : Candidate l) : (init (l.map wt)).Fits l := by
  refine ⟨by simpa [init] using h,rfl,fun m hm => all_true (h.bound _ hm),by simp [init],?_⟩
  intro hs
  apply h.distinct
  exact fun m hm => of_decide_eq_true (List.all_eq_true.mp (show (l.map wt).all (fun w => decide (2 ≤ w)) = true from hs) _ (List.mem_map_of_mem hm))

def pool (b : Box) : Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun w _ _ => Nat.land (Nat.land b.dom (fastEqWt w)) (fastAligned b.sy)) b.ws

private theorem pool_cons (b : Box) (m : Nat) (l : List Nat) (h : b.ws = m :: l) :
    b.pool = b.dom &&& fastEqWt m &&& fastAligned b.sy := by
  unfold pool
  rw [h]
  rfl

theorem pool_hit {b : Box} {m : Nat} {l : List Nat} (h : b.Fits (m::l)) :
    b.pool.testBit m = true := by
  have hm := h.valid.bound m (by simp)
  have ha : ∀ i, i ≤ 8 → (aligned i b.sy).testBit m = true := by
    intro i
    induction i with
    | zero => exact fun _ => all_true hm
    | succ i ih =>
      intro hi
      have hi' : i < 8 := hi
      rw [aligned]
      split
      next hs =>
        rw [Nat.testBit_and,ih (by omega),Nat.testBit_or,inv_test hm,
          row_test hm (show i < 9 by omega),row_test hm (show i+1 < 9 by omega)]
        have u := h.valid.aligned b.rev.reverse m l rfl i hi' (fun n hn =>
          h.ties i hi' hs _ (List.mem_reverse.mp hn))
        cases t : m.testBit i
        · rfl
        · rw [u t];rfl
      next => exact ih (by omega)
  rw [pool_cons b _ _ h.weights.symm]
  simp only [fastEqWt_eq,fastAligned_eq]
  simp only [Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨h.allowed m (by simp),(eqWt_test hm _).mpr rfl⟩,ha 8 le_rfl⟩

def safeList (m : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) all
    (fun a _ rest => Nat.land (fastSafe (Nat.lor a m)) rest)

private theorem safeList_cons (m a : Nat) (l : List Nat) :
    safeList m (a::l) = fastSafe (a ||| m) &&& safeList m l := rfl

def geW (w : Nat) : Nat :=
  Bool.rec (ge 9 511 w)
    (Nat.land (Nat.shiftRight 0xfffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffefffefee8fffefee8fee8e880fffefee8fee8e880fee8e880e8808000fffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffefffffffefffefee8fffffffefffefee8fffefee8fee8e880fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffefffffffffffffffefffffffefffefee8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Nat.shiftLeft w 9)) all)
    (Nat.ble w 4)

theorem geW_eq (w : Nat) : geW w = ge 9 511 w := by
  by_cases h : w ≤ 4
  · have e : ∀ i : Fin 5, geW i = ge 9 511 i := by decide +kernel
    exact e ⟨w,by omega⟩
  · have hw : Nat.ble w 4 = false := by simp [← Bool.not_eq_true,Nat.ble_eq,h]
    rw [geW,hw]

def step (b : Box) (m : Nat) : Box :=
  List.rec (motive := fun _ => Box) b
    (fun w ws _ =>
      let up := Bool.rec (Nat.add m 1) m (b.strict && Nat.beq w 4)
      ⟨m::b.rev,ws,
       Nat.land (Nat.land b.dom (safeList m b.rev))
         (Nat.lor (Nat.xor all (geW w)) (Nat.sub (Nat.shiftLeft 1 up) 1)),
       Nat.land b.sy (Nat.xor all (Nat.xor m (Nat.shiftRight m 1))),b.strict⟩) b.ws

private theorem step_cons (b : Box) (m w : Nat) (ws : List Nat) (h : b.ws = w :: ws) :
    step b m =
    let up := if b.strict && w == 4 then m else m+1
    ⟨m::b.rev,ws,b.dom &&& safeList m b.rev &&& (inv (geW w) ||| (2^up-1)),
      b.sy &&& inv (m ^^^ (m >>> 1)),b.strict⟩ := by
  unfold step
  rw [h]
  change (⟨m :: b.rev,ws,b.dom &&& safeList m b.rev &&&
      (inv (geW w) ||| ((1 <<< (Bool.rec (m+1) m (b.strict && w == 4))) - 1)),
      b.sy &&& inv (m ^^^ (m >>> 1)), b.strict⟩ : Box) = _
  rw [Bool.rec_eq, Nat.shiftLeft_eq, one_mul]

theorem safe_ok {n v : Nat} (hn : n < 512) (hv : v < 512) (hd : v ||| n ≠ 511) :
    (safe 9 v).testBit n = true := by
  by_contra bad
  have p : ∀ k, k ≤ 9 → (safe k v).testBit n ≠ true →
      ∀ i < k, (v ||| n).testBit i = true := by
    intro k
    induction k with
    | zero => intro _ _ i hi;omega
    | succ k ih =>
      intro hk hs i hi
      rw [safe] at hs
      split at hs
      next e =>
        by_cases t : i = k
        · subst i;simp [Nat.testBit_or,e]
        · exact ih (by omega) hs _ (by omega)
      next e =>
        rw [Nat.testBit_or,inv_test hn,row_test hn (show k < 9 by omega)] at hs
        simp only [Ne, Bool.or_eq_true,Bool.not_eq_true',not_or] at hs
        by_cases t : i = k
        · subst i;rw [Nat.testBit_or,Bool.or_eq_true];exact .inr (by cases t : n.testBit k <;> simp_all)
        · exact ih (by omega) hs.1 _ (by omega)
  apply hd
  apply Nat.eq_of_testBit_eq
  intro i
  change _ = (2^9-1 : Nat).testBit i
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 9
  · simp [hi,p 9 le_rfl bad i hi]
  · have hl : 512 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 9 ≤ i by omega)
    simp [hi,Nat.testBit_or,Nat.testBit_lt_two_pow (lt_of_lt_of_le hn hl),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv hl)]
theorem step_fit {b : Box} {m : Nat} {l : List Nat} (h : b.Fits (m::l)) :
    (b.step m).Fits l := by
  have hc := h.valid
  have hb : ∀ a ∈ m::l, a < 512 := fun a ha => hc.bound _ (List.mem_append_right _ ha)
  have hm := hb m (by simp)
  have hstep : b.ws = wt m :: l.map wt := h.weights.symm
  have hsub : (m::l).Pairwise (fun a b => wt a = wt b → a ≥ b) :=
    (List.pairwise_append.mp hc.order).2.1
  rw [step_cons b m _ _ hstep]
  refine ⟨by simpa using hc,rfl,?_,?_,?_⟩
  · intro n hn
    have hn' : n ∈ m::l := .tail _ hn
    have hlt := hb _ hn'
    have hs : ∀ xs : List Nat, (∀ x ∈ xs, x ∈ b.rev) → (safeList m xs).testBit n = true := by
      intro xs hx
      induction xs with
      | nil => exact all_true hlt
      | cons a as ih =>
        rw [safeList_cons,fastSafe_eq,Nat.testBit_and,Bool.and_eq_true]
        refine ⟨?_,ih (fun x hh => hx x (.tail _ hh))⟩
        have ha : a ∈ b.rev.reverse ++ m::l := List.mem_append_left _ (List.mem_reverse.mpr (hx a (by simp)))
        exact safe_ok hlt (Nat.or_lt_two_pow (show a < 2^9 from hc.bound _ ha) (show m < 2^9 from hm))
          (hc.three a ha m (by simp) n (by simp [hn]))
    dsimp only
    rw [Nat.testBit_and,Nat.testBit_and,h.allowed n hn',hs b.rev (fun _ e => e),Nat.testBit_or,
        inv_test hlt,geW_eq,Nat.testBit_two_pow_sub_one]
    simp only [Bool.true_and,Bool.or_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,ge_test hlt 511 (wt m) 9 le_rfl,decide_eq_true_eq]
    rw [pc_mask,pc_wt]
    by_cases t : wt m ≤ wt n
    · have hw : wt m = wt n := by
        have z := (List.pairwise_cons.mp (List.pairwise_append.mp (show
            ((b.rev.reverse.map wt) ++ (wt m :: l.map wt)).Pairwise (· ≥ ·) by
              simpa using hc.sorted)).2.1).1 _ (List.mem_map_of_mem hn)
        omega
      have ho := (List.pairwise_cons.mp hsub).1 _ hn hw
      right
      split
      next eq =>
        rw [Bool.and_eq_true] at eq; obtain ⟨hy,hz⟩ := eq
        have hd := h.uniq hy
        simp only [List.filter_cons, hz, ite_true] at hd
        have ne : m ≠ n := by
          intro eq;subst n
          exact (List.nodup_cons.mp hd).1 (List.mem_filter.mpr ⟨hn,hz⟩)
        omega
      next => omega
    · exact Or.inl t
  · intro i hi ht a ha
    dsimp only at ht
    rw [Nat.testBit_and, inv_test (show i < 512 by omega),Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.add_comm 1] at ht
    rw [Bool.and_eq_true] at ht; obtain ⟨h1,h2⟩ := ht
    rcases List.mem_cons.mp ha with rfl|hh
    · cases e : a.testBit i <;> cases f : a.testBit (i+1) <;> simp [e,f] at h2 ⊢
    · exact h.ties i hi h1 a hh
  · intro hu
    have ht := h.uniq hu
    rw [List.filter_cons] at ht
    split at ht
    · exact (List.nodup_cons.mp ht).2
    · exact ht
end Box
end Link9

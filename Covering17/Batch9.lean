module

public import Covering17.Trim9
public import Covering17.Canonical
public import Covering17.Tag9
public import Covering17.Terminals
public import Covering17.Patterns

@[expose] public section

namespace Link9
open Bit
/-- A common prefix, with several possible remaining weight sequences. -/
structure Batch where
  base : Box
  tag : Nat
  deriving DecidableEq
namespace Batch

def alts (g : Batch) := Tag.alts g.tag

def applyW (g : Batch) (ws : List Nat) : Box := {g.base with ws := ws}
def Closed (g : Batch) : Prop := ∀ ws ∈ g.alts, (g.applyW ws).Closed

def nxt (g : Batch) (w m : Nat) : Batch :=
  ⟨(g.applyW [w]).step m,Tag.fst g.tag⟩

def side (g : Batch) (yes : Bool) : Batch :=
  ⟨g.base,if yes then Tag.fst g.tag else Tag.snd g.tag⟩

def fitsTop (g : Batch) (w : Nat) :=
  Nat.beq (Tag.kind g.tag) 2 && Nat.beq (Tag.weight g.tag) w

def trimOK (g : Batch) (i : Nat) (need : Bool) : Bool :=
  Nat.blt i 9 && Bool.rec (Nat.ble 6 (Box.tally i g.base.rev))
    (Nat.ble (Nat.add (Box.tally i g.base.rev) (Tag.size g.tag)) 6) need

theorem can_trim {g : Batch} {ws : List Nat} (hw : ws ∈ g.alts) (i : Nat) (need : Bool)
    (e : trimOK g i need = true) : (g.applyW ws).canTrim i need = true := by
  simpa only [Box.canTrim,applyW,Tag.mem_size hw,trimOK] using e

def slim (g : Batch) (i : Nat) (need : Bool) : Batch :=
  ⟨g.base.trim i need, g.tag⟩

def start (strict : Bool) : Batch :=
  ⟨⟨[],[],all,255,strict⟩,Tag.start strict⟩

theorem close_all (h0 : (start false).Closed) (h1 : (start true).Closed)
    (l : List Nat) (h : Candidate l) : False := by
  have g : ∀ strict, (start strict).Closed := by rintro (_|_); exact h0; exact h1
  exact g ((l.map wt).all (fun w => 2 ≤ w)) (l.map wt)
    (by rw [alts,start];dsimp only; rw [Tag.validStart];exact List.mem_filter.mpr ⟨weights_mem h,by simp⟩) l (Box.init_fits h)


def passed (p : List Nat → Bool) : List (List Nat) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun ws _ rest => Bool.rec false rest (p ws))

private theorem passed_eq (p : List Nat → Bool) (s : List (List Nat)) :
    passed p s = s.all p := by
  induction s with
  | nil => rfl
  | cons u us ih =>
    change (Bool.rec (motive := fun _ => Bool) false (passed p us) (p u)) = _
    rw [List.all_cons, ih]
    cases p u <;> rfl

def family (visit : Batch → Nat → Nat) (g : Batch) (w : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun q t => Bool.rec 0 t (Nat.beq q 0))
    (fun _ go q t =>
      let m := Nat.land t 511
      let u := visit (g.nxt w m) (Nat.shiftRight t 9)
      Bool.rec (go (Nat.land q (Nat.xor all (Nat.shiftLeft 1 m))) u) 0 (Nat.beq u 0))

private theorem family_zero (visit : Batch → Nat → Nat) (g : Batch) (w q t : Nat) :
    family visit g w 0 q t = if Nat.beq q 0 then t else 0 := by
  change Bool.rec (motive := fun _ => Nat) 0 t (Nat.beq q 0) = _
  rw [Bool.rec_eq]

private theorem family_succ (visit : Batch → Nat → Nat) (g : Batch) (w n q t : Nat) :
    family visit g w (n+1) q t =
    let m := Nat.land t 511
    let u := visit (g.nxt w m) (Nat.shiftRight t 9)
    if Nat.beq u 0 then 0 else family visit g w n (Nat.land q (inv (2^m))) u := by
  let m := Nat.land t 511
  let u := visit (g.nxt w m) (Nat.shiftRight t 9)
  change Bool.rec (motive := fun _ => Nat)
    (family visit g w n (Nat.land q (inv (1 <<< m))) u) 0 (Nat.beq u 0) = _
  rw [Bool.rec_eq, Nat.shiftLeft_eq, one_mul]

theorem family_sound {visit : Batch → Nat → Nat} (ih : ∀ b t, visit b t ≠ 0 → b.Closed)
    (g : Batch) (w n q t : Nat) (hk : family visit g w n q t ≠ 0)
    (ws : List Nat) (hw : w::ws ∈ g.alts) (hknd : Tag.kind g.tag = 2)
    (m : Nat) (l : List Nat) (h : (g.applyW (w::ws)).Fits (m::l)) (e : q.testBit m = true) : False := by
  induction n generalizing q t with
  | zero =>
    rw [family_zero] at hk
    split at hk
    next hx => simp [Nat.eq_of_beq_eq_true hx] at e
    next => contradiction
  | succ n hn =>
    rw [family_succ] at hk
    dsimp only at hk
    split at hk
    · contradiction
    next hx =>
      by_cases he : Nat.land t 511 = m
      · have hc := ih _ _ (fun eq => hx (by rw [eq]; rfl))
        rw [he] at hc
        exact hc ws (Tag.next_mem hw hknd).2 l (Box.step_fit h)
      apply hn _ _ hk
      have hm : m < 512 := h.valid.bound _ (by simp)
      change (q &&& inv (2 ^ (Nat.land t 511))).testBit m = true
      rw [Nat.testBit_and,inv_test hm,Nat.testBit_two_pow,e]
      simp; exact he


/-- A clip witness supplies the threshold lo, a subset s, upper bounds u by
weight in the tail, and an upper bound v for the first remaining column. -/
def narrowStep (g : Batch) (w lo s u v r q : Nat) : Nat :=
  Bool.rec q (Nat.land q (g.base.keep w lo s v r))
    (Tag.narrows g.base (Tag.fst g.tag) w lo s u v r)

private theorem narrowStep_hit {g : Batch} {w m q : Nat} {ws l : List Nat}
    (hw : w :: ws ∈ g.alts) (hknd : Tag.kind g.tag = 2) (h : (g.applyW (w::ws)).Fits (m::l))
    (e : q.testBit m = true) (lo s u v r : Nat) (hui : u < 32) :
    (narrowStep g w lo s u v r q).testBit m = true := by
  have he : wt m :: l.map wt = w :: ws := h.weights
  rw [narrowStep,Bool.rec_eq]
  split
  next ok =>
    obtain ⟨hm,hl⟩ := List.cons.inj he
    have budget := Tag.budget (Tag.next_mem hw hknd).2 u hui
    change Box.room (Tag.cap u) ws ≤ Tag.cost (Tag.fst g.tag) u at budget
    have ht : (g.applyW (w :: ws)).canNarrow w lo s (Tag.cap u) v r ws = true := by
      rw [Tag.narrows,Bool.and_eq_true, Nat.blt_eq] at ok
      rw [Box.canNarrow,Bool.and_eq_true,Nat.blt_eq]
      refine ⟨lt_of_le_of_lt (Nat.add_le_add_left budget _) ok.1,Tag.safe_all ok.2 ?_⟩
      intro x hx
      rw [←hl,List.mem_map] at hx
      obtain ⟨n,hn,rfl⟩ := hx
      exact h.valid.cap n (by simp [hn])
    have hk := Box.keep_hit (lo:=lo) (s:=s) (u:=Tag.cap u) (v:=v) (r:=r) h hm hl ht
    change (q &&& (g.applyW (w::ws)).keep w lo s v r).testBit m = true
    rw [Nat.testBit_and,e,hk]; rfl
  next => exact e

def narrow (g : Batch) (w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat)
    (fun _ => (g.applyW [w]).pool)
    (fun _ go a => narrowStep g w (Nat.land a 1023)
        (Nat.land (Nat.shiftRight a 10) 511) (Nat.land (Nat.shiftRight a 19) 31)
        (Nat.land (Nat.shiftRight a 24) 7) (Nat.land (Nat.shiftRight a 27) 511) (go (Nat.shiftRight a 36)))

private theorem narrow_hit {g : Batch} {w m : Nat} {ws l : List Nat}
    (hw : w :: ws ∈ g.alts) (hknd : Tag.kind g.tag = 2) (h : (g.applyW (w::ws)).Fits (m::l))
    (k a : Nat) : (narrow g w k a).testBit m = true := by
  induction k generalizing a with
  | zero => exact Box.pool_hit h
  | succ k ih =>
    exact narrowStep_hit hw hknd h (ih _) _ _ _ _ _ (Nat.lt_succ_of_le Nat.and_le_right)

def body (outs : List Batch) (go : Batch → Nat → Nat) (g : Batch) (t : Nat) : Nat :=
  let op := Nat.land t 7
  let a := Nat.shiftRight t 3
  let w := Nat.land a 7
  Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec 0 (let u := go (g.side true) (Nat.shiftRight a 3)
                    Bool.rec (go (g.side false) u) 0 (Nat.beq u 0)) (Nat.beq (Tag.kind g.tag) 3))
                (Bool.rec 0 (Nat.shiftRight a 3) (passed (fun ws => ws.contains w) g.alts && Nat.beq (Nat.land g.base.dom (fastEqWt w)) 0)) (Nat.beq op 6))
              (Bool.rec 0 (Nat.shiftRight a 12) (outs[Nat.land a 4095]? == some g)) (Nat.beq op 5))
            (Bool.rec 0 (a) (passed List.isEmpty g.alts && solutions.contains g.base.rev.reverse)) (Nat.beq op 4))
          (Bool.rec 0 (go (g.slim (Nat.land a 15) (a.testBit 4)) (Nat.shiftRight a 5)) (g.trimOK (Nat.land a 15) (a.testBit 4))) (Nat.beq op 3))
        (Bool.rec 0 (Nat.shiftRight a 100) (canonCheck g.base.rev (Nat.land a 1267650600228229401496703205375))) (Nat.beq op 2))
      (Bool.rec 0 (Nat.shiftRight a 14) (Tag.rejects g.base g.tag (Nat.land a 511) (Nat.land (Nat.shiftRight a 9) 31))) (Nat.beq op 1))
    (Bool.rec 0 (family go g w (Nat.land (Nat.shiftRight a 3) 127) (narrow g w (Nat.land (Nat.shiftRight a 10) 15) (Nat.shiftRight a 14)) (Nat.shiftRight a (Nat.add 14 (Nat.mul 36 (Nat.land (Nat.shiftRight a 10) 15))))) (g.fitsTop w)) (Nat.beq op 0)

def run (outs : List Batch) : Nat → Batch → Nat → Nat :=
  Nat.rec (motive := fun _ => Batch → Nat → Nat) (fun _ _ => 0)
    (fun _ go => body outs go)

private theorem run_succ (outs : List Batch) (k : Nat) (g : Batch) (t : Nat) :
    run outs (k+1) g t =
    let op := Nat.land t 7
    let a := Nat.shiftRight t 3
    let w := Nat.land a 7
    if op == 0 then
      if g.fitsTop w then
        family (run outs k) g w (Nat.land (Nat.shiftRight a 3) 127) (narrow g w (Nat.land (Nat.shiftRight a 10) 15) (Nat.shiftRight a 14)) (Nat.shiftRight a (Nat.add 14 (Nat.mul 36 (Nat.land (Nat.shiftRight a 10) 15))))
      else 0
    else if op == 1 then
      if Tag.rejects g.base g.tag (Nat.land a 511) (Nat.land (Nat.shiftRight a 9) 31) then Nat.shiftRight a 14 else 0
    else if op == 2 then
      if canonCheck g.base.rev (Nat.land a (2^100-1)) then Nat.shiftRight a 100 else 0
    else if op == 3 then
      let i := Nat.land a 15
      let need := a.testBit 4
      if g.trimOK i need then
        run outs k (g.slim i need) (Nat.shiftRight a 5) else 0
    else if op == 4 then
      if g.alts.all List.isEmpty && solutions.contains g.base.rev.reverse then a else 0
    else if op == 5 then
      if outs[Nat.land a 4095]? == some g then Nat.shiftRight a 12 else 0
    else if op == 6 then
      if g.alts.all (fun ws => ws.contains w) && (Nat.land g.base.dom (fastEqWt w) == 0) then Nat.shiftRight a 3 else 0
    else if Nat.beq (Tag.kind g.tag) 3 then
      let u := run outs k (g.side true) (Nat.shiftRight a 3)
      if u == 0 then 0 else run outs k (g.side false) u
    else 0 := by
  change body outs (run outs k) g t = _
  unfold body
  simp only [Bool.rec_eq, passed_eq]
  rfl

theorem run_sound {outs : List Batch} (ho : ∀ b ∈ outs, Closed b) (k : Nat)
    (g : Batch) (t : Nat) (hv : run outs k g t ≠ 0) : Closed g := by
  induction k generalizing g t with
  | zero => exact False.elim (hv rfl)
  | succ k ih =>
    intro ws hw l h
    rw [run_succ] at hv
    dsimp only at hv
    split at hv
    · split at hv
      next e =>
        simp only [fitsTop,Bool.and_eq_true,Nat.beq_eq] at e
        have f := (Tag.next_mem hw e.1).1
        rw [e.2] at f
        cases ws with
        | nil => contradiction
        | cons u ws =>
          replace f := (List.cons.inj f).1
          subst u
          cases l with
          | nil => cases h.weights
          | cons m l => exact family_sound ih g _ _ _ _ hv ws hw e.1 m l h (narrow_hit hw e.1 h _ _)
      next => contradiction
    split at hv
    · split at hv
      next e =>
        rw [Tag.rejects,Bool.and_eq_true,Nat.blt_eq] at e
        have b := Tag.budget hw (Nat.land (Nat.shiftRight (Nat.shiftRight t 3) 9) 31) (Nat.lt_succ_of_le Nat.and_le_right)
        apply Box.cut_sound (s := Nat.land (Nat.shiftRight t 3) 511)
          (u := Tag.cap (Nat.land (Nat.shiftRight (Nat.shiftRight t 3) 9) 31)) _ l h
        rw [Box.cut,Bool.and_eq_true,Nat.blt_eq]
        refine ⟨lt_of_le_of_lt (Nat.add_le_add_left b _) e.1,Tag.safe_all e.2 ?_⟩
        intro x hx
        change x ∈ ws at hx
        have hh : l.map wt = ws := h.weights
        rw [←hh,List.mem_map] at hx
        obtain ⟨n,hn,rfl⟩ := hx
        exact h.valid.cap n (List.mem_append_right _ hn)
      next => contradiction
    split at hv
    · split at hv
      next e => exact canon_sound e l h.valid.best
      next => contradiction
    split at hv
    · split at hv
      next e => exact ih _ _ hv ws hw l (Box.trim_fit h (can_trim hw _ _ e))
      next => contradiction
    split at hv
    · split at hv
      next e =>
        rw [Bool.and_eq_true,List.contains_iff_mem] at e
        have he := List.all_eq_true.mp e.1 ws hw
        have hw' : l.map wt = ws := h.weights
        simp only [←hw',List.isEmpty_iff,List.map_eq_nil_iff] at he
        subst l
        apply terminal h.valid
        simpa [applyW] using e.2
      next => contradiction
    split at hv
    · split at hv
      next e => exact ho g (List.mem_of_getElem? (beq_iff_eq.mp e)) ws hw l h
      next => contradiction
    split at hv
    · split at hv
      next e =>
        rw [Bool.and_eq_true,beq_iff_eq,fastEqWt_eq] at e
        have he := List.all_eq_true.mp e.1 ws hw
        have hw' : l.map wt = ws := h.weights
        simp only [List.contains_iff_mem,←hw',List.mem_map] at he
        obtain ⟨m,hm,eq⟩ := he
        have hlt := h.valid.bound _ (List.mem_append_right _ hm)
        have hh := congrArg (fun z : Nat => z.testBit m) e.2
        change (g.base.dom &&& eqWt _).testBit m = _ at hh
        have hit : g.base.dom.testBit m = true := h.allowed m hm
        simp only [Nat.testBit_and,hit,(eqWt_test hlt _).mpr eq,Nat.zero_testBit] at hh
        contradiction
      next => contradiction
    split at hv
    next ek =>
      split at hv
      · contradiction
      next e =>
        rcases Tag.split_mem hw (Nat.eq_of_beq_eq_true ek) with left|right
        · exact ih _ _ (fun eq => e (beq_iff_eq.mpr eq)) ws left l h
        · exact ih _ _ hv ws right l h
    next => contradiction
end Batch
end Link9

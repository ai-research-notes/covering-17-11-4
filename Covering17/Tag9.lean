module

public import Covering17.Tab9
public import Covering17.Patterns

@[expose] public section

/-!
All weight suffixes arising in this search fit in a small finite table.
We check each transition used in the table, including both sides of a
split. Each of the 32 room estimates is proved to dominate the sum for
every suffix at that state, even when several suffixes share the prefix.
-/
namespace Link9.Tag
open Box
def alts (t : Nat) := if t < total then sequences[t]?.getD [] else []
def size (t : Nat) := Nat.land (payload t) 31
def kind (t : Nat) := Nat.land (Nat.shiftRight (payload t) 5) 3
def weight (t : Nat) := Nat.land (Nat.shiftRight (payload t) 7) 7
def fst (t : Nat) := Nat.land (Nat.shiftRight (payload t) 10) 127
def snd (t : Nat) := Nat.land (Nat.shiftRight (payload t) 17) 127
def okay (t : Nat) (ws : List Nat) : Bool :=
  (ws.length == size t) &&
  (if kind t == 2 then ws == weight t :: ws.tail && (alts (fst t)).contains ws.tail
   else if kind t == 3 then (alts (fst t)).contains ws || (alts (snd t)).contains ws
   else true) &&
  ((List.range 32).all (fun i => Nat.ble (room (cap i) ws) (cost t i)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem valid : ∀ t : Fin total, (alts t).all (okay t) = true := by
  decide +kernel

theorem validStart (strict : Bool) :
    alts (start strict) = patterns.filter (fun ws => ws.all (fun w => 2 ≤ w) == strict) := by
  cases strict <;> decide +kernel

private theorem facts {t : Nat} {ws : List Nat} (h : ws ∈ alts t) : okay t ws = true := by
  have ht : t < total := by
    by_contra hn
    simp [alts,hn] at h
  exact List.all_eq_true.mp (valid ⟨t,ht⟩) _ h

theorem next_mem {t : Nat} {ws : List Nat} (h : ws ∈ alts t) (e : kind t = 2) :
    ws = weight t :: ws.tail ∧ ws.tail ∈ alts (fst t) := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (facts h)).1).2
  simpa only [e,beq_self_eq_true,ite_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] using v

theorem split_mem {t : Nat} {ws : List Nat} (h : ws ∈ alts t) (e : kind t = 3) :
    ws ∈ alts (fst t) ∨ ws ∈ alts (snd t) := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (facts h)).1).2
  simpa [e] using v

theorem mem_size {t : Nat} {ws : List Nat} (h : ws ∈ alts t) : ws.length = size t :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (facts h)).1).1

theorem budget {t : Nat} {ws : List Nat} (h : ws ∈ alts t) (i : Nat) (hi : i < 32) :
    room (cap i) ws ≤ cost t i :=
  Nat.ble_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (facts h)).2 _ (List.mem_range.mpr hi))

def safe (d s u : Nat) : Bool :=
  checkCap d s u 1 && checkCap d s u 2 && checkCap d s u 3 && checkCap d s u 4

theorem safe_all {d s u : Nat} (ok : safe d s u = true) {xs : List Nat}
    (hw : ∀ w ∈ xs, w ≤ 4) : xs.all (checkCap d s u) = true := by
  simp only [safe,Bool.and_eq_true] at ok
  apply List.all_eq_true.mpr
  intro w he
  have h := hw w he
  have : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · simp [checkCap,Nat.ble_eq]
  · exact ok.1.1.1
  · exact ok.1.1.2
  · exact ok.1.2
  · exact ok.2

def rejects (b : Box) (t s i : Nat) : Bool :=
  Nat.blt (Nat.add (consumed s b.rev) (cost t i)) (Nat.mul 6 (p9 s)) &&
    safe b.dom s (cap i)
def narrows (b : Box) (t w lo s i v r : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (consumed s b.rev) v) (cost t i)) (Nat.mul 6 (p9 s)) &&
    safe (Nat.land (b.tailDom w lo) (b.safeCore r)) s (cap i)
end Link9.Tag

module

public import Covering17.Data9

@[expose] public section

namespace Link9

def patterns : List (List Nat) :=
  [[4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 0, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 0, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 1, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 1, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 1, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 0],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 1, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 1, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 1, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 2, 2, 2, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 2, 2, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 2, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 1],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 2, 2, 2, 2],
   [4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 2, 2, 2],
   [4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 2, 2],
   [4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 2]]

/-- Enumerate nonincreasing lists with a cap, prescribed length and sum.
    The cap on the total eliminates infeasible prefixes. -/
def down : Nat → Nat → Nat → List (List Nat)
  | 0, _, s => if s = 0 then [[]] else []
  | n+1, cap, s =>
    if cap * (n+1) < s then []
    else (List.range (cap+1)).flatMap fun a =>
      if a ≤ s then (down n a (s-a)).map (a :: ·) else []

private theorem bound_sum {l : List Nat} {cap : Nat}
    (hcap : ∀ x ∈ l, x ≤ cap) : l.sum ≤ cap * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hcap x (by simp)
    have hs := ih (fun y hy => hcap y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem down_mem {l : List Nat} {cap : Nat}
    (hcap : ∀ x ∈ l, x ≤ cap) (hs : l.Pairwise (· ≥ ·)) :
    l ∈ down l.length cap l.sum := by
  induction l generalizing cap with
  | nil => simp [down]
  | cons x xs ih =>
    have hle := bound_sum hcap
    rw [List.sum_cons, List.length_cons] at hle
    rw [List.sum_cons, List.length_cons, down, ite_eq_right (Nat.not_lt.mpr hle)]
    refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr
      (Nat.lt_succ_of_le (hcap x (by simp))), ?_⟩
    rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    have hp := List.pairwise_cons.mp hs
    exact List.mem_map.mpr ⟨xs, ih hp.1 hp.2, rfl⟩

set_option maxRecDepth 4096 in
private theorem check_patterns : ∀ l ∈ down 16 4 54, (∃ x ∈ l, x ≤ 2) → l ∈ patterns := by
  decide +kernel

theorem weights_mem {l : List Nat} (h : Candidate l) : l.map wt ∈ patterns := by
  have hcap : ∀ x ∈ l.map wt, x ≤ 4 := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    exact h.cap m hm
  have hm := down_mem hcap h.sorted
  rw [List.length_map, h.len, h.total] at hm
  obtain ⟨m, hmem, hwt⟩ := h.small
  exact check_patterns _ hm ⟨wt m, List.mem_map.mpr ⟨m, hmem, rfl⟩, hwt⟩

end Link9

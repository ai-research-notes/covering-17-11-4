module

public import Covering17.Bits9
public import Covering17.Data9

@[expose] public section

namespace Link9.Bit

private theorem pc_prefix (m i : Nat) (hi : i ≤ 9) :
    pc i m = ((decode m).filter fun j => j.val < i).card := by
  induction i with
  | zero => simp [pc]
  | succ i ih =>
    have lt : i < 9 := by omega
    let k : Row := ⟨i,lt⟩
    rw [pc, ih (by omega)]
    by_cases hb : m.testBit i = true
    · have eq : ((decode m).filter fun j => j.val < i+1) =
          insert k ((decode m).filter fun j => j.val < i) := by
        ext j
        by_cases h : j.val = i
        · have hj : j = k := Fin.ext h
          simp [hj, decode, k, hb]
        · have hj : j ≠ k := fun h' => h (congrArg Fin.val h')
          simp [hj, show (j.val < i+1) ↔ (j.val < i) by omega]
      rw [eq, Finset.card_insert_of_notMem (by simp [k]), ite_eq_left hb]
    · have eq : ((decode m).filter fun j => j.val < i+1) =
          ((decode m).filter fun j => j.val < i) := by
        ext j
        by_cases h : j.val = i
        · simp [decode, h, hb]
        · simp [show (j.val < i+1) ↔ (j.val < i) by omega]
      rw [eq, ite_eq_right hb, Nat.add_zero]

theorem pc_wt (m : Nat) : pc 9 m = wt m := by
  rw [pc_prefix m 9 (by decide), Finset.filter_true_of_mem (fun j _ => j.isLt)]
  rfl

private theorem sum_indicator (l : List Nat) (p : Nat → Bool) :
    (l.map fun n => if p n then 1 else 0).sum = l.countP p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.countP_cons, ih, Nat.add_comm]

private theorem balance_prefix {l : List Nat} (h : Candidate l) (s i : Nat) (hi : i ≤ 9) :
    (l.map (fun m => pc i (m &&& s))).sum = 6 * pc i s := by
  induction i with
  | zero => simp [pc]
  | succ i ih =>
    simp only [pc, Nat.testBit_and]
    rw [List.sum_map_add, ih (by omega), sum_indicator l (fun m => m.testBit i && s.testBit i)]
    cases hs : s.testBit i <;> simp [h.rows i (by omega), Nat.mul_add]

theorem balance {l : List Nat} (h : Candidate l) (s : Nat) :
    (l.map (fun m => pc 9 (m &&& s))).sum = 6 * pc 9 s :=
  balance_prefix h s 9 (by decide)

theorem pc_mask (m : Nat) : pc 9 (m &&& 511) = pc 9 m := by
  rw [pc_wt, pc_wt]
  unfold wt
  congr 1
  ext j
  have t : (511 : Nat).testBit j.val = true := by
    change ((2:Nat)^9 - 1).testBit j.val = true
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true j.isLt]
  simp [decode, Nat.testBit_and, t]

end Link9.Bit

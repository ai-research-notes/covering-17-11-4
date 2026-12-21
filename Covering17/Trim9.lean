module

public import Covering17.Box9

@[expose] public section

namespace Link9.Box
open Bit

def tally (i : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 0
    (fun m _ t => Nat.add t (Nat.land (Nat.shiftRight m i) 1))

private theorem tally_eq (i : Nat) (xs : List Nat) :
    tally i xs = xs.countP (fun m => m.testBit i) := by
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    change tally i ms + ((m >>> i) &&& 1) = _
    rw [ih, List.countP_cons, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

def rowTable (i : Nat) : Nat :=
  Nat.land (Nat.shiftRight 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa (Nat.shiftLeft i 9)) all

private theorem rowTable_ok : ∀ i : Fin 9, rowTable i = row i := by decide +kernel

def trim (b : Box) (i : Nat) (need : Bool) : Box :=
  {b with dom := Nat.land b.dom (Bool.rec (Nat.xor all (rowTable i)) (rowTable i) need)}

def canTrim (b : Box) (i : Nat) (need : Bool) : Bool :=
  Nat.blt i 9 && Bool.rec (Nat.ble 6 (tally i b.rev))
    (Nat.ble (Nat.add (tally i b.rev) b.ws.length) 6) need

theorem trim_fit {b : Box} {l : List Nat} {i : Nat} {need : Bool}
    (h : b.Fits l) (e : b.canTrim i need = true) : (b.trim i need).Fits l := by
  simp only [canTrim,Bool.and_eq_true,Nat.blt_eq,Bool.rec_eq] at e
  have hc := h.valid.rows i e.1
  rw [List.countP_append,List.countP_reverse] at hc
  refine ⟨h.valid,h.weights,?_,h.ties,h.uniq⟩
  intro m hm
  have hl := h.valid.bound m (List.mem_append_right _ hm)
  change (b.dom &&& Bool.rec (inv (rowTable i)) (rowTable i) need).testBit m = true
  rw [Bool.rec_eq,rowTable_ok ⟨i,e.1⟩]
  rw [Nat.testBit_and,h.allowed m hm,Bool.true_and]
  cases need with
  | false =>
    have eh : 6 ≤ tally i b.rev := (Nat.ble_eq.mp (by simpa only [Bool.false_eq_true, ite_false] using e.2))
    rw [tally_eq] at eh
    rw [ite_eq_right (by decide : ¬ false = true),inv_test hl,row_test hl e.1,Bool.not_eq_true']
    by_contra hn
    have hx : 0 < l.countP (fun n => n.testBit i) :=
      List.countP_pos_iff.mpr ⟨m,hm,by cases t : m.testBit i <;> simp_all⟩
    omega
  | true =>
    simp only [ite_true,tally_eq,Nat.ble_eq,←h.weights,List.length_map] at e
    simp only [ite_true,row_test hl e.1]
    change i < 9 ∧ (b.rev.countP (fun n => n.testBit i)) + l.length ≤ 6 at e
    have he : l.countP (fun n => n.testBit i) = l.length := by
      have hle := List.countP_le_length (l := l) (p := fun n => n.testBit i)
      omega
    exact List.countP_eq_length.mp he m hm
end Link9.Box

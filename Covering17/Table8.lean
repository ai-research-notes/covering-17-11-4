module

public import Covering17.Score8

@[expose] public section

namespace Link8
open Lane
def mass (ws : Weights) := (ws.map Prod.snd).sum
def scores (ws : Weights) := (ws.map (fun w => w.1.vec * w.2)).sum
def sizes := ∑ i, var8 i

def initial : Nat :=
  let yes := ones 16 &&& sizes &&& (sizes >>> 1) &&& (sizes >>> 3)
  yes ^^^ (yes &&& (sizes >>> 2))

def geMask (ws : Weights) (t : Nat) :=
  (scores ws + ones 16 * (32768-t)) >>> 15

private theorem sumLanes {α : Type} (s : Finset α) (f : α → ℕ) (B : ℕ)
    (hf : ∀ x j, lane (f x) j ≤ B) (hs : s.card*B < 65536) (j : ℕ) :
    lane (∑ x ∈ s, f x) j = (∑ x ∈ s, lane (f x) j) ∧
      lane (∑ x ∈ s, f x) j ≤ s.card*B := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [lane]
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.succ_mul] at hs ⊢
    have hc (k : ℕ) := ih (by omega) k
    have safe (k : ℕ) : lane (f x) k + lane (∑ z ∈ s, f z) k < 65536 := by
      have := (hc k).2
      have := hf x k
      omega
    rw [Finset.sum_insert hx, Finset.sum_insert hx, lane_add safe]
    constructor
    · rw [(hc j).1]
    · have := (hc j).2
      have := hf x j
      omega

private theorem scoreLane (ws : List (Atom × ℕ)) (hm : mass ws ≤ 32767) :
    (∀ j, lane (scores ws) j ≤ mass ws) ∧
    (∀ j b r, Enc j b r → lane (scores ws) j = val b r ws) := by
  induction ws with
  | nil => simp [mass,scores,lane,val]
  | cons w ws ih =>
    change w.2 + mass ws ≤ 32767 at hm
    obtain ⟨hbound,he⟩ := ih (by omega)
    have hw (j : ℕ) := lane_mul (vec_small w.1) (show w.2 < 65536 by omega) j
    have hb (j : ℕ) : lane (w.1.vec * w.2) j ≤ w.2 := by
      rw [hw]
      simpa using Nat.mul_le_mul_right w.2 (vec_small w.1 j)
    have safe (j : ℕ) : lane (w.1.vec * w.2) j + lane (scores ws) j < 65536 := by
      have := hbound j
      have := hb j
      omega
    constructor
    · intro j
      change lane (w.1.vec*w.2 + scores ws) j ≤ w.2 + mass ws
      rw [lane_add safe]
      exact Nat.add_le_add (hb j) (hbound j)
    · intro j b r e
      change lane (w.1.vec*w.2 + scores ws) j = _
      rw [lane_add safe,hw,vec_enc e,he j b r e]
      cases z : w.1.hit b r <;> simp [z,val]

theorem init_keeps (k : Fin 3) : Keeps k initial := by
  rintro j ⟨hj,b,e,_,r,er⟩
  have hs : lane sizes j = 11 := by
    rw [sizes,(sumLanes Finset.univ var8 1 (fun _ _ => colUnit _ _ _) (by simp) j).1]
    have en : Enc j b r := ⟨hj,er⟩
    simp only [var_enc en]
    have h : (∑ i : Col, (decide (r ∉ b i)).toNat) +
        (Finset.univ.filter fun i => r ∈ b i).card = 16 := by
      have ef : (Finset.univ.filter fun i => r ∈ b i).card =
          ∑ i, (if r ∈ b i then 1 else 0 : Nat) := by simp
      rw [ef, ←Finset.sum_add_distrib]
      have u (i : Col) : (decide (r ∉ b i)).toNat + (if r ∈ b i then 1 else 0) = 1 := by
        by_cases z : r ∈ b i <;> simp [z]
      simp only [u]
      simp
    rw [e.rows] at h
    omega
  have hb (i : Nat) (hi : i < 16) : sizes.testBit (i+16*j) = (11 : Nat).testBit i := by
    have h := lane_bit sizes j i
    rw [hs] at h
    simpa [hi, Nat.add_comm i (16*j)] using h.symm
  have ho := lane_bit (ones 16) j 0
  rw [lane_ones,ite_eq_left (show j < 2^16 from hj)] at ho
  have hu : (ones 16).testBit (16*j) = true := by simpa using ho.symm
  have h0 : sizes.testBit (16*j) = true := by
    simpa using (hb 0 (by decide)).trans (by decide : (11:Nat).testBit 0 = true)
  simp only [initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,hu,h0,
    hb 1 (by decide),hb 2 (by decide),hb 3 (by decide)]
  rfl

theorem geMask_spec {b : B} {j : Nat} {r : Fin 6} (e : Enc j b r)
    {ws : Weights} (hm : mass ws ≤ 32767) (t : Nat) (ht : t ≤ 32768) :
    (geMask ws t).testBit (16*j) = true ↔ t ≤ val b r ws := by
  obtain ⟨bound,exactScore⟩ := scoreLane ws hm
  have one (i : Nat) : lane (ones 16) i ≤ 1 := by rw [lane_ones]; split <;> decide
  have scale (i : Nat) := lane_mul one (show 32768-t < 65536 by omega) i
  have safe (i : Nat) : lane (scores ws) i + lane (ones 16 * (32768-t)) i < 65536 := by
    rw [scale]
    have hsc := Nat.mul_le_mul_right (32768-t) (one i)
    have := bound i
    omega
  let z := scores ws + ones 16 * (32768-t)
  have hb : lane z j = val b r ws + (32768-t) := by
    unfold z; rw [lane_add safe, scale, lane_ones,ite_eq_left (show j < 2^16 from e.1), one_mul,exactScore j b r e]
  have bit : (geMask ws t).testBit (16*j) = (lane z j).testBit 15 := by
    rw [geMask,Nat.testBit_shiftRight,lane_bit,Nat.add_comm 15]
    rfl
  rw [bit]
  by_cases h : t ≤ val b r ws
  · exact iff_of_true (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (show 2^15 ≤ lane z j by omega) (show lane z j < 2^(15+1) by unfold lane;omega)) h
  · rw [Nat.testBit_lt_two_pow (show lane z j < 2^15 by omega)]
    simp [h]
end Link8

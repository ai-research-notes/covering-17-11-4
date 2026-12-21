module

public import Covering17.Data9

@[expose] public section

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
namespace Link9
namespace Bit
def all : Nat := 2^512-1
def inv (a : Nat) := all ^^^ a
theorem all_true {n : Nat} (h : n < 512) : all.testBit n = true := by
  simp [all, Nat.testBit_two_pow_sub_one, h]
theorem inv_test {n : Nat} (h : n < 512) (a : Nat) :
    (inv a).testBit n = !a.testBit n := by
  rw [inv,Nat.testBit_xor,all_true h];cases a.testBit n <;> rfl

def tab (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (tab f n) ||| (if f n then 2^n else 0)
theorem tab_test (f : Nat → Bool) (m n : Nat) :
    (tab f n).testBit m = (decide (m < n) && f m) := by
  induction n with
  | zero => simp [tab]
  | succ n ih =>
    rw [tab,Nat.testBit_or,ih]
    by_cases h : n = m
    · subst m;cases hf : f n <;> simp [hf,Nat.testBit_two_pow]
    · have h' : (m < n+1) = (m < n) := propext (by omega)
      cases hf : f n <;> simp [hf,Nat.testBit_two_pow,h,h']

def row (i : Nat) : Nat :=
  if i == 0 then 8938538619961731399716016665470564084986243880394928918482374295814509353382364651201249532111268951793354572124324033902502588541297713297622432670722730 else
  if i == 1 then 10726246343954077679659219998564676901983492656473914702178849154977411224058837581441499438533522742152025486549188840683003106249557255957146919204867276 else
  if i == 2 then 12619113345828326681952023527723149296451167831145782002563351947032248498892750095813528751215909108414147631234339812568238948528890889361349316711608560 else
  if i == 3 then 13355637471071225126423931515722554897411352724014212858744092333045803858750303603351283347590378511628981150567083381395178964979993470452478654262869760 else
  if i == 4 then 13407603346151304507647333602124270744930157291580986197148043437687863763597662002711256755796972443613438635551055889478487182262900810351549134401372160 else
  if i == 5 then 13407807926820848549984871490950625460264621687587329935306297008442977448960781863686381587396241115434734742314166555940848600484775015044616064818216960 else
  if i == 6 then 13407807929942597098847186273910239236969444018900783322580063136098668673514857287274768220802268387129003177701362428774192761570871467260109520434626560 else
  if i == 7 then 13407807929942597099574024998205846127439963814395998898511282403621620416268583029620646167694378705270794824322841769944638336182637648515027502377205760 else
  if i == 8 then 13407807929942597099574024998205846127479365820592393377723561443721764030073431184712636981971479856705023170278632780869088242247907112362425735876444160 else
  0
theorem row_0 : row 0 = tab (fun n => n.testBit 0) 512 := by decide +kernel
theorem row_1 : row 1 = tab (fun n => n.testBit 1) 512 := by decide +kernel
theorem row_2 : row 2 = tab (fun n => n.testBit 2) 512 := by decide +kernel
theorem row_3 : row 3 = tab (fun n => n.testBit 3) 512 := by decide +kernel
theorem row_4 : row 4 = tab (fun n => n.testBit 4) 512 := by decide +kernel
theorem row_5 : row 5 = tab (fun n => n.testBit 5) 512 := by decide +kernel
theorem row_6 : row 6 = tab (fun n => n.testBit 6) 512 := by decide +kernel
theorem row_7 : row 7 = tab (fun n => n.testBit 7) 512 := by decide +kernel
theorem row_8 : row 8 = tab (fun n => n.testBit 8) 512 := by decide +kernel
theorem row_test {m i : Nat} (h : m < 512) (hi : i < 9) :
    (row i).testBit m = m.testBit i := by
  have H : row i = tab (fun n => n.testBit i) 512 := by
    have c : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact row_0
    exact row_1
    exact row_2
    exact row_3
    exact row_4
    exact row_5
    exact row_6
    exact row_7
    exact row_8
  rw [H,tab_test];simp [h]

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | i+1, x => pc i x + if x.testBit i then 1 else 0

def ge : Nat → Nat → Nat → Nat
  | _, _, 0 => all
  | 0, _, _+1 => 0
  | i+1, s, t+1 =>
    if s.testBit i then ge i s (t+1) ||| (row i &&& ge i s t) else ge i s (t+1)
theorem ge_test {m : Nat} (hm : m < 512) (s t i : Nat) (hi : i ≤ 9) :
    (ge i s t).testBit m = true ↔ t ≤ pc i (m &&& s) := by
  induction i generalizing t with
  | zero => cases t <;> simp [ge,pc,all_true hm]
  | succ i ih =>
    cases t with
    | zero => simp [ge,all_true hm]
    | succ t =>
      have h := ih (t+1) (by omega)
      have g := ih t (by omega)
      rw [ge,pc,Nat.testBit_and]
      cases es : s.testBit i <;> cases em : m.testBit i <;>
        simp [es,em,Nat.testBit_or,Nat.testBit_and,row_test hm (show i < 9 by omega),h,g] <;> omega

def eqWt (w : Nat) : Nat := ge 9 511 w &&& inv (ge 9 511 (w+1))
def safe : Nat → Nat → Nat
  | 0,_ => 0
  | i+1,v => if v.testBit i then safe i v else safe i v ||| inv (row i)
def aligned : Nat → Nat → Nat
  | 0,_ => all
  | i+1,sy => if sy.testBit i then
      aligned i sy &&& (inv (row i) ||| row (i+1)) else aligned i sy
end Bit
end Link9

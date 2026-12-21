module

public import Covering17.Link
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Link9

def decode (m : Nat) : Finset Row := Finset.univ.filter fun i => m.testBit i.val
def encode (s : Finset Row) : Nat := ∑ i ∈ s, 2^i.val
def wt (m : Nat) : Nat := (decode m).card
def relabel (p : Equiv.Perm Row) (m : Nat) : Nat :=
  encode ((decode m).map p.toEmbedding)
def readTable (l : List Nat) : Table :=
  fun i => decode (l[i.val]?.getD 0)
def Concl (a : Table) : Prop :=
    ((∃ i, (a i).card ≤ 1) → Single a ∧ Forks a 4) ∧
    ((∃ i, (a i).card ≤ 2) → RepeatFour a ∨ TripleTwo a ∨ (Single a ∧ Forks a 3))
def Best (l : List Nat) : Prop :=
  ∀ (z : List Nat), l.Perm z → z.map wt = l.map wt →
  ∀ p : Equiv.Perm Row, ¬ List.Lex (· < ·) l (z.map (relabel p))
def Aligned (l : List Nat) : Prop :=
  ∀ (xs : List Nat) (m : Nat) (ys : List Nat), l = xs ++ m :: ys →
    ∀ i : Nat, i < 8 →
    (∀ n ∈ xs, n.testBit i = n.testBit (i+1)) →
    m.testBit i = true → m.testBit (i+1) = true
structure Candidate (l : List Nat) : Prop where
  len : l.length = 16
  bound : ∀ n ∈ l, n < 512
  cap : ∀ n ∈ l, wt n ≤ 4
  rows : ∀ i : Nat, i < 9 → l.countP (fun n => n.testBit i) = 6
  total : (l.map wt).sum = 54
  three : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, a ||| b ||| c ≠ 511
  sorted : (l.map wt).Pairwise (· ≥ ·)
  order : l.Pairwise (fun a b => wt a = wt b → a ≥ b)
  aligned : Aligned l
  best : Best l
  small : ∃ m ∈ l, wt m ≤ 2
  distinct : (∀ m ∈ l, 2 ≤ wt m) → (l.filter fun m => wt m == 4).Nodup
  bad : ¬ Concl (readTable l)
end Link9

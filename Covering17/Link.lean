module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Link9
abbrev Col := Fin 16
abbrev Row := Fin 9
abbrev Table := Col → Finset Row
structure Good (a : Table) : Prop where
  cap : ∀ i, (a i).card ≤ 4
  rows : ∀ j, (Finset.univ.filter (fun i => j ∈ a i)).card = 6
  three : ∀ i j k, a i ∪ a j ∪ a k ≠ Finset.univ
def Fork (a : Table) (r : Nat) (i : Col) : Prop :=
  ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r ≤ (a i ∩ a j).card ∧ 3 ≤ (a i ∩ a k).card
def Forks (a : Table) (r : Nat) : Prop :=
  ∃ i j, i ≠ j ∧ Fork a r i ∧ Fork a r j
def Single (a : Table) : Prop :=
  ∀ i j, (a i).card ≤ 2 → (a j).card ≤ 2 → i = j
def TripleTwo (a : Table) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = a j ∧ a i = a k ∧ (a i).card = 2
def RepeatFour (a : Table) : Prop :=
  ∃ i j, i ≠ j ∧ 4 ≤ (a i ∩ a j).card
def LocalLaw : Prop :=
  ∀ a : Table, Good a →
    ((∃ i, (a i).card ≤ 1) → Single a ∧ Forks a 4) ∧
    ((∃ i, (a i).card ≤ 2) → RepeatFour a ∨ TripleTwo a ∨ (Single a ∧ Forks a 3))
end Link9

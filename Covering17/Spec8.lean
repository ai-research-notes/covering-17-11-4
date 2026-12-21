module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace Link8
abbrev Col := Fin 16
abbrev A := Col → Finset (Fin 8)
abbrev B := Col → Finset (Fin 6)
def code (k : Fin 3) (i : Col) : Nat :=
  let l : List Nat := match k.val with
    | 0 => [7,11,13,14,112,176,208,224]
    | 1 => [7,11,28,44,112,176,193,194]
    | _ => [7,25,42,76,112,146,164,193]
  l[i.val / 2]?.getD 0
def model (k : Fin 3) : A := fun i => Finset.univ.filter fun j => (code k i).testBit j.val
structure Good (a : A) : Prop where
  wt : ∀ i, (a i).card = 3
  rows : ∀ r, (Finset.univ.filter fun i => r ∈ a i).card = 6
  three : ∀ i j k, a i ∪ a j ∪ a k ≠ Finset.univ
structure Extension (a : A) (b : B) : Prop where
  cap : ∀ i, (b i).card ≤ 3
  rows : ∀ r, (Finset.univ.filter fun i => r ∈ b i).card = 5
  four : ∀ i j k l, a i ∪ a j ∪ a k ∪ a l = Finset.univ →
      b i ∪ b j ∪ b k ∪ b l ≠ Finset.univ
  special : ∀ i j, i ≠ j → (b i).card = 3 →
      (b i ∪ b j).card = 3 + (a i ∩ a j).card
def Classification : Prop :=
  ∀ a, Good a → ∃ (k : Fin 3) (p : Equiv.Perm Col) (q : Equiv.Perm (Fin 8)),
    ∀ i, (a (p i)).map q.toEmbedding = model k i
def Exclude (k : Fin 3) : Prop := ∀ b, Extension (model k) b → False
end Link8

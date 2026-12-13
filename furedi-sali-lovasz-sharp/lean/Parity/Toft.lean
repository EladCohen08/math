import Parity.Basic
/-! # Toft's extremal problem for edge-critical hypergraphs -/
namespace Toft
open Finset
abbrev Graph (V : Type) := Finset (Finset V)
variable {V : Type}
def Split (f : V → Bool) (e : Finset V) : Prop := ∃ x ∈ e, ∃ y ∈ e, f x ≠ f y
def Proper (E : Graph V) (f : V → Bool) : Prop := ∀ e ∈ E, Split f e
def Uniform (r : ℕ) (E : Graph V) : Prop := ∀ e ∈ E, e.card = r
def Critical [DecidableEq V] (r : ℕ) (E : Graph V) : Prop :=
  Uniform r E ∧ (∀ x : V, ∃ e ∈ E, x ∈ e) ∧ (¬ ∃ f, Proper E f) ∧
    ∀ e ∈ E, ∃ f, Proper (E.erase e) f

def ORGadget (r : ℕ) : Prop :=
  ∀ (V J : Type) [Fintype V] [Fintype J] (a : V) (S : J → Finset V) (len : ℕ),
    (∀ j, (S j).card ≤ len) →
    ∃ (W : Type) (_ : Fintype W) (E : Graph (V ⊕ W)),
      Fintype.card W ≤ 32*r*Fintype.card J*(len+1) ∧ Uniform r E ∧
      ∀ f : V → Bool, (∃ g : W → Bool, Proper E (Sum.elim f g)) ↔
        ∀ j, ∃ i ∈ S j, f i ≠ f a

def Many (d b : ℕ) : Prop :=
  ∃ c : ℕ, ∀ u : ℕ, 1 ≤ u →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Graph V),
      Critical (d+1) E ∧ b * u^d ≤ Fintype.card V ∧
      Fintype.card V ≤ b * u^d + c*u ∧ b.choose d * (u^d)^d ≤ E.card
end Toft

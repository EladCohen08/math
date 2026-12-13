import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

def avg {Ω : Type} [Fintype Ω] (P : Law Ω) (f : Ω → ℝ) : ℝ := ∑ i, P.w i * f i

def flag (p : Prop) : ℝ := if p then 1 else 0
@[simp] lemma yes {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
@[simp] lemma no {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]

variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Family (V : Type) := Finset (Finset V)
abbrev Weight (V : Type) := Finset V → ℝ

def deg (w : Weight V) (x : V) : ℝ := ∑ A : Finset V, w A * flag (x ∈ A)
def pair (w : Weight V) (x y : V) : ℝ := ∑ A : Finset V, w A * flag (x ∈ A ∧ y ∈ A)
def rest (T : Finset V) (J : Family V) := T \ J.biUnion id

structure Frame (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (δ : ℝ) where
  w : Weight V
  pos : ∀ A, 0 ≤ w A
  rank : ∀ A, 0 < w A → A.card = r
  reg : ∀ x, deg w x = 1
  low : ∀ x y, x ≠ y → pair w x y ≤ δ

end
end Sharp

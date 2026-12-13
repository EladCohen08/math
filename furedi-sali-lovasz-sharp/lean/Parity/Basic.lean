import Mathlib

/-! # Exact rejection by bounded-width clauses of parities
An equation L x = w is the simultaneous failure of the k affine literals
(L x) i - w i. Repeated or zero rows are allowed. A row may depend on
all input coordinates. No other variables are available.
-/
namespace Parity
abbrev F := ZMod 2
abbrev V (ι : Type) := ι → F
structure Flat (ι : Type) (k : ℕ) where
  L : V ι →ₗ[F] V (Fin k)
  w : V (Fin k)
variable {ι : Type} {k s : ℕ}
def Flat.hit (P : Flat ι k) (x : V ι) : Prop := P.L x = P.w
/-- B is the rejected set. -/
def Cover (k s : ℕ) (B : Set (V ι)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (P : J → Flat ι k),
    Fintype.card J ≤ s ∧ ∀ x, x ∈ B ↔ ∃ j, (P j).hit x

def ParityClosed (k : ℕ) (A : Set (V ι)) : Prop :=
  ∀ x, (∀ P : Flat ι k, P.hit x → ∃ y ∈ A, P.hit y) → x ∈ A

def CoordClosed (k : ℕ) (A : Set (V ι)) : Prop :=
  ∀ x, (∀ S : Finset ι, S.card ≤ k → ∃ y ∈ A, ∀ i ∈ S, x i = y i) → x ∈ A

noncomputable def cost (k : ℕ) (A : Set (V ι)) : ℕ := sInf {s | Cover k s Aᶜ}
noncomputable def worst (n k : ℕ) : ℕ :=
  sSup {s | ∃ A : Set (V (Fin n)), ParityClosed k A ∧ cost k A = s}
noncomputable def ordinary (n k : ℕ) : ℕ :=
  sSup {s | ∃ A : Set (V (Fin n)), CoordClosed k A ∧ cost k A = s}
end Parity

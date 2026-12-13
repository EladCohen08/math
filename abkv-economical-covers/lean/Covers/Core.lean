import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Regular linear hypergraphs and the partial covering input -/
namespace Cover
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

def inc (H : E → Finset V) (x : V) := univ.filter fun e => x ∈ H e

structure Linear (H : E → Finset V) (D k : ℕ) : Prop where
  size : ∀ e, (H e).card = k
  deg : ∀ x, (inc H x).card = D
  unique : ∀ {x y : V}, x ≠ y → ∀ {e f}, x ∈ H e → y ∈ H e → x ∈ H f → y ∈ H f → e = f

def Covers (H : E → Finset V) (J : Finset E) := ∀ x, ∃ e ∈ J, x ∈ H e

def deg (W : E → Finset (Finset V)) (x : V) :=
  ∑ e, ((W e).filter fun u => x ∈ u).card

def pair (W : E → Finset (Finset V)) (x y : V) :=
  ∑ e, ((W e).filter fun u => x ∈ u ∧ y ∈ u).card

/-- The low-rank partial-cover statement used in the reduction.
Index a family of r-edges in batches e. Full-degree vertices must be
covered. Sharp.low_rank supplies this bound by completion, weighted
covering and projection in Main.lean. -/
def PartialCover (V E : Type) [DecidableEq V] [Fintype E] (r d : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset V) (W : E → Finset (Finset V)),
  (∀ e, ∀ u ∈ W e, u ⊆ T ∧ u.card = r) →
  (∀ x ∈ T, deg W x ≤ d) →
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → pair W x y ≤ r) →
  (∀ e f, ∀ u ∈ W e, u ∈ W f → e = f) →
  ∃ J : Finset (E × Finset V), (∀ p ∈ J, p.2 ∈ W p.1) ∧
    (J.card : ℝ) ≤ C*T.card/r ∧
    ∀ x ∈ T, deg W x = d → ∃ p ∈ J, x ∈ p.2

variable {H : E → Finset V} {D k : ℕ}

omit [DecidableEq E] in
theorem Linear.count [Fintype V] (h : Linear H D k) :
    Fintype.card V * D = Fintype.card E * k := by
  have a : ∑ x, (inc H x).card = ∑ e, (H e).card := by
    simp only [inc, card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [← card_filter]
    simp
  simpa [h.deg, h.size] using a

omit [DecidableEq E] in
theorem Linear.exists_edge (h : Linear H D k) (hd : 0 < D) (x : V) :
    ∃ e, x ∈ H e := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inc H x).card by rwa [h.deg])
  exact ⟨e,(mem_filter.mp he).2⟩

theorem Linear.outside (h : Linear H D k) (e : E) (v : V) (hv : v ∈ H e)
    (w : V) (hw : w ∈ H e) (ne : v ≠ w) :
    Disjoint ((inc H v).erase e) ((inc H w).erase e) := by
  apply disjoint_left.mpr
  intro f hf hg
  exact (mem_erase.mp hf).1 (h.unique ne (mem_filter.mp (mem_erase.mp hf).2).2
    (mem_filter.mp (mem_erase.mp hg).2).2 hv hw)
end Cover

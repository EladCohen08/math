import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Retention on a finite product

Give the edges independent Boolean labels. A vertex survives if all its
incident edges have label true. We evaluate the generating function of the
number of survivors on a set of vertices with disjoint incident edge sets.
-/

namespace Cover

open Finset

variable {E V : Type} [Fintype E] [DecidableEq E]

noncomputable def weight (t : ℝ) (b : E → Bool) : ℝ :=
  ∏ e, if b e then t else 1-t

def residual (A : V → Finset E) (b : E → Bool) (s : Finset V) : Finset V :=
  s.filter fun v => ∀ e ∈ A v, b e = true

omit [DecidableEq E] in
theorem weight_nonneg {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (b : E → Bool) :
    0 ≤ weight t b := by
  apply prod_nonneg
  intro e _
  split
  · exact ht
  · exact sub_nonneg.mpr hu

/-- Probability that every edge in a prescribed set has label true. -/
theorem kept (t : ℝ) (u : Finset E) :
    (∑ b : E → Bool, weight t b *
      (if ∀ e ∈ u, b e = true then (1 : ℝ) else 0)) = t^u.card := by
  let f (e : E) (z : Bool) :=
    (if z then t else 1-t) * (if e ∈ u → z = true then (1 : ℝ) else 0)
  have one (e : E) : (∑ z : Bool, f e z) = if e ∈ u then t else 1 := by
    by_cases h : e ∈ u <;> simp [f, h]
  calc
    _ = ∑ b : E → Bool, ∏ e, f e (b e) := by
      apply sum_congr rfl
      intro b _
      simp only [f, weight, prod_mul_distrib, Fintype.prod_boole]
    _ = ∏ e, ∑ z : Bool, f e z := (Fintype.prod_sum f).symm
    _ = t^u.card := by
      simp_rw [one]
      rw [Fintype.prod_ite_mem u (fun _ => t), prod_const]

theorem weight_total (E : Type) [Fintype E] [DecidableEq E] (t : ℝ) :
    (∑ b : E → Bool, weight t b) = 1 := by
  simpa using kept t (∅ : Finset E)

private lemma expand (s : Finset V) (A : V → Finset E) (b : E → Bool) :
    (1/2 : ℝ)^(residual A b s).card =
      ∑ u ∈ s.powerset, (-1/2 : ℝ)^u.card *
        (if ∀ e ∈ u.biUnion A, b e = true then (1 : ℝ) else 0) := by
  let f (v : V) := (-1/2 : ℝ) * (if ∀ e ∈ A v, b e = true then (1 : ℝ) else 0)
  calc
    _ = ∏ v ∈ s, (1 + f v) := by
      rw [← prod_const, residual, prod_filter]
      apply prod_congr rfl
      intro v _
      unfold f
      split <;> ring
    _ = ∑ u ∈ s.powerset, ∏ v ∈ u, f v := prod_one_add s
    _ = _ := by
      apply sum_congr rfl
      intro u _
      have eq : (∀ v ∈ u, ∀ e ∈ A v, b e = true) ↔
          (∀ e ∈ u.biUnion A, b e = true) := by
        constructor
        · intro h e he
          obtain ⟨v, hv, hve⟩ := mem_biUnion.mp he
          exact h v hv e hve
        · intro h v hv e he
          exact h e (mem_biUnion.mpr ⟨v, hv, he⟩)
      simp only [f, prod_mul_distrib, prod_const, prod_boole, eq]

/-- Evaluate the generating function at one half. Every surviving vertex
requires d edges to have label true, and distinct vertices in s have
disjoint requirements. -/
theorem thin (t : ℝ) (s : Finset V) (A : V → Finset E) {d : ℕ}
    (sizes : ∀ v ∈ s, (A v).card = d)
    (apart : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (A v) (A w)) :
    (∑ b : E → Bool, weight t b * (1/2 : ℝ)^(residual A b s).card) =
      (1-t^d/2)^s.card := by
  simp_rw [expand, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ u ∈ s.powerset, ∏ _v ∈ u, ((-1/2 : ℝ) * t^d) := by
      apply sum_congr rfl
      intro u hu
      have sub := mem_powerset.mp hu
      have disj : (u : Set V).PairwiseDisjoint A :=
        fun v hv w hw hne => apart v (sub hv) w (sub hw) hne
      have count : (u.biUnion A).card = d*u.card := by
        rw [card_biUnion disj]
        calc
          _ = ∑ _v ∈ u, d := sum_congr rfl fun v hv => sizes v (sub hv)
          _ = _ := by simp [Nat.mul_comm]
      simp_rw [mul_left_comm (weight t _) ((-1/2 : ℝ)^u.card)]
      rw [← mul_sum, kept, count, pow_mul, prod_const, mul_pow]
    _ = _ := by
      rw [← prod_one_add (f := fun _ => (-1/2 : ℝ) * t^d), prod_const]
      congr 1
      ring

end Cover

#print axioms Cover.weight_nonneg
#print axioms Cover.weight_total
#print axioms Cover.kept
#print axioms Cover.thin

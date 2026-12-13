import Covers.Base

/-!
# The stage schedule

At stage i restrict to rank min(k, ⌊k/(i+1)⌋+1). The reciprocal rank is
at most (i+1)/k. A telescoping estimate pays for all stages and the final
remaining points together.
-/

namespace Sharp
open Finset Real
noncomputable section

private def tail (i : ℕ) : ℝ := (2 * (i : ℝ) + 8) * exp (-(i : ℝ))

private lemma tail_step (i : ℕ) :
    ((i : ℝ) + 3) * exp (-(i : ℝ)) ≤ tail i - tail (i + 1) := by
  have half : exp (-1) ≤ (2 : ℝ)⁻¹ := by
    rw [exp_neg, inv_le_inv₀ (exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
    linarith [add_one_le_exp 1]
  have h : tail (i + 1) ≤ ((i : ℝ) + 5) * exp (-(i : ℝ)) := by
    rw [tail, Nat.cast_add, Nat.cast_one, neg_add, exp_add]
    calc
      _ ≤ (2 * ((i : ℝ) + 1) + 8) * (exp (-(i : ℝ)) * (2 : ℝ)⁻¹) := by gcongr
      _ = _ := by ring
  unfold tail at *
  linarith

/-- Choose positive integer ranks satisfying the survival constraint and
a joint bound for the total cost including the final cleanup. -/
theorem stages {k : ℕ} (hk : 1 ≤ k) :
    ∃ r : ℕ → ℕ, (∀ i < k, 1 ≤ r i ∧ r i ≤ k ∧ i * (r i - 1) ≤ k) ∧
      (∑ i ∈ range k, exp (-(i : ℝ)) * (1 / (r i : ℝ) + 2 / (k : ℝ))) +
        exp (-(k : ℝ)) ≤ 10 / (k : ℝ) := by
  let r (i : ℕ) := min k (k / (i + 1) + 1)
  have hr (i : ℕ) : 1 ≤ r i := le_min hk (Nat.succ_pos _)
  have hbound (i : ℕ) : k ≤ (i + 1) * r i := by
    by_cases h : k ≤ k / (i + 1) + 1
    · rw [show r i = k from min_eq_left h]
      exact Nat.le_mul_of_pos_left k (Nat.succ_pos i)
    · rw [show r i = k / (i + 1) + 1 from min_eq_right (le_of_not_ge h)]
      exact (Nat.lt_mul_div_succ k (Nat.succ_pos i)).le
  refine ⟨r, ?_, ?_⟩
  · intro i _
    refine ⟨hr i, min_le_left _ _, ?_⟩
    have h : r i - 1 ≤ k / (i + 1) := by
      simpa using Nat.sub_le_sub_right (show r i ≤ k / (i + 1) + 1 from min_le_right _ _) 1
    exact (Nat.mul_le_mul (Nat.le_succ i) h).trans (Nat.mul_div_le _ _)
  have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hi (i : ℕ) : 1 / (r i : ℝ) ≤ ((i : ℝ) + 1) / (k : ℝ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hr i)) hkp, one_mul]
    exact_mod_cast hbound i
  have final : exp (-(k : ℝ)) * (k : ℝ) ≤ tail k := by
    rw [mul_comm, tail]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  rw [le_div_iff₀ hkp, add_mul, sum_mul]
  calc
    _ ≤ (∑ i ∈ range k, (tail i - tail (i + 1))) + tail k := by
      refine add_le_add (sum_le_sum ?_) final
      intro i _
      refine le_trans ?_ (tail_step i)
      calc
        _ ≤ exp (-(i : ℝ)) * (((i : ℝ) + 1) / k + 2 / k) * k := by
          gcongr _ * (?_ + _) * _
          exact hi i
        _ = _ := by field_simp; ring
    _ ≤ 10 := by rw [sum_range_sub', sub_add_cancel]; norm_num [tail]

end
end Sharp

#print axioms Sharp.stages

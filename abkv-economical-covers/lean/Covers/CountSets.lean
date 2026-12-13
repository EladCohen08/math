import Covers.Base

/-!
# Counting small subsets by a weighted sum

Every subset of size at most a N / (4D) has weight at least
exp (−a N log D / (4D)) when a set J is given weight D^(−|J|).
The sum of these weights over all subsets factors into N identical terms.
-/

namespace Sharp
open Finset Real
noncomputable section

theorem count_sets {X : Type} [Fintype X] [DecidableEq X] {a D : ℕ} (hd : 2 ≤ D) :
    let N : ℝ := Fintype.card X
    (((univ : Finset (Finset X)).filter
      (fun J => 4 * D * J.card ≤ a * Fintype.card X)).card : ℝ) ≤
      exp ((1 + (a : ℝ) * log D / 4) * N / D) := by
  intro N
  let S := (univ : Finset (Finset X)).filter (fun J => 4 * D * J.card ≤ a * Fintype.card X)
  let L := (a : ℝ) * N / (4 * D) * log D
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have hd0 : (0 : ℝ) < D := lt_of_lt_of_le zero_lt_one hd1
  have lower (J : Finset X) (hJ : J ∈ S) :
      exp (-L) ≤ ((D : ℝ)⁻¹) ^ J.card := by
    have hcard : (J.card : ℝ) ≤ a * N / (4 * D) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      unfold N
      exact_mod_cast (mem_filter.mp hJ).2
    calc
      _ ≤ exp (-((J.card : ℝ) * log D)) :=
        exp_monotone (neg_le_neg (mul_le_mul_of_nonneg_right hcard (log_nonneg hd1)))
      _ = _ := by rw [exp_neg, exp_nat_mul, exp_log hd0, inv_pow]
  have total : (∑ J : Finset X, ((D : ℝ)⁻¹) ^ J.card) ≤ exp (N / D) := by
    calc
      _ = (1 + (D : ℝ)⁻¹) ^ Fintype.card X := by
        simpa only [prod_const, card_univ, powerset_univ] using
          (prod_one_add (univ : Finset X) (f := fun _ => (D : ℝ)⁻¹)).symm
      _ ≤ exp ((D : ℝ)⁻¹) ^ Fintype.card X := by
        apply pow_le_pow_left₀ (by positivity)
        rw [add_comm]
        exact add_one_le_exp _
      _ = _ := by rw [← exp_nat_mul, div_eq_mul_inv]
  rw [show (1 + (a : ℝ) * log D / 4) * N / D = N / D - -L by unfold L; ring, exp_sub]
  apply (le_div_iff₀ (exp_pos _)).mpr
  calc
    _ = ∑ _J ∈ S, exp (-L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ J ∈ S, ((D : ℝ)⁻¹) ^ J.card := sum_le_sum lower
    _ ≤ ∑ J : Finset X, ((D : ℝ)⁻¹) ^ J.card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := total

end
end Sharp

#print axioms Sharp.count_sets

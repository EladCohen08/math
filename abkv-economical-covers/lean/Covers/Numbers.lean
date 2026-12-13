import Covers.Base

/-! # Numerical parameters for the covering rounds -/
namespace Sharp
open Finset Real

private lemma exponential_gap {x : ℝ} (hx : 100 ≤ x) :
    exp (-4*x) * exp x ≤ 1 / x^10 := by
  have h : 0 < x := by linarith
  have fifth : x ≤ exp (x/5) := by
    calc
      x ≤ (x/10)^2 := by nlinarith
      _ ≤ exp (x/10)^2 := pow_le_pow_left₀ (by positivity)
        (by linarith [add_one_le_exp (x/10)]) 2
      _ = exp (x/5) := by rw [sq, ← exp_add]; ring_nf
  rw [← exp_add, show -4*x + x = -(3*x) by ring, exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    x^10 ≤ exp (x/5)^10 := pow_le_pow_left₀ h.le fifth 10
    _ ≤ exp (3*x) := by rw [← exp_nat_mul, exp_le_exp]; norm_num; linarith

/-- The choices b = k⁻¹⁰, η = 8k⁻⁷ and a = k⁻² meet all the round estimates. -/
theorem numbers {k : ℕ} (hk : 100 ≤ k) :
    ∃ b η a : ℝ, 0 ≤ b ∧ 0 ≤ η ∧ η ≤ 1 ∧ 0 < a ∧
      ((k : ℝ)+2)*a ≤ 2/k ∧ exp (((k : ℝ)*b)*(2*(k : ℝ))^2) ≤ 1+η ∧
      2*η + 2*(k : ℝ)*b ≤ a^2 ∧ exp (-4*(k : ℝ)) * exp (k : ℝ) ≤ b := by
  let x : ℝ := k
  have hx : 100 ≤ x := by unfold x; exact_mod_cast hk
  have h1 : 1 ≤ x := by linarith
  have h : 0 < x := by linarith
  have h7 : 100 ≤ x^7 := hx.trans (le_self_pow₀ h1 (by decide))
  refine ⟨1/x^10, 8/x^7, 1/x^2, by positivity, by positivity, ?_, by positivity,
    ?_, ?_, ?_, exponential_gap hx⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · change (x+2)*(1/x^2) ≤ 2/x
    field_simp
    linarith
  · change exp (x*(1/x^10)*(2*x)^2) ≤ 1 + 8/x^7
    rw [show x*(1/x^10)*(2*x)^2 = 4/x^7 by field_simp; ring]
    have hu : 4/x^7 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    have he := Real.exp_bound' (by positivity) hu (n := 1) (by decide)
    norm_num at he
    convert he using 1
    ring
  · change 2*(8/x^7) + 2*x*(1/x^10) ≤ (1/x^2)^2
    have h2 : 1 ≤ x^2 := one_le_pow₀ h1
    have h5 : 100*x^2 ≤ x^5 := calc
      _ ≤ x*x^2 := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      _ = x^3 := by ring
      _ ≤ x^5 := pow_le_pow_right₀ h1 (by decide)
    field_simp
    linarith

end Sharp

#print axioms Sharp.numbers

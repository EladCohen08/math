import Parity.Markers
/-! # The sharp leading constant for fixed codimension -/
namespace Parity
open Finset Filter Topology
noncomputable section

theorem choose_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ)^k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0)).symm
  simpa [div_eq_mul_inv] using
    (ProbabilityTheory.tendsto_choose_mul_pow_atTop (p := fun n => (n : ℝ)⁻¹) k h)

theorem layer_sum_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (↑(∑ i ∈ range (k+1), n.choose i) : ℝ) / (n : ℝ)^k)
      atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (ih.mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).add (choose_limit (k+1))
    simp only [mul_zero, zero_add, Function.comp_def] at h
    apply h.congr'
    filter_upwards with n
    simp only [sum_range_succ (n := k+1), Nat.cast_add, pow_succ,
      div_eq_mul_inv, mul_inv]
    ring

lemma marker_estimate {k n b : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hb : 0 < b) (h : b.choose k + b ≤ n) :
    (b.choose k : ℝ) / (b : ℝ)^k * (1 - ((b.choose k + b : ℕ) : ℝ)/(n : ℝ))^k ≤
      (beta n k : ℝ) / (n : ℝ)^k := by
  let m := (n - b.choose k)/b
  have a : b.choose k + b*m ≤ n := by
    have := Nat.mul_div_le (n - b.choose k) b
    unfold m
    omega
  have d : n - (b.choose k + b) ≤ b*m := by
    have := Nat.mod_add_div (n - b.choose k) b
    have := Nat.mod_lt (n - b.choose k) hb
    unfold m
    omega
  have low : (b.choose k : ℝ) * (m : ℝ)^k ≤ beta n k := by
    exact_mod_cast marker_lower hk hn a
  have d' : (↑(n - (b.choose k + b) : ℕ) : ℝ) ≤ (b : ℝ) * m := by exact_mod_cast d
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ = (b.choose k : ℝ) * (↑(n - (b.choose k + b) : ℕ) : ℝ)^k /
        ((b : ℝ)^k * (n : ℝ)^k) := by
          rw [Nat.cast_sub h, show 1 - ((b.choose k + b : ℕ) : ℝ) / n = ((n : ℝ) - ((b.choose k + b : ℕ) : ℝ)) / n by rw [sub_div, div_self npos.ne'], div_pow]
          ring
    _ ≤ (b.choose k : ℝ) * ((b : ℝ) * m)^k / ((b : ℝ)^k * (n : ℝ)^k) := by gcongr
    _ = (b.choose k : ℝ) * (m : ℝ)^k / (n : ℝ)^k := by
      rw [mul_pow]
      field_simp
    _ ≤ _ := by gcongr


theorem beta_scaled {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (beta n k : ℝ) / (n : ℝ)^k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨b,hb,ab⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((choose_limit k).eventually (lt_mem_nhds ha))).exists
    have r : Tendsto (fun n : ℕ => (b.choose k : ℝ) / (b : ℝ)^k *
        (1 - ((b.choose k + b : ℕ) : ℝ) / (n : ℝ))^k) atTop
        (𝓝 ((b.choose k : ℝ) / (b : ℝ)^k)) := by
      have t : Tendsto (fun n : ℕ => ((b.choose k + b : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub t).pow k).const_mul
        ((b.choose k : ℝ) / (b : ℝ)^k)
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (b.choose k + b),
      r.eventually (lt_mem_nhds ab)] with n hn he hx
    exact lt_of_lt_of_le hx (marker_estimate hk hn hb he)
  · intro a ha
    filter_upwards [eventually_ge_atTop k,(layer_sum_limit k).eventually
      (gt_mem_nhds ha)] with n hn he
    apply lt_of_le_of_lt _ he
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((beta_le_vc hn).trans (vc_upper n k))) (by positivity)

theorem beta_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (beta n k : ℝ) / (n.choose k : ℝ)) atTop (𝓝 1) := by
  have hnz : (1 : ℝ) / k.factorial ≠ 0 := by positivity
  have h := (beta_scaled hk).div (choose_limit k) hnz
  rw [div_self hnz] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n : ℝ)^k ≠ 0) _ _

end
end Parity
#print axioms Parity.beta_limit

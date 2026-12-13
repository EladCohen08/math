import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The sampling parameter for the covering bound

Choose t with k t^D = 100 log D. The exponential tail then absorbs the
factor D r 2^r, and the contribution proportional to C is at most 800 C.
-/

namespace Cover
open Real

private theorem miss_bound {D k r : ℕ} {t : ℝ} (hD : 0 < (D : ℝ))
    (hlo : 4 * (r : ℝ) ≤ log D) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (mass : (k : ℝ) * t^D = 100 * log D) :
    (D : ℝ) * ((r : ℝ) * 2^r * (1 - t^(D-1)/2)^k) ≤ 1 := by
  have hpow : t^D ≤ t^(D-1) :=
    pow_le_pow_of_le_one ht.1 ht.2 (Nat.sub_le D 1)
  have hbase : 0 ≤ 1 - t^(D-1)/2 := by
    linarith only [pow_le_one₀ (n := D-1) ht.1 ht.2]
  have tail : (1 - t^(D-1)/2)^k ≤ exp (-50 * log D) := by
    calc
      _ ≤ exp (-(t^(D-1)/2)) ^ k :=
        pow_le_pow_left₀ hbase (one_sub_le_exp_neg _) k
      _ ≤ _ := by
        rw [← exp_nat_mul, exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k), mass]
  have htwo : (2 : ℝ)^r ≤ exp r := by
    have h : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h r
  have hexp : (r : ℝ) ≤ exp r := by linarith [add_one_le_exp r]
  have heD : (D : ℝ) ≤ exp (log D) := (exp_log hD).symm.le
  calc
    _ ≤ exp (log D) * (exp r * exp r * exp (-50 * log D)) := by gcongr
    _ ≤ 1 := by
      rw [← exp_add, ← exp_add, ← exp_add, exp_le_one_iff]
      linarith only [hlo, Nat.cast_nonneg (α := ℝ) r]

/-- A finite bound on the normalized covering cost. -/
theorem rate {D k r : ℕ} {C : ℝ} (hD : 2 ≤ D) (hr : 2 ≤ r)
    (hlo : 4 * (r : ℝ) ≤ log D) (hhi : log D ≤ 8 * (r : ℝ))
    (hk : 100 * log D ≤ (k : ℝ)) (hC : 0 ≤ C) :
    ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧
      (D : ℝ) * (1 - t + (r : ℝ) * 2^r * (1 - t^(D-1)/2)^k +
        C * k * t^D / ((D : ℝ) * r)) ≤ log ((k : ℝ) / log D) + 1 + 800 * C := by
  have hD' : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D from hD)
  have dpos : 0 < (D : ℝ) := by linarith
  have rpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have lpos : 0 < log D := log_pos hD'
  have kpos : 0 < (k : ℝ) := by linarith
  let a := (k : ℝ) / (100 * log D)
  have ha : 1 ≤ a := (one_le_div (by positivity)).mpr hk
  have apos : 0 < a := by linarith
  let t := exp (-(log a / D))
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr
      (div_nonneg (log_nonneg ha) dpos.le))⟩
  have mass : (k : ℝ) * t^D = 100 * log D := by
    unfold t
    rw [← exp_nat_mul, mul_neg, mul_div_cancel₀ _ dpos.ne', exp_neg, exp_log apos]
    unfold a
    rw [inv_div, mul_div_cancel₀ _ kpos.ne']
  refine ⟨t, ht, ?_⟩
  have first : (D : ℝ) * (1 - t) ≤ log ((k : ℝ) / log D) := by
    calc
      _ ≤ (D : ℝ) * (log a / D) := by
        apply mul_le_mul_of_nonneg_left _ dpos.le
        unfold t
        linarith only [one_sub_le_exp_neg (log a / D)]
      _ = log a := mul_div_cancel₀ _ dpos.ne'
      _ ≤ _ := log_le_log apos
        (div_le_div_of_nonneg_left kpos.le lpos (by linarith))
  have last : (D : ℝ) * (C * k * t^D / ((D : ℝ) * r)) ≤ 800 * C := by
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos dpos rpos)]
    calc
      _ = (D : ℝ) * (C * ((k : ℝ) * t^D)) := by ring
      _ ≤ (D : ℝ) * (C * (100 * (8 * (r : ℝ)))) := by rw [mass]; gcongr
      _ = _ := by ring
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add first (miss_bound dpos hlo ht mass)) last

end Cover

#print axioms Cover.rate

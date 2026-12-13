import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A choice of the integer parameter in the lower bound

For L = min(D, log(2 + k/log D)), take the integer part of L/8.
When L ≥ 16, this retains at least L/16 and leaves enough room for
the exponential factor in the counting argument.
-/

namespace Cover
open Real

private theorem exp_gap {a : ℕ} (ha : 1 ≤ (a : ℝ)) :
    4 * (a : ℝ) * 4^a + 2 < exp (8 * a) := by
  have htwo : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hfour : (4 : ℝ) ≤ exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith
  have power : (4 : ℝ)^a ≤ exp (2 * a) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hfour a
  have hbig : 1 ≤ exp (2 * a) := one_le_exp (by positivity)
  calc
    _ ≤ (4 * (a : ℝ) + 2) * exp (2 * a) := by
      linarith only [hbig, mul_le_mul_of_nonneg_left power (show 0 ≤ 4 * (a : ℝ) by positivity)]
    _ < exp (6 * a) * exp (2 * a) := by
      apply mul_lt_mul_of_pos_right _ (exp_pos _)
      linarith only [ha, add_one_le_exp (6 * (a : ℝ))]
    _ = _ := by rw [← exp_add]; ring_nf

/-- A finite parameter choice for the lower covering rate. -/
theorem lower_rate {D k : ℕ} (hD : 2 ≤ D) (hk : 2 ≤ k)
    (hL : 16 ≤ min (D : ℝ) (log (2 + (k : ℝ) / log D))) :
    ∃ a : ℕ, 1 ≤ a ∧ 8 * (a : ℝ) ≤ D ∧
      min (D : ℝ) (log (2 + (k : ℝ) / log D)) ≤ 16 * (a : ℝ) ∧
      (4+(a:ℝ)*log D)*4^a < k := by
  let L := min (D : ℝ) (log (2 + (k : ℝ) / log D))
  let a := ⌊L / 8⌋₊
  change 16 ≤ L at hL
  have hlow : 1 ≤ a := Nat.le_floor (by norm_num; linarith)
  have ha : 1 ≤ (a : ℝ) := by exact_mod_cast hlow
  have ha' : 0 < (a : ℝ) := by linarith
  have hfloor : (a : ℝ) ≤ L / 8 := Nat.floor_le (by linarith)
  have hceil : L / 8 < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have left : L ≤ (D : ℝ) := min_le_left _ _
  have right : L ≤ log (2 + (k : ℝ) / log D) := min_le_right _ _
  refine ⟨a, hlow, by linarith, by linarith, ?_⟩
  have d : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D from hD)
  have dpos : 0 < (D : ℝ) := by linarith
  have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lpos := log_pos d
  have hexp : exp (8 * (a : ℝ)) ≤ 2 + (k : ℝ) / log D := by
    exact (exp_le_exp.mpr (show 8 * (a : ℝ) ≤ log (2 + (k : ℝ) / log D)
      by linarith only [hfloor, right])).trans_eq (exp_log (by positivity))
  have hgap : 4 * (a : ℝ) * 4^a < (k : ℝ) / log D := by
    linarith only [exp_gap ha, hexp]
  have two : 2 ≤ log D := by
    have htwo := one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h16 := log_le_log (show (0:ℝ) < 2 ^ 4 by norm_num)
      (show (2 : ℝ)^4 ≤ D by norm_num; exact_mod_cast (show (16:ℝ) ≤ D from le_trans hL left))
    rw [log_pow] at h16
    norm_num at h16
    linarith
  have hcoef : 4+(a:ℝ)*log D ≤ 4*a*log D := by nlinarith
  calc
    _ ≤ 4*(a:ℝ)*log D*4^a := mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 4*(a:ℝ)*4^a*log D := by ring
    _ < _ := (lt_div_iff₀ lpos).mp hgap

end Cover
#print axioms Cover.lower_rate

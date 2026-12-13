import Covers.Main
import Covers.Lower

/-!
# Two-sided order of the worst normalized covering number
The upper estimate holds for every instance and the lower estimate for
at least one nonempty instance at each pair of parameters.
-/
namespace Sharp
open Real Finset

noncomputable def scale (D k : ℕ) : ℝ := min (D:ℝ) (log (2 + (k:ℝ)/log D))

theorem order_of_covers (D k : ℕ) (hd : 2 ≤ D) (hk : 2 ≤ k) :
    (∀ G : Cover.Instance D k, ∃ J : Finset G.E, Cover.Covers G.H J ∧
      (k:ℝ)*J.card ≤ Fintype.card G.V * ((1 + 2*(exp 8 + 80001)) * scale D k)) ∧
    (∃ G : Cover.Instance D k, ∀ J : Finset G.E, Cover.Covers G.H J →
      scale D k * Fintype.card G.V ≤ 64 * ((k:ℝ)*J.card)) := by
  refine ⟨?_, lower_bound hd hk⟩
  intro G
  obtain ⟨J,cov,h⟩ := economical_cover G.prop hd hk
  refine ⟨J,cov,h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have hd' : 2 ≤ (D:ℝ) := by exact_mod_cast hd
  have ld := log_pos (show 1 < (D:ℝ) by linarith)
  have lb : 1/2 ≤ log (2 + (k:ℝ)/log D) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ)<2)
      (le_add_of_nonneg_right (by positivity)))
    linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  have a : 1/2 ≤ scale D k := le_min (by linarith) lb
  have b : min (D:ℝ) (log (2 + (k:ℝ)/log D) + exp 8 + 80001) ≤
      scale D k + (exp 8 + 80001) := by
    unfold scale
    rw [← min_add_add_right]
    apply min_le_min
    · linarith [exp_pos 8]
    · linarith
  refine b.trans ?_
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ exp 8 + 80001 by positivity)]
end Sharp
#print axioms Sharp.order_of_covers

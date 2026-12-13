import Covers.Economical
import Mathlib.Algebra.Order.Floor.Ring

/-! # Covering all ranks using the low-rank partial-cover bound -/

namespace Cover
open Finset Real

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {H : E → Finset V} {D k : ℕ} {C : ℝ}

/-- The normalized size of a cover is at most D and at most
log(2+k/log D) plus an absolute constant. All ranks are included.
Only rank at most (log D)/4 is used. Main.lean proves the required partial bound. -/
theorem all_ranks (h : Linear H D k) (hd : 2 ≤ D) (hk : 2 ≤ k) (hc : 0 ≤ C)
    (input : ∀ r : ℕ, 2 ≤ r → 4*(r:ℝ) ≤ log D → PartialCover V E r (D*r) C) :
    ∃ J : Finset E, Covers H J ∧ (k:ℝ)*J.card ≤
      (Fintype.card V:ℝ) * min (D:ℝ) (log (2 + (k:ℝ)/log D) + exp 8 + 1 + 800*C) := by
  have dp : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D from hd)
  have dl := log_pos dp
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ll : 0 ≤ log (2 + (k:ℝ)/log D) := log_nonneg (by
    linarith [show 0 < (k:ℝ)/log D by positivity])
  have finish (J : Finset E) (_hj : Covers H J)
      (le : (k:ℝ)*J.card ≤ (Fintype.card V:ℝ) * (log (2 + (k:ℝ)/log D) + exp 8 + 1 + 800*C)) :
      (k:ℝ)*J.card ≤ (Fintype.card V:ℝ) * min (D:ℝ)
        (log (2 + (k:ℝ)/log D) + exp 8 + 1 + 800*C) := by
    have bound : k * J.card ≤ Fintype.card V * D := by
      rw [h.count, Nat.mul_comm k]
      exact Nat.mul_le_mul_right k (card_le_univ _)
    rcases le_total (D:ℝ) (log (2 + (k:ℝ)/log D) + exp 8 + 1 + 800*C) with a | a
    · rw [min_eq_left a]; exact_mod_cast bound
    · rwa [min_eq_right a]
  by_cases small : log D < 8
  · have all : Covers H univ := fun x => by
      obtain ⟨e,he⟩ := h.exists_edge (by omega) x
      exact ⟨e,mem_univ _,he⟩
    refine ⟨univ,all,finish _ all ?_⟩
    have hD : (D:ℝ) < exp 8 := by rw [← exp_log (show 0 < (D:ℝ) by linarith)] ; gcongr
    rw [card_univ, mul_comm, show (Fintype.card E:ℝ)*k = (Fintype.card V:ℝ)*D by
      exact_mod_cast h.count.symm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith
  have large : 8 ≤ log D := le_of_not_gt small
  by_cases tiny : k = 2
  · choose f hf using h.exists_edge (by omega)
    let J := univ.image f
    have all : Covers H J := fun x => ⟨f x,mem_image_of_mem _ (mem_univ _),hf x⟩
    refine ⟨J,all,finish _ all ?_⟩
    have bound : J.card ≤ Fintype.card V := card_image_le.trans_eq card_univ
    calc
      _ ≤ (k:ℝ) * Fintype.card V := by gcongr
      _ ≤ _ := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have ke : (k:ℝ) = 2 := by exact_mod_cast tiny
        linarith [add_one_le_exp 8]
  let R := ⌊log D / 4⌋₊
  have hr : 2 ≤ R := (Nat.le_floor (by norm_num; linarith : ((2:ℕ):ℝ) ≤ log D / 4))
  have lo : 4*(R:ℝ) ≤ log D := by
    linarith [show (R:ℝ) ≤ log D / 4 from Nat.floor_le (by positivity)]
  have hi : log D ≤ 8*(R:ℝ) := by
    linarith [show log D/4 < (R:ℝ)+1 from Nat.lt_floor_add_one _]
  by_cases big : 100 * log D ≤ (k:ℝ)
  · obtain ⟨J,hj,le⟩ := economical h hd hr lo hi big hc (input R hr lo)
    refine ⟨J,hj,finish _ hj (le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))⟩
    have order : log ((k:ℝ)/log D) ≤ log (2 + (k:ℝ)/log D) :=
      log_le_log (by positivity) (by linarith)
    linarith [exp_pos 8]
  let r := min R (k-1)
  have hp : 2 ≤ r := by unfold r; omega
  have low : 4*(r:ℝ) ≤ log D := by
    have : (r:ℝ) ≤ R := by exact_mod_cast (show r ≤ R by unfold r; omega)
    linarith
  have high : (k:ℝ) ≤ 800*r := by
    by_cases eq : r = R
    · rw [eq]; linarith
    exact_mod_cast (show k ≤ 800*r by have x : r = min R (k-1) := rfl; omega)
  obtain ⟨J,le,hj⟩ := trace_cover h hp (input r hp low) univ
  have all : Covers H J := fun x => hj x (mem_univ _) (fun e _ => by
    rw [inter_univ,h.size]; unfold r; omega)
  refine ⟨J,all,finish _ all ?_⟩
  have p : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [card_univ,le_div_iff₀ p] at le
  calc
    _ ≤ 800*r * (J.card:ℝ) := by gcongr
    _ ≤ (Fintype.card V:ℝ)*(800*C) := by nlinarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      linarith [exp_pos 8]

end Cover
#print axioms Cover.all_ranks

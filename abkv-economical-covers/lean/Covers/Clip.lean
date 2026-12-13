import Covers.Base

/-!
# Clip: turning an almost-regular weighting into an exactly regular one

Given a nonnegative weighting `w` supported on `r`-subsets of `T`, we produce `u` with
* every degree on `T` exactly `1`,
* codegrees not larger than those of `w`,
* new support only on singletons,
* total weight at most `|T|/r + (r+2) Σ_{x∈T} |deg w x - 1|`.

Construction: shrink each `w A` by the factor `max 0 (1 - Σ_{y∈A∩T} fr y)` where
`fr y = max (deg w y - 1) 0 / deg w y` is the excess fraction at `y`. This caps every degree
by `1` while losing at most `Σ_y max (deg w y - 1) 0` weight. Then fill each deficit
`1 - deg v y` with weight on the singleton `{y}`.
-/

namespace Sharp
open Finset Real

noncomputable section


namespace Clip

variable {V : Type} [Fintype V] [DecidableEq V]

lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by
  unfold flag; split_ifs <;> norm_num

omit [DecidableEq V] in
lemma deg_nonneg (w : Weight V) (hw : ∀ A, 0 ≤ w A) (x : V) : 0 ≤ deg w x :=
  Finset.sum_nonneg fun A _ => mul_nonneg (hw A) (flag_nonneg _)

/-- For a weighting supported on `r`-subsets of `T`, the degrees over `T` add to `r` times
the total weight. -/
lemma sum_deg (T : Finset V) (z : Weight V) {r : ℕ}
    (supp : ∀ A, z A ≠ 0 → A ⊆ T ∧ A.card = r) :
    ∑ x ∈ T, deg z x = (r : ℝ) * ∑ A, z A := by
  unfold deg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum]
  by_cases h : z A = 0
  · simp [h]
  · obtain ⟨hT, hc⟩ := supp A h
    have h1 : ∑ x ∈ T, flag (x ∈ A) = ∑ x ∈ T, if x ∈ A then (1:ℝ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A <;> simp [hx]
    have h2 : ∑ x ∈ T, flag (x ∈ A) = (r : ℝ) := by
      rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hT, Finset.sum_const, hc]
      simp
    rw [h2, mul_comm]

/-- Excess degree at `x`. -/
def ex (w : Weight V) (x : V) : ℝ := max (deg w x - 1) 0

/-- Excess fraction at `x`. -/
def fr (w : Weight V) (x : V) : ℝ := ex w x / deg w x

/-- Total excess fraction met by `A` inside `T`. -/
def S (T : Finset V) (w : Weight V) (A : Finset V) : ℝ := ∑ y ∈ T, fr w y * flag (y ∈ A)

/-- The clipped weighting. -/
def cut (T : Finset V) (w : Weight V) : Weight V := fun A => w A * max 0 (1 - S T w A)

/-- Singleton patch filling the deficit `1 - deg v y` at each `y ∈ T`. -/
def patch (T : Finset V) (v : Weight V) : Weight V :=
  fun A => ∑ y ∈ T, if A = {y} then 1 - deg v y else 0

section
variable (T : Finset V) (w : Weight V) (hw : ∀ A, 0 ≤ w A)
include hw

omit hw [DecidableEq V] in
lemma ex_nonneg (x : V) : 0 ≤ ex w x := le_max_right _ _

omit [DecidableEq V] in
lemma fr_nonneg (x : V) : 0 ≤ fr w x :=
  div_nonneg (le_max_right _ _) (deg_nonneg w hw x)

omit [DecidableEq V] in
lemma fr_le_one (x : V) : fr w x ≤ 1 := by
  have hd := deg_nonneg w hw x
  exact div_le_one_of_le₀ (max_le (by linarith) hd) hd

omit hw [DecidableEq V] in
lemma fr_mul_deg (x : V) : fr w x * deg w x = ex w x := by
  unfold fr
  by_cases h : deg w x = 0
  · simp [ex, h]
  · exact div_mul_cancel₀ _ h

omit [DecidableEq V] in
lemma S_nonneg (A : Finset V) : 0 ≤ S T w A :=
  Finset.sum_nonneg fun y _ => mul_nonneg (fr_nonneg w hw y) (flag_nonneg _)

omit [DecidableEq V] in
lemma cut_nonneg (A : Finset V) : 0 ≤ cut T w A :=
  mul_nonneg (hw A) (le_max_left _ _)

omit [DecidableEq V] in
lemma cut_le (A : Finset V) : cut T w A ≤ w A :=
  mul_le_of_le_one_right (hw A) (max_le zero_le_one (by linarith [S_nonneg T w hw A]))

omit [DecidableEq V] in
lemma cut_pos (A : Finset V) (h : 0 < cut T w A) : 0 < w A := by
  rcases (hw A).lt_or_eq with h' | h'
  · exact h'
  · simp [cut, ← h'] at h

omit [DecidableEq V] in
lemma deg_cut_le (x : V) (hx : x ∈ T) : deg (cut T w) x ≤ 1 := by
  have key : deg (cut T w) x ≤ (1 - fr w x) * deg w x := by
    unfold deg
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun A _ => ?_
    by_cases hA : x ∈ A
    · simp only [yes hA, mul_one, cut]
      have hS : fr w x ≤ S T w A := by
        have := Finset.single_le_sum (f := fun y => fr w y * flag (y ∈ A))
          (fun y _ => mul_nonneg (fr_nonneg w hw y) (flag_nonneg _)) hx
        simpa [yes hA, S] using this
      have hm : max 0 (1 - S T w A) ≤ 1 - fr w x :=
        max_le (by linarith [fr_le_one w hw x]) (by linarith)
      nlinarith [hw A]
    · simp [no hA]
  have h1 := fr_mul_deg w x
  have h2 : deg w x - 1 ≤ ex w x := le_max_left _ _
  nlinarith

/- The total weight removed by clipping is at most the total excess. -/
omit [DecidableEq V] in
lemma loss_le : ∑ A, w A - ∑ A, cut T w A ≤ ∑ y ∈ T, ex w y := by
  have h1 : ∀ A, w A - cut T w A ≤ w A * S T w A := by
    intro A
    have : 1 - S T w A ≤ max 0 (1 - S T w A) := le_max_right _ _
    unfold cut
    nlinarith [hw A]
  have h2 : ∑ A, w A * S T w A = ∑ y ∈ T, ex w y := by
    unfold S
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← fr_mul_deg w y, deg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    ring
  rw [← Finset.sum_sub_distrib, ← h2]
  exact Finset.sum_le_sum fun A _ => h1 A

end

lemma patch_pair_zero (T : Finset V) (v : Weight V) (A : Finset V) {x y : V} (hxy : x ≠ y) :
    patch T v A * flag (x ∈ A ∧ y ∈ A) = 0 := by
  by_cases h : x ∈ A ∧ y ∈ A
  · rw [yes h, mul_one]
    refine Finset.sum_eq_zero fun z _ => ?_
    refine ite_eq_right_iff.mpr ?_
    rintro rfl
    simp only [Finset.mem_singleton] at h
    exact absurd (h.1.trans h.2.symm) hxy
  · rw [no h, mul_zero]

lemma deg_patch (T : Finset V) (v : Weight V) (x : V) (hx : x ∈ T) :
    deg (patch T v) x = 1 - deg v x := by
  show ∑ A, patch T v A * flag (x ∈ A) = _
  unfold patch
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ y ∈ T, ∑ A : Finset V, (if A = {y} then 1 - deg v y else 0) * flag (x ∈ A)
      = if x = y then 1 - deg v y else 0 := by
    intro y _
    simp_rw [ite_mul, zero_mul]
    by_cases h : x = y
    · simp [h, Finset.sum_ite_eq']
    · simp [h, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp [hx]

lemma sum_patch (T : Finset V) (v : Weight V) :
    ∑ A, patch T v A = ∑ y ∈ T, (1 - deg v y) := by
  unfold patch
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.sum_ite_eq']

end Clip

open Clip in
theorem clip {V : Type} [Fintype V] [DecidableEq V] (T : Finset V) (w : Weight V)
    (hw : ∀ A, 0 ≤ w A) {r : ℕ} (hr : 1 ≤ r)
    (supp : ∀ A, 0 < w A → A ⊆ T ∧ A.card = r) :
    ∃ u : Weight V, (∀ A, 0 ≤ u A) ∧ (∀ A, 0 < u A → 0 < w A ∨ ∃ x, A = {x}) ∧
      (∀ x ∈ T, deg u x = 1) ∧ (∀ x y, x ≠ y → pair u x y ≤ pair w x y) ∧
      (∑ A, u A) ≤ (T.card:ℝ)/r + ((r:ℝ)+2)*(∑ x ∈ T, |deg w x - 1|) := by
  set v := cut T w with hv
  refine ⟨fun A => v A + patch T v A, ?_, ?_, ?_, ?_, ?_⟩
  · -- nonnegativity
    intro A
    refine add_nonneg (cut_nonneg T w hw A) (Finset.sum_nonneg fun y hy => ?_)
    split_ifs
    · linarith [deg_cut_le T w hw y hy]
    · exact le_rfl
  · -- support
    intro A hA
    by_contra hcon
    simp only [not_or, not_lt, not_exists] at hcon
    obtain ⟨hwA, hsing⟩ := hcon
    have h1 : v A = 0 := by
      rcases (cut_nonneg T w hw A).lt_or_eq with h | h
      · exact absurd (cut_pos T w hw A h) (not_lt.mpr hwA)
      · exact h.symm
    have h2 : patch T v A = 0 :=
      Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun h => absurd h (hsing y)
    simp only [h1, h2, add_zero, lt_irrefl] at hA
  · -- regularity
    intro x hx
    have : deg (fun A => v A + patch T v A) x = deg v x + deg (patch T v) x := by
      unfold deg
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      ring
    rw [this, deg_patch T v x hx]
    ring
  · -- codegrees
    intro x y hxy
    unfold pair
    refine Finset.sum_le_sum fun A _ => ?_
    have := patch_pair_zero T v A (x := x) (y := y) hxy
    have h2 := mul_le_mul_of_nonneg_right (cut_le T w hw A) (flag_nonneg (x ∈ A ∧ y ∈ A))
    calc (v A + patch T v A) * flag (x ∈ A ∧ y ∈ A)
        = v A * flag (x ∈ A ∧ y ∈ A) + patch T v A * flag (x ∈ A ∧ y ∈ A) := by ring
      _ ≤ w A * flag (x ∈ A ∧ y ∈ A) := by rw [this, add_zero]; exact h2
  · -- total weight
    set D := ∑ x ∈ T, |deg w x - 1| with hD
    set W := ∑ A, w A with hW
    set Sv := ∑ A, v A with hSv
    have hsuppw : ∀ A, w A ≠ 0 → A ⊆ T ∧ A.card = r := fun A h =>
      supp A (lt_of_le_of_ne (hw A) (Ne.symm h))
    have hsuppv : ∀ A, v A ≠ 0 → A ⊆ T ∧ A.card = r := fun A h =>
      supp A (cut_pos T w hw A (lt_of_le_of_ne (cut_nonneg T w hw A) (Ne.symm h)))
    have hDnn : 0 ≤ D := Finset.sum_nonneg fun x _ => abs_nonneg _
    -- total of u
    have htot : ∑ A, (v A + patch T v A) = T.card - (r - 1) * Sv := by
      rw [Finset.sum_add_distrib, sum_patch, Finset.sum_sub_distrib, sum_deg T v hsuppv]
      simp
      ring
    -- loss bound
    have hloss : W - Sv ≤ D := by
      refine (loss_le T w hw).trans (Finset.sum_le_sum fun x _ => ?_)
      exact max_le (le_abs_self _) (abs_nonneg _)
    -- original total
    have hrW : (T.card : ℝ) - D ≤ r * W := by
      rw [← sum_deg T w hsuppw, hD]
      have : (T.card : ℝ) = ∑ x ∈ T, (1 : ℝ) := by simp
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      linarith [neg_abs_le (deg w x - 1)]
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrpos : (0 : ℝ) < r := by linarith
    rw [htot]
    rw [← mul_le_mul_iff_of_pos_left hrpos, mul_add, mul_div_cancel₀ _ hrpos.ne']
    have e1 := mul_le_mul_of_nonneg_left hloss (by linarith : (0 : ℝ) ≤ r - 1)
    have e2 := mul_le_mul_of_nonneg_left hrW (by linarith : (0 : ℝ) ≤ r - 1)
    have e3 := mul_le_mul_of_nonneg_left e1 hrpos.le
    have e4 : 0 ≤ D * (2 * r + 1) := mul_nonneg hDnn (by linarith)
    nlinarith

end
end Sharp

#print axioms Sharp.clip

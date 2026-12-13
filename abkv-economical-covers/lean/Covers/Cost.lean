import Covers.Core
import Covers.Retention

/-!
# Averaging the cost of a partial covering

An edge labelled false is chosen. For a fixed edge e the residual count
inside e is tested with e excluded from every incidence set. Linearity
makes these reduced incidence sets disjoint, so the retention formula
bounds the probability that the count is short.
-/

namespace Cover
open Finset

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
variable {H : E → Finset V} {D k r : ℕ}

def short (H : E → Finset V) (b : E → Bool) (r : ℕ) : Finset E :=
  univ.filter fun e => (residual (fun v => (inc H v).erase e) b (H e)).card ≤ r

def chosen (b : E → Bool) : Finset E :=
  univ.filter fun e => b e = false

lemma chosen_mean (t : ℝ) :
    ∑ b : E → Bool, weight t b * (chosen b).card = Fintype.card E * (1-t) := by
  simp only [chosen, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  have hit (e : E) :
      ∑ b : E → Bool, weight t b * (if b e = false then (1 : ℝ) else 0) = 1-t := by
    have keep : ∑ b : E → Bool, weight t b * (if b e = true then (1 : ℝ) else 0) = t := by
      simpa using kept t ({e} : Finset E)
    calc
      _ = ∑ b : E → Bool, (weight t b -
          weight t b * (if b e = true then (1 : ℝ) else 0)) := by
        apply sum_congr rfl
        intro b _
        cases h : b e <;> simp
      _ = _ := by rw [sum_sub_distrib, weight_total, keep]
  simp_rw [hit]
  simp [mul_sub]

lemma residual_mean (h : Linear H D k) (t : ℝ) :
    ∑ b : E → Bool, weight t b * (residual (inc H) b univ).card =
      Fintype.card V * t^D := by
  simp only [residual, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_sum]
  rw [sum_comm]
  simp_rw [kept, h.deg]
  simp

private lemma cutoff (hr : 2 ≤ r) (n : ℕ) :
    (if n ≤ r then (1 : ℝ) else 0) ≤ (r : ℝ)*2^r*(1/2 : ℝ)^n := by
  split
  next h =>
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have hn : (2 : ℝ)^n ≤ 2^r := pow_le_pow_right₀ (by norm_num) h
    rw [div_pow, one_pow, ← div_eq_mul_one_div]
    exact (one_le_div (by positivity)).mpr (hn.trans (le_mul_of_one_le_left (by positivity) hr'))
  next => positivity

omit [Fintype V] in
lemma short_mean (h : Linear H D k) (hr : 2 ≤ r) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ b : E → Bool, weight t b * (short H b r).card ≤
      Fintype.card E * ((r : ℝ)*2^r*(1-t^(D-1)/2)^k) := by
  simp only [short, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  have total : ∑ _e : E, ((r : ℝ)*2^r*(1-t^(D-1)/2)^k) =
      Fintype.card E * ((r : ℝ)*2^r*(1-t^(D-1)/2)^k) := by simp
  rw [← total]
  apply sum_le_sum
  intro e _
  let A (v : V) := (inc H v).erase e
  have sz : ∀ v ∈ H e, (A v).card = D-1 := by
    intro v hv
    have he : e ∈ inc H v := mem_filter.mpr ⟨mem_univ e, hv⟩
    unfold A
    rw [card_erase_of_mem he, h.deg]
  have law : ∑ b : E → Bool, weight t b * (1/2 : ℝ)^(residual A b (H e)).card =
      (1-t^(D-1)/2)^k := by
    rw [thin t (H e) A sz (h.outside e), h.size]
  rw [← law, mul_sum]
  apply sum_le_sum
  intro b _
  rw [mul_left_comm ((r : ℝ)*2^r)]
  exact mul_le_mul_of_nonneg_left (cutoff hr _) (weight_nonneg ht hu b)

/-- Some labelling attains at most the sum of the three expected costs.
The coefficient C is arbitrary because the residual expectation is exact. -/
theorem cost (h : Linear H D k) (hr : 2 ≤ r) {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (C : ℝ) :
    ∃ b : E → Bool,
      ((chosen b).card : ℝ) + (short H b r).card + C*(residual (inc H) b univ).card/r ≤
        (Fintype.card E : ℝ)*(1-t + (r : ℝ)*2^r*(1-t^(D-1)/2)^k) +
          C*Fintype.card V*t^D/r := by
  let f (b : E → Bool) : ℝ :=
    ((chosen b).card : ℝ) + (short H b r).card + C*(residual (inc H) b univ).card/r
  obtain ⟨a, _, hmin⟩ := exists_min_image univ f univ_nonempty
  refine ⟨a, ?_⟩
  calc
    f a = ∑ b : E → Bool, weight t b * f a := by rw [← sum_mul, weight_total, one_mul]
    _ ≤ ∑ b : E → Bool, weight t b * f b := sum_le_sum fun b hb =>
      mul_le_mul_of_nonneg_left (hmin b hb) (weight_nonneg ht hu b)
    _ = (∑ b : E → Bool, weight t b * (chosen b).card) +
        (∑ b : E → Bool, weight t b * (short H b r).card) +
        C*(∑ b : E → Bool, weight t b * (residual (inc H) b univ).card)/r := by
      simp only [f, mul_add, sum_add_distrib, mul_sum, div_eq_mul_inv, sum_mul]
      congr 1
      apply sum_congr rfl
      intro b _
      ring
    _ ≤ _ := by
      rw [chosen_mean, residual_mean h, mul_add (Fintype.card E : ℝ), mul_assoc C]
      exact add_le_add (add_le_add le_rfl (short_mean h hr ht hu)) le_rfl

end Cover

#print axioms Cover.cost

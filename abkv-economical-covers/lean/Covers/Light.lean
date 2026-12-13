import Covers.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A small transversal sees few points on at least half of the grid lines -/
namespace Sharp
open Finset Real
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X]
  {D k a : ℕ} {H : I → Finset X}

def light (H : I → Finset X) (J : Finset X) (a : ℕ) : Finset I :=
  univ.filter fun i => (H i ∩ J).card ≤ a

theorem light_size (h : Cover.Linear H k (2*D)) (hd : 2 ≤ D) (ha : 1 ≤ a)
    (J : Finset X) (small : 4*D*J.card ≤ a*Fintype.card X) :
    (Fintype.card I) ≤ 2 * (light H J a).card := by
  let m := fun i => (H i ∩ J).card
  have total : ∑ i, m i = J.card*k := by
    have cnt (i) : m i = ∑ x ∈ J, if x ∈ H i then (1:ℕ) else 0 := by
      simp [m,inter_comm]
    simp_rw [cnt]
    rw [sum_comm]
    have eq (x : X) : (∑ i, if x ∈ H i then (1:ℕ) else 0) = k := by
      simpa only [Cover.inc, card_filter] using h.deg x
    simp [eq]
  have bound : Fintype.card I * a ≤ (light H J a).card * a + J.card*k := by
    have hit : ∀ i : I, a ≤ (if (H i ∩ J).card ≤ a then a else 0) + m i := by
      intro i
      unfold m
      split <;> omega
    have sums := sum_le_sum (s := univ) (fun i _ => hit i)
    rw [sum_add_distrib,total,← sum_filter,sum_const,sum_const,card_univ] at sums
    simpa only [light, smul_eq_mul] using sums
  have cnt := h.count
  have num : 2*D*(2*(J.card*k)) ≤ 2*D*(Fintype.card I*a) := by
    calc
      _ = 4*D*J.card*k := by ring
      _ ≤ a*Fintype.card X*k := Nat.mul_le_mul_right k small
      _ = a*(Fintype.card X*k) := by ring
      _ = _ := by rw [cnt]; ring
  have b := Nat.le_of_mul_le_mul_left num (by omega)
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [mul_assoc]
  omega

/-- Room for the union bound, expressed without asymptotic notation. -/
theorem exponent_gap {N M : ℕ} (hn : 0 < N) (hd : 2 ≤ D)
    (count : N*k = M*(2*D))
    (gap : (4+(a:ℝ)*log D)*(4:ℝ)^a < k) :
    exp ((1+(a:ℝ)*log D/4)*(N:ℝ)/D) * exp (-((M:ℝ)/2)*(1/4:ℝ)^a) < 1 := by
  rw [← exp_add, exp_lt_one_iff, one_div, inv_pow]
  have eq : (N:ℝ)*k = (M:ℝ)*(2*D) := by exact_mod_cast count
  have dp : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have np : (0:ℝ) < N := by exact_mod_cast hn
  have e := mul_lt_mul_of_pos_left gap np
  rw [eq] at e
  field_simp
  linarith

end Sharp
#print axioms Sharp.light_size
#print axioms Sharp.exponent_gap

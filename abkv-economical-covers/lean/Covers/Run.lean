import Covers.Step
import Covers.Stages
import Covers.Numbers

/-! # An explicit schedule for small fractional pair loads -/
namespace Sharp
open Finset Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {δ : ℝ}

private def start (F : Frame V k δ) : State F 1 0 0 where
  Ω := Unit
  P := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  J := fun _ => ∅
  ok := by simp
  cost := by simp [avg]
  valid := by simp [Valid,avg,rest,flag]

/-- Run k rounds. In round i only r i vertices of each edge are required.
The expected number of remaining points is n times exp(-i). -/
theorem schedule (F : Frame V k δ) (hk : 100 ≤ k)
    (hd : 0 ≤ δ) (h : δ ≤ exp (-4*(k:ℝ))) :
    ∃ γ d : ℝ, Nonempty (State F (exp (-(k:ℝ))) γ d) ∧
      d + Fintype.card V * exp (-(k:ℝ)) ≤ 10*Fintype.card V/(k:ℝ) := by
  obtain ⟨r,rank,total⟩ := stages (by omega : 1 ≤ k)
  obtain ⟨b,η,a,hb,he,he',ha,small,cor,err,cap⟩ := numbers hk
  let fee := fun i : ℕ => exp (-(i:ℝ))*(1/(r i:ℝ)+2/(k:ℝ))
  let n : ℝ := Fintype.card V
  have loop (i : ℕ) (hi : i ≤ k) : Nonempty (State F (exp (-(i:ℝ))) (i*b)
      (n * ∑ j ∈ range i, fee j)) := by
    induction i with
    | zero => simpa using (show Nonempty (State F 1 0 0) from ⟨start F⟩)
    | succ i ih =>
      obtain ⟨s⟩ := ih (by omega)
      obtain ⟨hr,hk',hr'⟩ := rank i hi
      have scale : δ*(1/exp (-(i:ℝ)))^(r i-1) ≤ b := by
        refine le_trans ?_ cap
        rw [exp_neg, one_div, inv_inv, ← exp_nat_mul]
        have hprod : (↑(r i-1) : ℝ)*i ≤ (k:ℝ) := by
          rw [mul_comm]
          exact_mod_cast hr'
        gcongr
      have cp : exp (((i:ℝ)*b)*(2*(k:ℝ))^2) ≤ 1+η := by
        apply le_trans _ cor
        have hi' := Nat.le_of_succ_le hi
        gcongr
      have adv := advance F s hr hk' hd (exp_pos _) (exp_le_one_iff.mpr (by simp))
        (by positivity) hb he he' ha scale cp err small
      rw [sum_range_succ,mul_add, Nat.cast_succ,add_mul,one_mul, neg_add,exp_add]
      exact adv
  refine ⟨_,_,loop k le_rfl,?_⟩
  have bound : (∑ j ∈ range k, fee j) + exp (-(k:ℝ)) ≤ 10/k := total
  calc
    _ = n*((∑ j ∈ range k, fee j) + exp (-(k:ℝ))) := (mul_add _ _ _).symm
    _ ≤ n*(10/k) := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
    _ = _ := by unfold n; ring

end
end Sharp
#print axioms Sharp.schedule

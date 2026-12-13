import Covers.Mix
import Covers.Clip
import Covers.Restrict
import Covers.Variance
import Covers.Round

/-! # One step of the weighted covering procedure -/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} {δ ρ γ d b a η : ℝ}

private lemma one_step (F : Frame V k δ) (G : Frame V r δ)
    (sub : ∀ A, 0 < G.w A → Allowed F A)
    (hr : 1 ≤ r) (hp : 0 < ρ) (hb : 0 ≤ b) (pair_cap : δ*(1/ρ)^(r-1) ≤ b)
    (T : Finset V) :
    ∃ (P : Law (Finset V → Bool)) (J : (Finset V → Bool) → Family V),
    (∀ y, ∀ A ∈ J y, Allowed F A) ∧
    avg P (fun y => ((J y).card : ℝ)) ≤ 1/(r:ℝ)*T.card +
      ((r:ℝ)+2)*(∑ x : V, flag (x ∈ T)*|deg (raw G ρ T) x - 1|) ∧
    (∀ x ∈ T, avg P (fun y => flag (x ∈ rest T (J y))) = exp (-1)) ∧
    ∀ S ⊆ T, exp (-(S.card:ℝ)) ≤ avg P (fun y => flag (S ⊆ rest T (J y))) ∧
      avg P (fun y => flag (S ⊆ rest T (J y))) ≤ exp (-(S.card:ℝ) + b*(S.card:ℝ)^2) := by
  have pos (A) : 0 ≤ raw G ρ T A :=
    mul_nonneg (mul_nonneg (G.pos A) (by positivity)) (Clip.flag_nonneg _)
  have support (A) (h : 0 < raw G ρ T A) : 0 < G.w A ∧ A ⊆ T := by
    constructor
    · exact lt_of_le_of_ne (G.pos A) (fun e => by simp [raw,← e] at h)
    · by_contra hn
      simp [raw, no hn] at h
  obtain ⟨w,wp,dom,reg,low,cost⟩ := clip T _ pos hr (fun A h =>
    ⟨(support A h).2,G.rank A (support A h).1⟩)
  have cap (x y : V) (ne : x ≠ y) : pair w x y ≤ b := by
    refine (low x y ne).trans (le_trans ?_ pair_cap)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (G.low x y ne)
      (show 0 ≤ (1/ρ)^(r-1) by positivity))
    rw [pair, pair, sum_mul]
    refine sum_le_sum fun A _ => ?_
    by_cases h : A ⊆ T
    · simp only [raw,yes h,mul_one]
      exact le_of_eq (mul_right_comm _ _ _)
    · simp only [raw,no h,mul_zero,zero_mul]
      exact mul_nonneg (mul_nonneg (G.pos A) (Clip.flag_nonneg _)) (by positivity)
  obtain ⟨P,J,hj,hc,hx,hS⟩ := activate T w wp reg hb cap
  refine ⟨P,J,?_,hc.trans (cost.trans (le_of_eq ?_)),hx,hS⟩
  · intro y A ha
    rcases dom A (hj y A ha) with h|⟨x,rfl⟩
    · exact sub A (support A h).1
    obtain ⟨B,hB,hx'⟩ := F.exists_edge x
    exact ⟨B,hB,singleton_subset_iff.mpr hx'⟩
  · have eq (x : V) (u : ℝ) : flag (x ∈ T)*u = if x ∈ T then u else 0 := by
      by_cases hx' : x ∈ T <;> simp [flag,hx']
    simp_rw [eq]
    rw [← sum_filter]
    simp [div_eq_mul_inv,mul_comm]

theorem advance (F : Frame V k δ) (s : State F ρ γ d)
    (hr : 1 ≤ r) (hk : r ≤ k) (hd : 0 ≤ δ)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (hg : 0 ≤ γ)
    (hb : 0 ≤ b) (he : 0 ≤ η) (he' : η ≤ 1) (ha : 0 < a)
    (scale : δ*(1/ρ)^(r-1) ≤ b)
    (cor : exp (γ*(2*(k:ℝ))^2) ≤ 1+η)
    (err : 2*η + 2*(k:ℝ)*b ≤ a^2)
    (small : ((k:ℝ)+2)*a ≤ 2/k) :
    Nonempty (State F (ρ*exp (-1)) (γ+b)
      (d + (Fintype.card V:ℝ)*(ρ*(1/(r:ℝ)+2/k)))) := by
  obtain ⟨G,sub⟩ := restrict_frame F hr hk
  let T := fun i => rest univ (s.J i)
  choose Q J good cost sing step using fun i => one_step F G sub hr hp hb scale (T i)
  have control (x : V) :
      avg s.P (fun i => flag (x ∈ T i)*|deg (raw G ρ (T i)) x - 1|) ≤ ρ*a := by
    apply variance G hr hd s.P T hp hp' he he' ha _ _ s.valid.1 x
    · rw [mul_assoc (2*(r:ℝ))]
      apply le_trans _ err
      gcongr
    · intro S hs
      have h : (S.card:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast (show S.card ≤ 2*k by omega)
      refine ⟨(s.valid.2 S).1,(s.valid.2 S).2.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ cor
      gcongr
  have bound : avg s.P (fun i => avg (Q i) (fun y => ((J i y).card:ℝ))) ≤
      (Fintype.card V:ℝ)*(ρ*(1/(r:ℝ)+2/k)) := by
    refine (mean_mono s.P cost).trans ?_
    rw [mean_add,mean_scale,mean_scale,mean_card s.P T s.valid.1,mean_sum]
    have h := sum_le_sum (s := univ) (fun x _ => control x)
    rw [sum_const,card_univ,nsmul_eq_mul] at h
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))) ?_
    have z : ((r:ℝ)+2)*a ≤ 2/k := (mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr hk) _) ha.le).trans small
    calc
      _ = (Fintype.card V:ℝ)*(ρ*(1/(r:ℝ) + ((r:ℝ)+2)*a)) := by ring
      _ ≤ _ := by gcongr
  refine ⟨⟨s.Ω × (Finset V → Bool),mix s.P Q,fun z => s.J z.1 ∪ J z.1 z.2,?_,?_,?_⟩⟩
  · rintro ⟨i,y⟩ A h
    exact (mem_union.mp h).elim (s.ok i A) (good i y A)
  · rw [mean_mix]
    refine le_trans ?_ (add_le_add s.cost bound)
    rw [← mean_add]
    apply mean_mono
    intro i
    rw [← mean_const (Q i) ((s.J i).card:ℝ),← mean_add]
    apply mean_mono
    intro y
    exact_mod_cast card_union_le (s.J i) (J i y)
  · have h := propagate s.P T s.valid Q J sing step
    simpa only [T,rest_rest] using h

end
end Sharp
#print axioms Sharp.advance

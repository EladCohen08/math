import Covers.Base
namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V Ω : Type} [Fintype V] [DecidableEq V] [Fintype Ω]
variable {r : ℕ} {δ ρ η a : ℝ}

def raw (F : Frame V r δ) (ρ : ℝ) (T : Finset V) : Weight V :=
  fun A => F.w A * (1/ρ)^(r-1) * flag (A ⊆ T)

private def atPoint (F : Frame V r δ) (x : V) (A : Finset V) : ℝ :=
  F.w A * flag (x ∈ A)

private lemma atPoint_nonneg (F : Frame V r δ) (x : V) (A : Finset V) :
    0 ≤ atPoint F x A := by
  unfold atPoint
  by_cases h : x ∈ A <;> simp [h, F.pos]

private lemma atPoint_pos (F : Frame V r δ) (x : V) (A : Finset V)
    (h : 0 < atPoint F x A) : x ∈ A ∧ A.card = r := by
  unfold atPoint at h
  by_cases hx : x ∈ A
  · exact ⟨hx, F.rank A (by simpa [hx] using h)⟩
  · simp [hx] at h

private lemma raw_sum (F : Frame V r δ) (ρ : ℝ) (x : V) (T : Finset V) :
    deg (raw F ρ T) x =
      ∑ A : Finset V, atPoint F x A * (1/ρ)^(r-1) * flag (A ⊆ T) := by
  unfold deg raw atPoint
  exact sum_congr rfl (fun _ _ => by ring)

private lemma avg_sum_swap {α : Type} [Fintype α] (P : Law Ω) (f : Ω → α → ℝ) :
    avg P (fun i => ∑ j, f i j) = ∑ j, avg P (fun i => f i j) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

private lemma avg_left (P : Law Ω) (c : ℝ) (f : Ω → ℝ) :
    avg P (fun i => c * f i) = c * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

private lemma scaled_pow (hr : 1 ≤ r) (hp : 0 < ρ) :
    (1/ρ)^(r-1) * ρ^r = ρ := by
  nth_rw 2 [show r = r - 1 + 1 by omega]
  rw [pow_succ, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hp.ne', one_pow, one_mul]

private lemma first_raw (F : Frame V r δ) (hr : 1 ≤ r)
    (P : Law Ω) (T : Ω → Finset V) (hp : 0 < ρ)
    (joint : ∀ S : Finset V, S.card ≤ 2*r →
      ρ^S.card ≤ avg P (fun i => flag (S ⊆ T i))) (x : V) :
    ρ ≤ avg P (fun i => deg (raw F ρ (T i)) x) := by
  simp_rw [raw_sum]
  rw [avg_sum_swap]
  calc
    ρ = ∑ A : Finset V, atPoint F x A * ρ := by
      rw [← sum_mul]
      change ρ = deg F.w x * ρ
      rw [F.reg, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro A _
      rw [avg_left]
      rcases (atPoint_nonneg F x A).eq_or_lt with h | h
      · simp [← h]
      obtain ⟨_, hA⟩ := atPoint_pos F x A h
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ h.le
      have hj := joint A (by omega)
      rw [hA] at hj
      exact (scaled_pow hr hp).symm.le.trans (mul_le_mul_of_nonneg_left hj (by positivity))

/-- Count the cost of other shared vertices, with multiplicity. -/
private def extra (F : Frame V r δ) (x : V) (A B : Finset V) : ℝ :=
  ∑ y ∈ A.erase x, F.w B * flag (x ∈ B ∧ y ∈ B)

private lemma weight_flag_nonneg (F : Frame V r δ) (B : Finset V) (p : Prop) :
    0 ≤ F.w B * flag p := by
  by_cases h : p <;> simp [h, F.pos]

private lemma extra_nonneg (F : Frame V r δ) (x : V) (A B : Finset V) :
    0 ≤ extra F x A B :=
  sum_nonneg (fun _ _ => weight_flag_nonneg _ _ _)

private lemma extra_total (F : Frame V r δ) (hd : 0 ≤ δ)
    (x : V) (A : Finset V) (hA : A.card = r) :
    ∑ B : Finset V, extra F x A B ≤ (r : ℝ) * δ := by
  unfold extra
  rw [sum_comm]
  calc
    _ ≤ ∑ _y ∈ A.erase x, δ := by
      exact sum_le_sum (fun y hy => F.low x y (mem_erase.mp hy).1.symm)
    _ = ((A.erase x).card : ℝ) * δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_erase_le.trans hA.le : (A.erase x).card ≤ r)) hd

private lemma pair_cost (F : Frame V r δ) (hr : 1 ≤ r)
    (hp : 0 < ρ) (hp' : ρ ≤ 1) (x : V) (A B : Finset V)
    (hA : 0 < atPoint F x A) (hB : 0 < atPoint F x B) :
    atPoint F x B * ((1/ρ)^(r-1) * ((1/ρ)^(r-1) * ρ^(A ∪ B).card)) ≤
      ρ * (atPoint F x B + (1/ρ)^(r-1) * extra F x A B) := by
  obtain ⟨hxA,ca⟩ := atPoint_pos F x A hA
  obtain ⟨hxB,cb⟩ := atPoint_pos F x B hB
  have hscale := scaled_pow hr hp
  have hpos : 0 < (1/ρ)^(r-1) := by positivity
  by_cases h : ∃ y ∈ A.erase x, y ∈ B
  · obtain ⟨y,hy,hy'⟩ := h
    have hcost : atPoint F x B ≤ extra F x A B := by
      unfold extra
      have hxy : x ∈ B ∧ y ∈ B := ⟨hxB, hy'⟩
      calc
        _ = F.w B * flag (x ∈ B ∧ y ∈ B) := by simp [atPoint, hxB, hxy]
        _ ≤ _ := single_le_sum (f := fun z : V => F.w B * flag (x ∈ B ∧ z ∈ B))
          (fun _ _ => weight_flag_nonneg _ _ _) hy
    have hsize : r ≤ (A ∪ B).card := ca.ge.trans (card_le_card subset_union_left)
    have hprob : (1/ρ)^(r-1) * ρ^(A ∪ B).card ≤ ρ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp' hsize) hpos.le).trans_eq hscale
    calc
      _ ≤ atPoint F x B * ((1/ρ)^(r-1) * ρ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprob hpos.le) hB.le
      _ = ρ * ((1/ρ)^(r-1) * atPoint F x B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hcost hpos.le).trans (le_add_of_nonneg_left hB.le)) hp.le
  · have hmeet : A ∩ B = {x} := by
      ext y
      rw [mem_inter, mem_singleton]
      constructor
      · intro hy
        by_contra hne
        exact h ⟨y, mem_erase.mpr ⟨hne,hy.1⟩, hy.2⟩
      · rintro rfl
        exact ⟨hxA,hxB⟩
    have hsize : (A ∪ B).card = r - 1 + r := by
      have hsum := card_union_add_card_inter A B
      rw [hmeet, card_singleton] at hsum
      omega
    have hpow : (1/ρ)^(r-1) * ρ^(A ∪ B).card = ρ^r := by
      rw [hsize, pow_add, ← mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hp.ne',
        one_pow, one_mul]
    rw [hpow, hscale, mul_comm (atPoint F x B) ρ]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg hpos.le (extra_nonneg _ _ _ _))) hp.le

private lemma avg_pair (F : Frame V r δ) (hr : 1 ≤ r)
    (P : Law Ω) (T : Ω → Finset V) (hp : 0 < ρ) (hp' : ρ ≤ 1) (he : 0 ≤ η)
    (joint : ∀ S : Finset V, S.card ≤ 2*r →
      avg P (fun i => flag (S ⊆ T i)) ≤ ρ^S.card * (1+η))
    (x : V) (A B : Finset V) (hA : 0 < atPoint F x A) :
    avg P (fun i =>
      atPoint F x A * (1/ρ)^(r-1) * flag (A ⊆ T i) *
      (atPoint F x B * (1/ρ)^(r-1) * flag (B ⊆ T i))) ≤
    (atPoint F x A * ρ * (1+η)) * (atPoint F x B + (1/ρ)^(r-1) * extra F x A B) := by
  rcases (atPoint_nonneg F x B).eq_or_lt with hB | hB
  · have hex := extra_nonneg F x A B
    simp only [← hB, zero_mul, mul_zero, zero_add, avg, sum_const_zero]
    positivity
  have ca := (atPoint_pos F x A hA).2
  have cb := (atPoint_pos F x B hB).2
  have hu := card_union_le A B
  have hprob := joint (A ∪ B) (by omega)
  let b := (1/ρ)^(r-1)
  have hb : 0 < b := by unfold b; positivity
  have hflag (i : Ω) : flag (A ⊆ T i) * flag (B ⊆ T i) = flag (A ∪ B ⊆ T i) := by
    rw [union_subset_iff]
    by_cases h : A ⊆ T i <;> by_cases g : B ⊆ T i <;> simp [h,g]
  calc
    _ = avg P (fun i => (atPoint F x A * b * (atPoint F x B * b)) *
        flag (A ∪ B ⊆ T i)) := by
          apply congrArg (avg P)
          funext i
          rw [← hflag i]
          unfold b
          ring
    _ = (atPoint F x A * b * (atPoint F x B * b)) *
        avg P (fun i => flag (A ∪ B ⊆ T i)) := avg_left _ _ _
    _ ≤ (atPoint F x A * b * (atPoint F x B * b)) *
        (ρ^(A ∪ B).card * (1+η)) := mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = (atPoint F x A * (1+η)) * (atPoint F x B * (b * (b * ρ^(A ∪ B).card))) := by ring
    _ ≤ (atPoint F x A * (1+η)) * (ρ * (atPoint F x B + b * extra F x A B)) :=
      mul_le_mul_of_nonneg_left (pair_cost F hr hp hp' x A B hA hB) (by positivity)
    _ = _ := by unfold b; ring

private lemma second_raw (F : Frame V r δ) (hr : 1 ≤ r) (hd : 0 ≤ δ)
    (P : Law Ω) (T : Ω → Finset V) (hp : 0 < ρ) (hp' : ρ ≤ 1) (he : 0 ≤ η)
    (joint : ∀ S : Finset V, S.card ≤ 2*r →
      avg P (fun i => flag (S ⊆ T i)) ≤ ρ^S.card * (1+η))
    (x : V) :
    avg P (fun i => (deg (raw F ρ (T i)) x)^2) ≤
      ρ * (1+η) * (1 + (1/ρ)^(r-1) * ((r : ℝ) * δ)) := by
  have hsum : ∑ A : Finset V, atPoint F x A = 1 := F.reg x
  simp_rw [raw_sum, sq, sum_mul_sum, avg_sum_swap]
  calc
    _ ≤ ∑ A : Finset V, (atPoint F x A * ρ * (1+η)) *
        (1 + (1/ρ)^(r-1) * ((r : ℝ) * δ)) := by
      apply sum_le_sum
      intro A _
      rcases (atPoint_nonneg F x A).eq_or_lt with hA | hA
      · simp [← hA, avg]
      calc
        _ ≤ ∑ B : Finset V, (atPoint F x A * ρ * (1+η)) *
              (atPoint F x B + (1/ρ)^(r-1) * extra F x A B) :=
            sum_le_sum (fun B _ => avg_pair F hr P T hp hp' he joint x A B hA)
        _ ≤ _ := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum, hsum]
          have ht := extra_total F hd x A (atPoint_pos F x A hA).2
          exact mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity)) _) (by positivity)
    _ = _ := by rw [← sum_mul, ← sum_mul, ← sum_mul, hsum, one_mul]

private lemma absent (F : Frame V r δ) (ρ : ℝ) (S : Finset V) (x : V) (h : x ∉ S) :
    deg (raw F ρ S) x = 0 := by
  unfold deg raw
  apply sum_eq_zero
  intro A _
  by_cases ha : A ⊆ S
  · have hx : x ∉ A := fun h' => h (ha h')
    simp [hx]
  · simp [ha]

private lemma linearize (F : Frame V r δ) (ρ a : ℝ) (S : Finset V) (x : V) :
    2*a * (flag (x ∈ S) * |deg (raw F ρ S) x - 1|) ≤
      (deg (raw F ρ S) x)^2 - 2*deg (raw F ρ S) x + (1+a^2)*flag (x ∈ S) := by
  by_cases hx : x ∈ S
  · rw [yes hx, one_mul, mul_one]
    have h := sq_nonneg (|deg (raw F ρ S) x - 1| - a)
    rw [sub_sq, sq_abs] at h
    linarith only [h]
  · simp [hx, absent F ρ S x hx]

private lemma avg_upper (P : Law Ω) (a : ℝ) (f g d : Ω → ℝ)
    (h : ∀ i, 2*a * f i ≤ (d i)^2 - 2*d i + (1+a^2)*g i) :
    2*a * avg P f ≤ avg P (fun i => (d i)^2) - 2 * avg P d + (1+a^2) * avg P g := by
  unfold avg
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (h i) (P.pos i)]

/-- Joint survival estimates through twice the rank suffice to control the
mean absolute deviation of the rescaled degree at a surviving point. -/
theorem variance (F : Frame V r δ) (hr : 1 ≤ r) (hd : 0 ≤ δ)
    (P : Law Ω) (T : Ω → Finset V) (hp : 0 < ρ) (hp' : ρ ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1) (ha : 0 < a)
    (small : 2*η + 2*(r:ℝ)*δ*(1/ρ)^(r-1) ≤ a^2)
    (joint : ∀ S : Finset V, S.card ≤ 2*r →
      ρ^S.card ≤ avg P (fun i => flag (S ⊆ T i)) ∧
      avg P (fun i => flag (S ⊆ T i)) ≤ ρ^S.card * (1+η))
    (single : ∀ x, avg P (fun i => flag (x ∈ T i)) = ρ) (x : V) :
    avg P (fun i => flag (x ∈ T i) * |deg (raw F ρ (T i)) x - 1|) ≤ ρ*a := by
  have h₁ := first_raw F hr P T hp (fun S h => (joint S h).1) x
  have h₂ := second_raw F hr hd P T hp hp' he (fun S h => (joint S h).2) x
  have h := avg_upper P a (fun i => flag (x ∈ T i) * |deg (raw F ρ (T i)) x - 1|)
    (fun i => flag (x ∈ T i)) (fun i => deg (raw F ρ (T i)) x)
    (fun i => linearize F ρ a (T i) x)
  rw [single x] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 2*a by positivity)).mp
  have h₃ := mul_le_mul_of_nonneg_left small hp.le
  have h₄ := mul_le_mul_of_nonneg_left he'
    (show 0 ≤ ρ * ((1/ρ)^(r-1) * ((r:ℝ)*δ)) by positivity)
  linarith only [h, h₁, h₂, h₃, h₄, mul_nonneg hp.le he]

end
end Sharp

#print axioms Sharp.variance

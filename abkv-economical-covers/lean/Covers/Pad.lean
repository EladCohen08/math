import Covers.Base

/-!
# Padding a weighted hypergraph to uniform rank

Add a block of m new vertices for each of the r positions. For each
missing position, choose one vertex of its block independently and
uniformly. The weight of an edge is spread over all these choices.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {r m : ℕ}

private def chance (_ : Fin r → Fin m) : ℝ := ∏ _i : Fin r, 1 / (m : ℝ)

/-- Probability of specifying the choices at an arbitrary set of positions. -/
private lemma prescribed (hm : 0 < m) (S : Finset (Fin r)) (a : Fin r → Fin m) :
    (∑ f, chance f * flag (∀ i ∈ S, f i = a i)) = (1 / (m : ℝ)) ^ S.card := by
  let g (i : Fin r) (b : Fin m) :=
    (1 / (m : ℝ)) * (if i ∈ S → b = a i then (1 : ℝ) else 0)
  have one (i : Fin r) :
      (∑ b, g i b) = if i ∈ S then 1 / (m : ℝ) else 1 := by
    by_cases hi : i ∈ S
    · simp [g, hi, mul_ite]
    · simp [g, hi, ne_of_gt hm]
  calc
    _ = ∑ f : Fin r → Fin m, ∏ i, g i (f i) := by
      apply sum_congr rfl
      intro f _
      simp only [g, chance, prod_mul_distrib, Fintype.prod_boole, flag]
      by_cases h : ∀ i ∈ S, f i = a i <;> simp [h]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = _ := by
      simp_rw [one]
      rw [Fintype.prod_ite_mem S (fun _ => 1 / (m : ℝ)), prod_const]

private lemma choose_one (hm : 0 < m) (i : Fin r) (b : Fin m) :
    (∑ f : Fin r → Fin m, chance f * flag (f i = b)) = 1 / (m : ℝ) := by
  simpa using prescribed hm {i} (fun _ => b)

private lemma choose_two (hm : 0 < m) (i j : Fin r) (b c : Fin m)
    (hne : (i, b) ≠ (j, c)) :
    (∑ f : Fin r → Fin m, chance f * flag (f i = b ∧ f j = c)) ≤
      (1 / (m : ℝ)) ^ 2 := by
  by_cases hij : i = j
  · subst j
    have h (f : Fin r → Fin m) : ¬(f i = b ∧ f i = c) :=
      fun ⟨h₁,h₂⟩ => hne (congrArg (Prod.mk i) (h₁.symm.trans h₂))
    simp only [no (h _), mul_zero, sum_const_zero]
    positivity
  · apply le_of_eq
    simpa [Ne.symm hij, card_pair hij] using
      prescribed hm {i,j} (fun t => if t = i then b else c)

private def positions (r n : ℕ) : Finset (Fin r) :=
  univ.map (Fin.castLEEmb (Nat.sub_le r n))

private lemma positions_card (r n : ℕ) : (positions r n).card = r - n := by
  simp [positions]

variable {V : Type} [Fintype V] [DecidableEq V]

private def extendEdge (B : Finset V) (f : Fin r → Fin m) :
    Finset (V ⊕ (Fin r × Fin m)) :=
  B.disjSum ((positions r B.card).image (fun i => (i, f i)))

omit [Fintype V] [DecidableEq V] in
private lemma dummy_mem (B : Finset V) (f : Fin r → Fin m) (i : Fin r) (b : Fin m) :
    Sum.inr (i,b) ∈ extendEdge B f ↔ i ∈ positions r B.card ∧ f i = b := by
  simp [extendEdge]

private def padded (r m : ℕ) (w : Weight V) : Weight (V ⊕ (Fin r × Fin m)) :=
  fun A => ∑ B, w B * ∑ f : Fin r → Fin m, chance f * flag (extendEdge B f = A)

private lemma padded_sum (w : Weight V) (g : Finset (V ⊕ (Fin r × Fin m)) → ℝ) :
    (∑ A, padded r m w A * g A) =
      ∑ B, w B * ∑ f : Fin r → Fin m, chance f * g (extendEdge B f) := by
  simp only [padded, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  simp only [mul_assoc, ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  simp [flag, ite_mul]

private lemma padded_original (r m : ℕ) (hm : 0 < m) (w : Weight V)
    (g : Finset (V ⊕ (Fin r × Fin m)) → ℝ) (h : Finset V → ℝ)
    (hg : ∀ B f, g (extendEdge B f) = h B) :
    (∑ A, padded r m w A * g A) = ∑ B, w B * h B := by
  have one : (∑ f : Fin r → Fin m, chance f) = 1 := by
    simpa using prescribed hm (∅ : Finset (Fin r)) (fun _ => ⟨0, hm⟩)
  rw [padded_sum]
  simp_rw [hg, ← sum_mul, one, one_mul]

private lemma padded_dummy (r : ℕ) (hm : 0 < m) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (cost : (∑ A, w A) ≤ m) (i : Fin r) (b : Fin m) :
    deg (padded r m w) (Sum.inr (i,b)) ≤ 1 := by
  rw [deg, padded_sum]
  calc
    _ ≤ ∑ A, w A * (1 / (m : ℝ)) := by
      apply sum_le_sum
      intro A _
      apply mul_le_mul_of_nonneg_left _ (pos A)
      by_cases ha : i ∈ positions r A.card
      · simp only [dummy_mem, ha, true_and, choose_one hm, le_refl]
      · simp only [dummy_mem, ha, false_and, no not_false, mul_zero, sum_const_zero]
        positivity
    _ ≤ m * (1 / (m : ℝ)) := by rw [← sum_mul]; gcongr
    _ = 1 := mul_one_div_cancel (by positivity)

private lemma padded_mixed (r : ℕ) (hm : 0 < m) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (sub : ∀ x, deg w x ≤ 1) (x : V) (i : Fin r) (b : Fin m) :
    pair (padded r m w) (Sum.inl x) (Sum.inr (i,b)) ≤ 1 / (m : ℝ) := by
  rw [pair, padded_sum]
  have orig (A : Finset V) (f : Fin r → Fin m) :
      Sum.inl x ∈ extendEdge A f ↔ x ∈ A := inl_mem_disjSum
  calc
    _ ≤ ∑ A, w A * flag (x ∈ A) * (1 / (m : ℝ)) := by
      apply sum_le_sum
      intro A _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pos A)
      by_cases hx : x ∈ A
      · by_cases ha : i ∈ positions r A.card
        · simp only [orig, hx, dummy_mem, ha, true_and, yes trivial, one_mul,
            choose_one hm, le_refl]
        · simp [orig, hx, dummy_mem, ha]
      · simp [orig, hx]
    _ = deg w x * (1 / (m : ℝ)) := by rw [← sum_mul, deg]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (sub x)

private lemma padded_both (r : ℕ) (hm : 0 < m) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (cost : (∑ A, w A) ≤ m) (i j : Fin r) (b c : Fin m)
    (hne : (i,b) ≠ (j,c)) :
    pair (padded r m w) (Sum.inr (i,b)) (Sum.inr (j,c)) ≤ 1 / (m : ℝ) := by
  rw [pair, padded_sum]
  calc
    _ ≤ ∑ A, w A * (1 / (m : ℝ)) ^ 2 := by
      apply sum_le_sum
      intro A _
      apply mul_le_mul_of_nonneg_left _ (pos A)
      by_cases hi : i ∈ positions r A.card
      · by_cases hj : j ∈ positions r A.card
        · simp only [dummy_mem, hi, hj, true_and]
          exact choose_two hm i j b c hne
        · simp only [dummy_mem, hj, false_and, and_false, no not_false, mul_zero, sum_const_zero]
          positivity
      · simp only [dummy_mem, hi, false_and, no not_false, mul_zero, sum_const_zero]
        positivity
    _ ≤ m * (1 / (m : ℝ)) ^ 2 := by rw [← sum_mul]; gcongr
    _ = _ := by rw [sq, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]

/-- Pad each edge to size r while keeping original degrees and the
pair bound. Each positive edge projects to an original positive edge. -/
theorem pad {V : Type} [Fintype V] [DecidableEq V] {r D m : ℕ}
    (hd : 2 ≤ D) (hm : D ≤ m) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (rank : ∀ A, 0 < w A → A.card ≤ r) (sub : ∀ x, deg w x ≤ 1)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1 / (D : ℝ)) (cost : (∑ A, w A) ≤ m) :
    ∃ u : Weight (V ⊕ (Fin r × Fin m)), (∀ A, 0 ≤ u A) ∧
      (∀ A, 0 < u A → A.card = r ∧ ∃ B, 0 < w B ∧ ∀ x : V, Sum.inl x ∈ A → x ∈ B) ∧
      (∀ x, deg u (Sum.inl x) = deg w x) ∧ (∀ x, deg u x ≤ 1) ∧
      (∀ x y, x ≠ y → pair u x y ≤ 1 / (D : ℝ)) := by
  have mp : 0 < m := by omega
  have keep (x : V) : deg (padded r m w) (Sum.inl x) = deg w x := by
    unfold deg
    apply padded_original r m mp
    intro B f
    simp [extendEdge]
  refine ⟨padded r m w, ?_, ?_, keep, ?_, ?_⟩
  · intro A
    apply sum_nonneg
    intro B _
    apply mul_nonneg (pos B)
    apply sum_nonneg
    intro f _
    unfold chance flag
    split <;> positivity
  · intro A ha
    unfold padded at ha
    obtain ⟨B, _, hb⟩ := exists_ne_zero_of_sum_ne_zero ha.ne'
    have hp : 0 < w B := (pos B).lt_of_ne (left_ne_zero_of_mul hb).symm
    obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hb)
    have he : extendEdge B f = A := by
      by_contra hn
      simp [hn] at hf
    subst A
    refine ⟨?_, B, hp, fun _ hx => inl_mem_disjSum.mp hx⟩
    rw [extendEdge, card_disjSum, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      positions_card, Nat.add_sub_of_le (rank B hp)]
  · rintro (x | ⟨i,b⟩)
    · rw [keep]
      exact sub x
    · exact padded_dummy r mp w pos cost i b
  · have small : 1 / (m : ℝ) ≤ 1 / (D : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hm)
    rintro (x | ⟨i,b⟩) (y | ⟨j,c⟩) hne
    · apply le_trans _ (low x y (fun h => hne (congrArg Sum.inl h)))
      apply le_of_eq
      unfold pair
      apply padded_original r m mp
      intro B f
      simp [extendEdge]
    · exact (padded_mixed r mp w pos sub x j c).trans small
    · simpa only [pair, and_comm] using (padded_mixed r mp w pos sub y i b).trans small
    · exact (padded_both r mp w pos cost i j b c (fun h => hne (congrArg Sum.inr h))).trans small

end
end Sharp

#print axioms Sharp.pad

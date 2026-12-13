import Covers.Base

/-!
# One independent round of activation

Choose each positive-weight set A with probability 1 − exp (−w A).
A test set survives exactly when all the sets incident with it are
skipped. We bound their total weight by the first two union estimates.
-/
namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The label true means the set is skipped. -/
private def mass (w : Weight V) (b : Finset V → Bool) : ℝ :=
  ∏ A, if b A then exp (-w A) else 1 - exp (-w A)

private lemma kept (w : Weight V) (U : Family V) :
    (∑ b : Finset V → Bool, mass w b *
      (if ∀ A ∈ U, b A = true then (1 : ℝ) else 0)) =
      exp (-(∑ A ∈ U, w A)) := by
  let f (A : Finset V) (z : Bool) :=
    (if z then exp (-w A) else 1 - exp (-w A)) *
    (if A ∈ U → z = true then (1 : ℝ) else 0)
  have one (A : Finset V) :
      (∑ z : Bool, f A z) = if A ∈ U then exp (-w A) else 1 := by
    by_cases h : A ∈ U <;> simp [f, h]
  calc
    _ = ∑ b : Finset V → Bool, ∏ A, f A (b A) := by
      apply sum_congr rfl
      intro b _
      simp only [f, mass, prod_mul_distrib, Fintype.prod_boole]
    _ = ∏ A, ∑ z : Bool, f A z := (Fintype.prod_sum f).symm
    _ = _ := by
      simp_rw [one]
      rw [Fintype.prod_ite_mem U (fun A => exp (-w A)), ← exp_sum, sum_neg_distrib]

private lemma total_mass (w : Weight V) : ∑ b, mass w b = 1 := by
  simpa using kept w ∅

private def labels (w : Weight V) (pos : ∀ A, 0 ≤ w A) : Law (Finset V → Bool) where
  w := mass w
  pos b := by
    apply prod_nonneg
    intro A _
    split
    · exact (exp_pos _).le
    · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (pos A)))
  total := total_mass w

private def chosen (w : Weight V) (b : Finset V → Bool) : Family V :=
  univ.filter fun A => b A = false ∧ 0 < w A

private lemma cost (w : Weight V) (pos : ∀ A, 0 ≤ w A) :
    avg (labels w pos) (fun b => ((chosen w b).card : ℝ)) ≤ ∑ A, w A := by
  simp only [avg, labels, chosen, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro A _
  by_cases h : 0 < w A
  · have keep : ∑ b : Finset V → Bool, mass w b *
        (if b A = true then (1 : ℝ) else 0) = exp (-w A) := by
      simpa using kept w {A}
    calc
      _ = ∑ b : Finset V → Bool, (mass w b -
          mass w b * (if b A = true then (1 : ℝ) else 0)) := by
        apply sum_congr rfl
        intro b _
        cases hb : b A <;> simp [h]
      _ ≤ _ := by
        rw [sum_sub_distrib, total_mass, keep]
        linarith [add_one_le_exp (-w A)]
  · simpa [h] using pos A

private def incident (w : Weight V) (x : V) : Family V :=
  univ.filter fun A => x ∈ A ∧ 0 < w A

private lemma incident_weight (w : Weight V) (pos : ∀ A, 0 ≤ w A) (x : V) :
    ∑ A ∈ incident w x, w A = deg w x := by
  rw [incident, sum_filter, deg]
  apply sum_congr rfl
  intro A _
  rcases (pos A).eq_or_lt with h | h
  · simp [← h]
  · by_cases hx : x ∈ A <;> simp [hx, h]

private lemma overlap_weight (w : Weight V) (pos : ∀ A, 0 ≤ w A) (x y : V) :
    ∑ A ∈ incident w x ∩ incident w y, w A = pair w x y := by
  have eq : incident w x ∩ incident w y =
      univ.filter (fun A : Finset V => (x ∈ A ∧ y ∈ A) ∧ 0 < w A) := by
    ext A
    simp [incident]
    tauto
  rw [eq, sum_filter, pair]
  apply sum_congr rfl
  intro A _
  rcases (pos A).eq_or_lt with h | h
  · simp [← h]
  · by_cases hx : x ∈ A ∧ y ∈ A <;> simp [hx, h]

omit [Fintype V] in
private lemma union_weight_le (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (F : V → Family V) (S : Finset V) :
    ∑ A ∈ S.biUnion F, w A ≤ ∑ x ∈ S, ∑ A ∈ F x, w A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [biUnion_insert, sum_insert hx]
    have hi : 0 ≤ ∑ A ∈ F x ∩ S.biUnion F, w A := sum_nonneg fun A _ => pos A
    linarith [sum_union_inter (s₁ := F x) (s₂ := S.biUnion F) (f := w)]

private lemma incident_bounds (T : Finset V) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (reg : ∀ x ∈ T, deg w x = 1) {δ : ℝ} (hd : 0 ≤ δ)
    (low : ∀ x y, x ≠ y → pair w x y ≤ δ) (S : Finset V) (hs : S ⊆ T) :
    (∑ A ∈ S.biUnion (incident w), w A) ≤ (S.card : ℝ) ∧
      (S.card : ℝ) - δ*(S.card : ℝ)^2 ≤ ∑ A ∈ S.biUnion (incident w), w A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    obtain ⟨hxt, hst⟩ := insert_subset_iff.mp hs
    obtain ⟨hu, hl⟩ := ih hst
    have hi : 0 ≤ ∑ A ∈ incident w x ∩ S.biUnion (incident w), w A :=
      sum_nonneg fun A _ => pos A
    have hb : (∑ A ∈ incident w x ∩ S.biUnion (incident w), w A) ≤ S.card * δ := by
      rw [inter_biUnion]
      refine (union_weight_le w pos _ S).trans ?_
      calc
        _ ≤ ∑ _y ∈ S, δ := by
          apply sum_le_sum
          intro y hy
          rw [overlap_weight w pos]
          exact low x y (by rintro rfl; contradiction)
        _ = _ := by simp
    have eq := sum_union_inter (s₁ := incident w x) (s₂ := S.biUnion (incident w)) (f := w)
    rw [incident_weight w pos, reg x hxt] at eq
    rw [biUnion_insert, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith
    · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) hd]

private lemma survival (T : Finset V) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (S : Finset V) (hs : S ⊆ T) :
    avg (labels w pos) (fun b => flag (S ⊆ rest T (chosen w b))) =
      exp (-(∑ A ∈ S.biUnion (incident w), w A)) := by
  rw [← kept]
  apply sum_congr rfl
  intro b _
  have eq : S ⊆ rest T (chosen w b) ↔ ∀ A ∈ S.biUnion (incident w), b A = true := by
    constructor
    · intro h A hA
      obtain ⟨x, hx, hxA⟩ := mem_biUnion.mp hA
      obtain ⟨hxA', hw⟩ := (mem_filter.mp hxA).2
      by_contra hb
      have hm : A ∈ chosen w b := mem_filter.mpr ⟨mem_univ _, by simpa using hb, hw⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_biUnion.mpr ⟨A, hm, hxA'⟩)
    · intro h x hx
      refine mem_sdiff.mpr ⟨hs hx, ?_⟩
      intro he
      obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp he
      obtain ⟨hb, hw⟩ := (mem_filter.mp hA).2
      have ht := h A (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hxA, hw⟩⟩)
      simp [hb] at ht
  simp [labels, flag, eq]

/-- One round has exact survival probability exp (−1) at each vertex.
It controls the expected cost and joint survival of every test set. -/
theorem activate (T : Finset V) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (reg : ∀ x ∈ T, deg w x = 1) {δ : ℝ} (hd : 0 ≤ δ)
    (low : ∀ x y, x ≠ y → pair w x y ≤ δ) :
    ∃ (P : Law (Finset V → Bool)) (J : (Finset V → Bool) → Family V),
      (∀ b, ∀ A ∈ J b, 0 < w A) ∧ avg P (fun b => ((J b).card : ℝ)) ≤ ∑ A, w A ∧
      (∀ x ∈ T, avg P (fun b => flag (x ∈ rest T (J b))) = exp (-1)) ∧
      ∀ S ⊆ T, exp (-(S.card : ℝ)) ≤ avg P (fun b => flag (S ⊆ rest T (J b))) ∧
        avg P (fun b => flag (S ⊆ rest T (J b))) ≤ exp (-(S.card : ℝ) + δ*(S.card : ℝ)^2) := by
  refine ⟨labels w pos, chosen w, fun _ _ hA => (mem_filter.mp hA).2.2, cost w pos, ?_, ?_⟩
  · intro x hx
    simpa [incident_weight w pos, reg x hx] using
      survival T w pos {x} (singleton_subset_iff.mpr hx)
  intro S hs
  rw [survival T w pos S hs]
  obtain ⟨hu, hl⟩ := incident_bounds T w pos reg hd low S hs
  exact ⟨exp_monotone (neg_le_neg hu), exp_monotone (by linarith)⟩

/-- The same independent rounding at arbitrary intensity. -/
theorem first_draw (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (reg : ∀ x, deg w x = 1) (z : ℝ) (hz : 0 ≤ z) :
    ∃ (P : Law (Finset V → Bool)) (J : (Finset V → Bool) → Family V),
      (∀ b, ∀ A ∈ J b, 0 < w A) ∧ avg P (fun b => ((J b).card : ℝ)) ≤ z * ∑ A, w A ∧
      ∀ x, avg P (fun b => flag (x ∈ rest univ (J b))) = exp (-z) := by
  let u : Weight V := fun A => z * w A
  have up (A) : 0 ≤ u A := mul_nonneg hz (pos A)
  have d (x : V) : deg u x = z := by
    simp only [u, deg, mul_assoc, ← mul_sum]
    change z * deg w x = z
    rw [reg, mul_one]
  refine ⟨labels u up, chosen u, ?_, ?_, ?_⟩
  · intro b A h
    exact pos_of_mul_pos_right (show 0 < z * w A from (mem_filter.mp h).2.2) hz
  · simpa only [u, mul_sum] using cost u up
  · intro x
    simpa [incident_weight u up, d] using
      survival univ u up {x} (subset_univ _)

/-- Either a single edge per vertex is cheap, or the reciprocal
pair-weight bound is itself controlled by total fractional cost. -/
theorem mass_or_small {D : ℕ} (hd : 2 ≤ D) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (reg : ∀ x, deg w x = 1) (low : ∀ x y, x ≠ y → pair w x y ≤ 1 / (D:ℝ)) :
    (Fintype.card V:ℝ) ≤ 2 * ∑ A, w A ∨ (D:ℝ) ≤ 6 * ∑ A, w A := by
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have key (S : Finset V) (small : S.card ≤ D/2) : (S.card:ℝ) ≤ 2 * ∑ A, w A := by
    have h := (incident_bounds univ w pos (fun x _ => reg x)
      (by positivity : (0:ℝ) ≤ 1/(D:ℝ)) low S (subset_univ _)).2
    have cap : 2 * (S.card:ℝ) ≤ D := by exact_mod_cast (show 2*S.card ≤ D by omega)
    have t : 1 / (D:ℝ) * (S.card:ℝ)^2 ≤ S.card/2 := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) S.card)]
    have total : (∑ A ∈ S.biUnion (incident w), w A) ≤ ∑ A, w A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun A _ _ => pos A)
    linarith
  by_cases tiny : Fintype.card V ≤ D/2
  · left
    simpa using key univ (by simpa)
  right
  obtain ⟨S, hS⟩ := powersetCard_nonempty.mpr
    (show D/2 ≤ (univ : Finset V).card by simpa using (le_of_not_ge tiny))
  have hs := (mem_powersetCard.mp hS).2
  have bound : (D:ℝ) ≤ 3 * (S.card:ℝ) := by exact_mod_cast (show D ≤ 3*S.card by omega)
  linarith only [bound, key S hs.le]

end
end Sharp

#print axioms Sharp.activate

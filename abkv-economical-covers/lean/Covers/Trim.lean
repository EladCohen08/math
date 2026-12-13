import Covers.Base

/-!
# Turning a fractional cover into an exact fractional cover

At each vertex, keep the fraction of weight needed for degree one and
move the rest to the corresponding sets with that vertex erased. This
preserves all other degrees and total weight, including weight at ∅.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma trim_one (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (x : V) (full : 1 ≤ deg w x) :
    ∃ u : Weight V, (∀ A, 0 ≤ u A) ∧
      (∀ A, 0 < u A → ∃ B, 0 < w B ∧ A ⊆ B) ∧
      (∀ y, deg u y = if y = x then 1 else deg w y) ∧
      (∀ y z, pair u y z ≤ pair w y z) ∧ (∑ A, u A) = ∑ A, w A := by
  have hd : 0 < deg w x := lt_of_lt_of_le zero_lt_one full
  let q := 1 / deg w x
  have hq : 0 ≤ q := div_nonneg zero_le_one hd.le
  have hr : 0 ≤ 1 - q := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by simpa using full))
  let erased (A : Finset V) := ∑ B : Finset V, if A = B.erase x then w B else 0
  let u (A : Finset V) := q * w A + (1 - q) * erased A
  have move (f : Finset V → ℝ) :
      (∑ A, u A * f A) = q * (∑ A, w A * f A) +
        (1 - q) * ∑ B, w B * f (B.erase x) := by
    have he : (∑ A, erased A * f A) = ∑ B, w B * f (B.erase x) := by
      simp only [erased, sum_mul]
      rw [sum_comm]
      simp
    simp only [u, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, he]
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    refine add_nonneg (mul_nonneg hq (pos A)) (mul_nonneg hr (sum_nonneg ?_))
    intro B _
    exact ite_nonneg (pos B) le_rfl
  · intro A ha
    by_contra h
    have vanish (B : Finset V) (hs : A ⊆ B) : w B = 0 :=
      le_antisymm (not_lt.mp fun hb => h ⟨B, hb, hs⟩) (pos B)
    have hz : erased A = 0 := by
      apply sum_eq_zero
      intro B _
      split
      · next he => exact vanish B (he ▸ erase_subset _ _)
      · rfl
    exact ha.ne' (by simp [u, hz, vanish A (Subset.refl _)])
  · intro y
    unfold deg
    rw [move]
    by_cases hy : y = x
    · subst y
      simp [q]
      exact inv_mul_cancel₀ hd.ne'
    · simp only [mem_erase, hy, ne_eq, not_false_eq_true, true_and, ite_false]
      ring
  · intro y z
    have h : (∑ B : Finset V, w B * flag (y ∈ B.erase x ∧ z ∈ B.erase x)) ≤
        pair w y z := by
      apply sum_le_sum
      intro B _
      apply mul_le_mul_of_nonneg_left _ (pos B)
      by_cases hp : y ∈ B.erase x ∧ z ∈ B.erase x
      · rw [yes hp, yes (And.intro (mem_of_mem_erase hp.1) (mem_of_mem_erase hp.2))]
      · rw [no hp]
        unfold flag
        split <;> simp
    rw [pair, move]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hr)).trans ?_
    unfold pair
    exact le_of_eq (by ring)
  · simpa using (move (fun _ => 1)).trans (by simp; ring)

/-- Reduce all vertex degrees to one without increasing any pair weight or
the total weight. Every positive set comes from an original positive superset. -/
theorem trim (w : Weight V) (pos : ∀ A, 0 ≤ w A) (full : ∀ x, 1 ≤ deg w x) :
    ∃ u : Weight V, (∀ A, 0 ≤ u A) ∧
      (∀ A, 0 < u A → ∃ B, 0 < w B ∧ A ⊆ B) ∧
      (∀ x, deg u x = 1) ∧ (∀ x y, pair u x y ≤ pair w x y) ∧
      (∑ A, u A) ≤ ∑ A, w A := by
  have aux (T : Finset V) : ∃ u : Weight V, (∀ A, 0 ≤ u A) ∧
      (∀ A, 0 < u A → ∃ B, 0 < w B ∧ A ⊆ B) ∧
      (∀ x, deg u x = if x ∈ T then 1 else deg w x) ∧
      (∀ x y, pair u x y ≤ pair w x y) ∧ (∑ A, u A) = ∑ A, w A := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨w, pos, fun A ha => ⟨A, ha, Subset.refl _⟩,
        fun x => by simp, fun _ _ => le_rfl, rfl⟩
    | @insert x T hx ih =>
      obtain ⟨v, vp, vs, vd, vl, vm⟩ := ih
      have h : 1 ≤ deg v x := by simpa only [vd, ite_eq_right hx] using full x
      obtain ⟨u, up, us, ud, ul, um⟩ := trim_one v vp x h
      refine ⟨u, up, ?_, ?_, fun y z => (ul y z).trans (vl y z), um.trans vm⟩
      · intro A ha
        obtain ⟨B, hb, hab⟩ := us A ha
        obtain ⟨C, hc, hbc⟩ := vs B hb
        exact ⟨C, hc, hab.trans hbc⟩
      · intro y
        by_cases hy : y = x <;> simp [ud, vd, hy]
  obtain ⟨u, up, us, ud, ul, um⟩ := aux univ
  exact ⟨u, up, us, fun x => by simpa using ud x, ul, um.le⟩

end
end Sharp

#print axioms Sharp.trim

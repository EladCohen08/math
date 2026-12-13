import Covers.Base

/-!
# Cutting traces into bounded pieces

For each edge, split its intersection with the target into disjoint pieces
of size r and at most one smaller piece. Each piece inherits the weight of
its parent. Every target incidence survives exactly once.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

omit [Fintype V] in
private lemma pieces (hr : 2 ≤ r) (S : Finset V) :
    ∃ J : Family V, (∀ A ∈ J, A.card ≤ r ∧ A ⊆ S) ∧
      (∀ x, ∑ A ∈ J, flag (x ∈ A) = flag (x ∈ S)) ∧
      J.card * r ≤ r + S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.card ≤ r
    · exact ⟨{S}, by simp [hs], by simp, by simp⟩
    obtain ⟨D, sub, size⟩ := exists_subset_card_eq (le_of_not_ge hs)
    have split := card_sdiff_add_card_eq_card sub
    have small : S \ D ⊂ S := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      have := card_le_card h
      omega
    obtain ⟨J, supp, point, cost⟩ := ih _ small
    have fresh : D ∉ J := by
      intro hd
      obtain ⟨x, hx⟩ := card_pos.mp (show 0 < D.card by omega)
      exact (mem_sdiff.mp ((supp D hd).2 hx)).2 hx
    refine ⟨insert D J, ?_, ?_, ?_⟩
    · intro A hA
      rcases mem_insert.mp hA with rfl | ha
      · exact ⟨size.le, sub⟩
      · exact ⟨(supp A ha).1, (supp A ha).2.trans sdiff_subset⟩
    · intro x
      rw [sum_insert fresh, point]
      by_cases hx : x ∈ D
      · simp [hx, sub hx]
      · simp [hx]
    · rw [card_insert_of_notMem fresh, Nat.add_mul, one_mul]
      omega

/-- Cut the traces on T into sets of size at most r, preserving target degrees
and increasing no pair weight. Each full piece costs its total degree divided
by r, and each original edge pays for at most one leftover piece. -/
theorem cut (hr : 2 ≤ r) (w : Weight V) (pos : ∀ A, 0 ≤ w A) (T : Finset V) :
    ∃ u : Weight V, (∀ A, 0 ≤ u A) ∧
      (∀ A, 0 < u A → A.card ≤ r ∧ ∃ B, 0 < w B ∧ A ⊆ B) ∧
      (∀ x, deg u x = if x ∈ T then deg w x else 0) ∧
      (∀ x y, pair u x y ≤ pair w x y) ∧
      (∑ A, u A) ≤ (∑ A, w A) + (∑ x ∈ T, deg w x) / r := by
  choose J supp point cost using fun B : Finset V => pieces hr (T ∩ B)
  let c (B A : Finset V) := if A ∈ J B then w B else 0
  let u : Weight V := fun A => ∑ B, c B A
  have cp (B A : Finset V) : 0 ≤ c B A := by
    unfold c
    split
    · exact pos B
    · exact le_rfl
  have single (B : Finset V) (x : V) : deg (c B) x = w B * flag (x ∈ T ∩ B) := by
    rw [deg, ← point, mul_sum, ← Fintype.sum_ite_mem (J B) (fun A => w B * flag (x ∈ A))]
    simp only [c, ite_mul, zero_mul]
  refine ⟨u, fun A => sum_nonneg fun B _ => cp B A, ?_, ?_, ?_, ?_⟩
  · intro A hA
    by_contra h
    refine hA.ne' (sum_eq_zero fun B _ => ?_)
    by_cases hm : A ∈ J B
    · have hs := supp B A hm
      have hw : w B = 0 := le_antisymm (not_lt.mp fun hb =>
        h ⟨hs.1, B, hb, hs.2.trans inter_subset_right⟩) (pos B)
      simp [c, hw]
    · simp [c, hm]
  · intro x
    simp only [deg, u, sum_mul]
    rw [sum_comm]
    change (∑ B, deg (c B) x) = _
    by_cases hx : x ∈ T <;> simp [single, hx]
  · intro x y
    simp only [pair, u, sum_mul]
    rw [sum_comm]
    apply sum_le_sum
    intro B _
    by_cases hy : y ∈ B
    · calc
        _ ≤ deg (c B) x := by
          apply sum_le_sum
          intro A _
          apply mul_le_mul_of_nonneg_left _ (cp B A)
          by_cases ha : x ∈ A <;> by_cases hb : y ∈ A <;> simp [ha, hb]
        _ ≤ _ := by
          rw [single]
          apply mul_le_mul_of_nonneg_left _ (pos B)
          by_cases hx : x ∈ B <;> by_cases ht : x ∈ T <;> simp [hx, hy, ht]
    · simp only [hy, and_false, no (not_false), mul_zero]
      apply le_of_eq
      apply sum_eq_zero
      intro A _
      by_cases hm : A ∈ J B
      · have ha : y ∉ A := fun h => hy (mem_inter.mp ((supp B A hm).2 h)).2
        simp [ha]
      · simp [c, hm]
  · have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have incidence (B : Finset V) :
        ∑ x ∈ T, w B * flag (x ∈ B) = w B * (T ∩ B).card := by
      rw [← mul_sum]
      have bit (x : V) : flag (x ∈ B) = if x ∈ B then (1 : ℝ) else 0 := by
        by_cases hx : x ∈ B <;> simp [hx]
      simp_rw [bit]
      rw [sum_boole, filter_mem_eq_inter]
    unfold u deg
    rw [sum_comm, sum_comm (s := T)]
    simp_rw [incidence]
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro B _
    rw [show ∑ A, c B A = ∑ _A ∈ J B, w B from Fintype.sum_ite_mem _ (fun _ => w B),
      sum_const, nsmul_eq_mul, ← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ hr']
    have hc : ((J B).card : ℝ) * r ≤ (r : ℝ) + (T ∩ B).card := by exact_mod_cast cost B
    linarith [mul_le_mul_of_nonneg_left hc (pos B)]

end
end Sharp

#print axioms Sharp.cut

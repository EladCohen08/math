import Covers.Base

/-!
# Projecting a cover of a regular completion

Keep the edges which meet a full-degree vertex in each copy. Those
families are disjoint because such an edge lies entirely in one copy.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

theorem project {V : Type} [Fintype V] [DecidableEq V] {m r : ℕ}
    (hm : 0 < m) (w : Weight V) (J : Family (V × Fin m))
    (size : (J.card : ℝ) ≤ 100 * Fintype.card (V × Fin m) / r)
    (full : ∀ z : V × Fin m, ∃ A ∈ J, z ∈ A)
    (proj : ∀ A ∈ J, ∀ x i, (x,i) ∈ A → deg w x = 1 →
      ∃ B, 0 < w B ∧ A = B.image (fun v => (v,i))) :
    ∃ L : Family V, (∀ B ∈ L, 0 < w B) ∧
      (L.card : ℝ) ≤ 100 * Fintype.card V / r ∧
      ∀ x, deg w x = 1 → ∃ B ∈ L, x ∈ B := by
  let keep (i : Fin m) := J.filter (fun A => ∃ x, (x,i) ∈ A ∧ deg w x = 1)
  have disj : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint keep := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro A hi hj
    obtain ⟨ha, x, hx, hd⟩ := mem_filter.mp hi
    obtain ⟨_, y, hy, _⟩ := mem_filter.mp hj
    obtain ⟨B, _, hab⟩ := proj A ha x i hx hd
    rw [hab] at hy
    obtain ⟨_, _, h⟩ := mem_image.mp hy
    exact hne (Prod.mk.inj h).2
  have counted : (∑ i, (keep i).card) ≤ J.card := by
    rw [← card_biUnion disj]
    exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
  have cheap : ∃ i, ((keep i).card : ℝ) ≤ 100 * Fintype.card V / r := by
    by_contra h
    have hn : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩, mem_univ _⟩
    apply (not_lt_of_ge size)
    calc
      _ = ∑ _i : Fin m, (100 : ℝ) * Fintype.card V / r := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin,
          Nat.cast_mul]
        ring
      _ < ∑ i, ((keep i).card : ℝ) :=
        sum_lt_sum_of_nonempty hn fun i _ => lt_of_not_ge (fun g => h ⟨i,g⟩)
      _ ≤ _ := by exact_mod_cast counted
  obtain ⟨i, hi⟩ := cheap
  refine ⟨(keep i).image (fun A => A.image Prod.fst), ?_,
    (Nat.cast_le.mpr card_image_le).trans hi, ?_⟩
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨hj, x, hx, hd⟩ := mem_filter.mp ha
    obtain ⟨C, hc, rfl⟩ := proj A hj x i hx hd
    simpa [image_image, Function.comp_def] using hc
  · intro x hd
    obtain ⟨A, ha, hx⟩ := full (x,i)
    have hk : A ∈ keep i := mem_filter.mpr ⟨ha, x, hx, hd⟩
    exact ⟨A.image Prod.fst, mem_image_of_mem _ hk, mem_image_of_mem Prod.fst hx⟩

end
end Sharp

#print axioms Sharp.project

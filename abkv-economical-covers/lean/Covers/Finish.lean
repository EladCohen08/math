import Covers.Mix
import Covers.Restrict

/-!
# Finishing a partial cover

Adjoin one singleton per remaining point, then replace every permitted
set by a positive edge containing it. Repeated edges incur no extra cost.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {δ ρ γ d : ℝ}

private lemma repair (F : Frame V k δ) (J : Family V) (ok : ∀ A ∈ J, Allowed F A) :
    ∃ L : Family V, (∀ A ∈ L, 0 < F.w A) ∧
      L.card ≤ J.card + (rest univ J).card ∧ ∀ x : V, ∃ A ∈ L, x ∈ A := by
  let K := J ∪ (rest univ J).image (fun x => ({x} : Finset V))
  have perm (A : Finset V) (ha : A ∈ K) : Allowed F A := by
    rcases mem_union.mp ha with hj | hs
    · exact ok A hj
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      obtain ⟨B, hw, hx⟩ := F.exists_edge x
      exact ⟨B, hw, singleton_subset_iff.mpr hx⟩
  have full (x : V) : ∃ A ∈ K, x ∈ A := by
    by_cases h : x ∈ J.biUnion id
    · obtain ⟨A, ha, hx⟩ := mem_biUnion.mp h
      exact ⟨A, mem_union_left _ ha, hx⟩
    · have hs : x ∈ rest univ J := mem_sdiff.mpr ⟨mem_univ _, h⟩
      exact ⟨{x}, mem_union_right _ (mem_image_of_mem _ hs), mem_singleton_self x⟩
  let lift (A : Finset V) := if ha : A ∈ K then Classical.choose (perm A ha) else ∅
  have spec (A : Finset V) (ha : A ∈ K) : 0 < F.w (lift A) ∧ A ⊆ lift A := by
    simp only [lift, dite_eq_left ha]
    exact Classical.choose_spec (perm A ha)
  refine ⟨K.image lift, ?_, ?_, ?_⟩
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
    exact (spec A ha).1
  · exact card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  · intro x
    obtain ⟨A, ha, hx⟩ := full x
    exact ⟨lift A, mem_image_of_mem _ ha, (spec A ha).2 hx⟩

theorem finish (F : Frame V k δ) (s : State F ρ γ d) :
    ∃ J : Family V, (∀ A ∈ J, 0 < F.w A) ∧
      (J.card : ℝ) ≤ d + Fintype.card V * ρ ∧ ∀ x : V, ∃ A ∈ J, x ∈ A := by
  let T := fun i => rest univ (s.J i)
  have budget : avg s.P (fun i => ((s.J i).card : ℝ) + (T i).card) ≤
      d + Fintype.card V * ρ := by
    rw [mean_add, mean_card s.P T s.valid.1]
    exact add_le_add_left s.cost _
  obtain ⟨i, hi⟩ := pick s.P (fun i => ((s.J i).card : ℝ) + (T i).card)
  obtain ⟨J, hj, bound, full⟩ := repair F (s.J i) (s.ok i)
  refine ⟨J, hj, ?_, full⟩
  exact le_trans (by exact_mod_cast bound) (hi.trans budget)

theorem trivial_cover (F : Frame V k δ) :
    ∃ J : Family V, (∀ A ∈ J, 0 < F.w A) ∧
      J.card ≤ Fintype.card V ∧ ∀ x : V, ∃ A ∈ J, x ∈ A := by
  simpa [rest] using repair F ∅ (by simp)

end
end Sharp

#print axioms Sharp.finish
#print axioms Sharp.trivial_cover

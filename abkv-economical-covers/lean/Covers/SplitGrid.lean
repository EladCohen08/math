import Covers.Grid
import Covers.Base

/-! # Dualizing a linear system after splitting each block into equal halves -/

namespace Sharp
open Cover Finset

/-- Split block i into A i and its complement in H i. In the dual,
each point contributes one edge. Covering the vertices labelled true
forces the selected points to meet every A i. -/
theorem split_grid {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {D k : ℕ} {H : I → Finset X} (h : Cover.Linear H k (2*D))
    (A : I → Finset X) (sub : ∀ i, A i ⊆ H i) (size : ∀ i, (A i).card = D) :
    ∃ G : X → Finset (I × Bool), Cover.Linear G D k ∧
      ∀ J, Cover.Covers G J → ∀ i, ¬Disjoint J (A i) := by
  let tag (x : X) (i : I) := (i, decide (x ∈ A i))
  let G (x : X) := (inc H x).image (tag x)
  have mem (x : X) (i : I) (b : Bool) :
      (i,b) ∈ G x ↔ x ∈ H i ∧ decide (x ∈ A i) = b := by
    simp [G, tag, inc]
  have left (i : I) : inc G (i,true) = A i := by
    ext x
    simp only [inc, mem_filter, mem_univ, true_and, mem, decide_eq_true_eq]
    exact and_iff_right_of_imp (fun hx => sub i hx)
  have right (i : I) : inc G (i,false) = H i \ A i := by
    ext x
    simp [inc, mem]
  refine ⟨G, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    have inj : Function.Injective (tag x) := fun _ _ he => congrArg Prod.fst he
    exact (card_image_of_injective _ inj).trans (h.deg x)
  · rintro ⟨i, _ | _⟩
    · rw [right, card_sdiff_of_subset (sub i), h.size, size]
      omega
    · rw [left, size]
  · rintro ⟨i, b⟩ ⟨j, c⟩ hne x y hix hjx hiy hjy
    obtain ⟨hxi, hb⟩ := (mem x i b).mp hix
    obtain ⟨hxj, hc⟩ := (mem x j c).mp hjx
    by_contra hxy
    have hij := h.unique hxy hxi ((mem y i b).mp hiy).1 hxj ((mem y j c).mp hjy).1
    subst j
    exact hne (congrArg (Prod.mk i) (hb.symm.trans hc))
  · intro J cover i disj
    obtain ⟨x, hx, hit⟩ := cover (i,true)
    have hi : x ∈ inc G (i,true) := mem_filter.mpr ⟨mem_univ _, hit⟩
    rw [left] at hi
    exact disjoint_left.mp disj hx hi

end Sharp

#print axioms Sharp.split_grid

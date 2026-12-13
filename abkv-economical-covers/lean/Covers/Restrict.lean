import Covers.Base

/-!
# Restricting a frame to a smaller rank

Each positive edge distributes its weight equally to all subedges of
the target rank. Normalize by the number of subedges through one vertex.
This preserves each degree and cannot increase any pair weight.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} {δ : ℝ}

lemma Frame.exists_edge (F : Frame V k δ) (x : V) :
    ∃ B, 0 < F.w B ∧ x ∈ B := by
  by_contra h
  have hz : deg F.w x = 0 := by
    apply sum_eq_zero
    intro B _
    by_cases hx : x ∈ B
    · have hw : F.w B = 0 := le_antisymm (not_lt.mp fun hB => h ⟨B, hB, hx⟩) (F.pos B)
      simp [hw]
    · simp [hx]
  exact one_ne_zero ((F.reg x).symm.trans hz)

omit [Fintype V] in
private lemma count_through (B : Finset V) {x : V} (hx : x ∈ B) (hr : 1 ≤ r) :
    ((powersetCard r B).filter (fun A => x ∈ A)).card =
      (B.card - 1).choose (r - 1) := by
  calc
    _ = (powersetCard (r - 1) (B.erase x)).card := by
      apply card_bij (fun A _ => A.erase x)
      · intro A hA
        obtain ⟨hm, hxa⟩ := mem_filter.mp hA
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hm
        exact mem_powersetCard.mpr
          ⟨erase_subset_erase x hs, by rw [card_erase_of_mem hxa, hc]⟩
      · intro A hA A' hA' heq
        simpa only [insert_erase (mem_filter.mp hA).2,
          insert_erase (mem_filter.mp hA').2] using congrArg (insert x) heq
      · intro A hA
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
        have hnot : x ∉ A := fun h => notMem_erase x B (hs h)
        refine ⟨insert x A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩,
          mem_insert_self _ _⟩, erase_insert hnot⟩
        · exact insert_subset_iff.mpr ⟨hx, hs.trans (erase_subset _ _)⟩
        · rw [card_insert_of_notMem hnot, hc, Nat.sub_add_cancel hr]
    _ = _ := by rw [card_powersetCard, card_erase_of_mem hx]

/-- Any smaller positive rank has a frame supported on subsets of the
original positive edges, with the same bound on pair weights. -/
theorem restrict_frame (F : Frame V k δ) (hr : 1 ≤ r) (hk : r ≤ k) :
    ∃ G : Frame V r δ, ∀ A, 0 < G.w A → ∃ B, 0 < F.w B ∧ A ⊆ B := by
  let d : ℝ := (k - 1).choose (r - 1)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hk 1))
  let c (B A : Finset V) : ℝ :=
    if A ∈ powersetCard r B then F.w B / d else 0
  let w : Weight V := fun A => ∑ B, c B A
  have cp (B A : Finset V) : 0 ≤ c B A := by
    unfold c
    split
    · exact div_nonneg (F.pos B) hd.le
    · exact le_rfl
  have wp (A : Finset V) : 0 ≤ w A := sum_nonneg fun B _ => cp B A
  have supp (A : Finset V) (ha : 0 < w A) :
      ∃ B, 0 < F.w B ∧ A ∈ powersetCard r B := by
    by_contra h
    refine ha.ne' (sum_eq_zero fun B _ => ?_)
    by_cases hm : A ∈ powersetCard r B
    · have hw : F.w B = 0 := le_antisymm (not_lt.mp fun hB => h ⟨B, hB, hm⟩) (F.pos B)
      simp [c, hw]
    · simp only [c, ite_eq_right hm]
  have point (B : Finset V) (x : V) :
      deg (c B) x = F.w B * flag (x ∈ B) := by
    rcases (F.pos B).eq_or_lt with hw | hw
    · simp [deg, c, ← hw]
    by_cases hx : x ∈ B
    · calc
        _ = ∑ A ∈ (powersetCard r B).filter (fun A => x ∈ A), F.w B / d := by
          rw [deg, sum_filter, ← Fintype.sum_ite_mem (powersetCard r B)
            (fun A => if x ∈ A then F.w B / d else 0)]
          apply sum_congr rfl
          intro A _
          by_cases hxa : x ∈ A <;> simp [c, hxa]
        _ = _ := by
          rw [sum_const, count_through B hx hr, F.rank B hw, nsmul_eq_mul]
          rw [mul_comm, div_mul_cancel₀ _ hd.ne', yes hx, mul_one]
    · rw [no hx, mul_zero, deg]
      apply sum_eq_zero
      intro A _
      by_cases hm : A ∈ powersetCard r B
      · have hxa : x ∉ A := fun h => hx ((mem_powersetCard.mp hm).1 h)
        simp [hxa]
      · simp only [c, ite_eq_right hm, zero_mul]
  have both (B : Finset V) (x y : V) :
      pair (c B) x y ≤ F.w B * flag (x ∈ B ∧ y ∈ B) := by
    by_cases hy : y ∈ B
    · simp only [hy, and_true, ← point]
      apply sum_le_sum
      intro A _
      apply mul_le_mul_of_nonneg_left _ (cp B A)
      by_cases hx : x ∈ A <;> by_cases hy' : y ∈ A <;> simp [hx, hy']
    · have he : pair (c B) x y = 0 := by
        apply sum_eq_zero
        intro A _
        by_cases hm : A ∈ powersetCard r B
        · have hya : y ∉ A := fun h => hy ((mem_powersetCard.mp hm).1 h)
          simp [hya]
        · simp only [c, ite_eq_right hm, zero_mul]
      simp [he, hy]
  have reg (x : V) : deg w x = 1 := by
    rw [← F.reg x]
    simp only [deg, w, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun B _ => point B x
  have low (x y : V) (hxy : x ≠ y) : pair w x y ≤ δ := by
    refine le_trans ?_ (F.low x y hxy)
    simp only [pair, w, sum_mul]
    rw [sum_comm]
    exact sum_le_sum fun B _ => both B x y
  have rank (A : Finset V) (ha : 0 < w A) : A.card = r := by
    obtain ⟨_, _, hm⟩ := supp A ha
    exact (mem_powersetCard.mp hm).2
  refine ⟨⟨w, wp, rank, reg, low⟩, ?_⟩
  intro A ha
  obtain ⟨B, hw, hm⟩ := supp A ha
  exact ⟨B, hw, (mem_powersetCard.mp hm).1⟩

end
end Sharp

#print axioms Sharp.Frame.exists_edge
#print axioms Sharp.restrict_frame

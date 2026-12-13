import Covers.Core
import Covers.Windows

/-!
# Covering vertices with large incident traces

Replace each trace of size greater than r by its cyclic windows of length r.
Each incident large trace contributes exactly r to the new degree. Linearity
of the original hypergraph ensures that at most one trace contributes to any
pair, and that windows from different traces cannot coincide.
-/

namespace Cover

open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
    {H : E → Finset V} {D k r : ℕ} {C : ℝ}

private lemma trace_windows (s : Finset V) (hr : 0 < r) :
    ∃ W : Finset (Finset V), (∀ u ∈ W, u ⊆ s ∧ u.card = r) ∧
      ∀ x, (W.filter fun u => x ∈ u).card = if x ∈ s ∧ r < s.card then r else 0 := by
  by_cases hs : r < s.card
  · obtain ⟨W, hu, hx⟩ := windows s hr hs
    refine ⟨W, hu, fun x => ?_⟩
    by_cases h : x ∈ s
    · simpa [h, hs] using hx x h
    have hz : (W.filter fun u => x ∈ u) = ∅ :=
      filter_eq_empty_iff.mpr fun u hmem hxu => h ((hu u hmem).1 hxu)
    simp [hz, h]
  · exact ⟨∅, by simp, by simp [hs]⟩

/-- Project a partial cover by windows back to original edges. The resulting
family covers each vertex whose incident traces all have size greater than r. -/
theorem trace_cover (h : Linear H D k) (hr : 2 ≤ r) (input : PartialCover V E r (D*r) C)
    (T : Finset V) : ∃ J : Finset E, (J.card : ℝ) ≤ C*T.card/r ∧
      ∀ x ∈ T, (∀ e, x ∈ H e → r < (H e ∩ T).card) → ∃ e ∈ J, x ∈ H e := by
  choose W hu hx using fun e => trace_windows (H e ∩ T) (r := r) (by omega)
  have orig (e : E) (u : Finset V) (hmem : u ∈ W e) : u ⊆ H e :=
    (hu e u hmem).1.trans inter_subset_left
  have size (e : E) (u : Finset V) (hmem : u ∈ W e) : u ⊆ T ∧ u.card = r :=
    ⟨(hu e u hmem).1.trans inter_subset_right, (hu e u hmem).2⟩
  have unique (e f : E) (u : Finset V) (he : u ∈ W e) (hf : u ∈ W f) : e = f := by
    have hcard : 1 < u.card := by rw [(size e u he).2]; exact hr
    obtain ⟨x, hx', y, hy', ne⟩ := one_lt_card.mp hcard
    exact h.unique ne (orig e u he hx') (orig e u he hy') (orig f u hf hx') (orig f u hf hy')
  have degree (x : V) : deg W x =
      ((inc H x).filter fun e => x ∈ T ∧ r < (H e ∩ T).card).card * r := by
    unfold deg inc
    rw [filter_filter, ← sum_const_nat (f := fun _ => r) (fun _ _ => rfl), sum_filter]
    apply sum_congr rfl
    intro e _
    simp only [hx, mem_inter, and_assoc]
  have bounded (x : V) (_ : x ∈ T) : deg W x ≤ D * r := by
    rw [degree, ← h.deg x]
    exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have codeg (x : V) (_ : x ∈ T) (y : V) (_ : y ∈ T) (ne : x ≠ y) : pair W x y ≤ r := by
    let S := univ.filter fun e => x ∈ H e ∧ y ∈ H e
    have hs : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro e he f hf
      obtain ⟨_, hex, hey⟩ := mem_filter.mp he
      obtain ⟨_, hfx, hfy⟩ := mem_filter.mp hf
      exact h.unique ne hex hey hfx hfy
    calc
      pair W x y ≤ ∑ _e ∈ S, r := by
        unfold S pair
        rw [sum_filter]
        apply sum_le_sum
        intro e _
        by_cases he : x ∈ H e ∧ y ∈ H e
        · rw [ite_eq_left he]
          have sub : (W e).filter (fun u => x ∈ u ∧ y ∈ u) ⊆
              (W e).filter (fun u => x ∈ u) := by
            intro u hu'
            exact mem_filter.mpr ⟨(mem_filter.mp hu').1, (mem_filter.mp hu').2.1⟩
          apply (card_le_card sub).trans
          rw [hx]
          split <;> simp
        · rw [ite_eq_right he]
          have hz : (W e).filter (fun u => x ∈ u ∧ y ∈ u) = ∅ :=
            filter_eq_empty_iff.mpr fun u hm hxy =>
              he ⟨orig e u hm hxy.1, orig e u hm hxy.2⟩
          simp [hz]
      _ = S.card * r := sum_const_nat (fun _ _ => rfl)
      _ ≤ r := (Nat.mul_le_mul_right r hs).trans_eq (one_mul r)
  obtain ⟨J, hJ, cost, cover⟩ := input T W size bounded codeg unique
  refine ⟨J.image Prod.fst, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast card_image_le) cost
  intro x hT good
  have full : deg W x = D * r := by
    rw [degree, filter_eq_self.mpr, h.deg]
    exact fun e he => ⟨hT, good e (mem_filter.mp he).2⟩
  obtain ⟨p, hp, hxp⟩ := cover x hT full
  exact ⟨p.1, mem_image_of_mem _ hp, orig p.1 p.2 (hJ p hp) hxp⟩

#print axioms trace_cover

end Cover

import Covers.Base
import Covers.Core

/-!
# From weighted systems to batched partial covers

The vertices of the weighted system are the elements of T. Since every
edge lies in T, changing to this subtype loses no information. The batches
are disjoint, so summing the weights recovers the incidence counts.
-/
namespace Sharp
open Finset

/-- Normalize by D r, solve the weighted problem, and restore the batch
label of each selected edge. No finiteness assumption on V is needed. -/
theorem partial_of_weighted {V E : Type} [DecidableEq V] [Fintype E] {D r : ℕ}
    (hd : 2 ≤ D) (hr : 2 ≤ r)
    (cover : ∀ (X : Type) [Fintype X] [DecidableEq X] (w : Weight X),
      (∀ A, 0 ≤ w A) → (∀ A, 0 < w A → A.card = r) → (∀ x, deg w x ≤ 1) →
      (∀ x y, x ≠ y → pair w x y ≤ 1/(D : ℝ)) →
      ∃ J : Family X, (∀ A ∈ J, 0 < w A) ∧ (J.card : ℝ) ≤ 100*Fintype.card X/r ∧
        ∀ x, deg w x = 1 → ∃ A ∈ J, x ∈ A) :
    Cover.PartialCover V E r (D*r) 100 := by
  classical
  intro T W shape hdeg hpair uniq
  let enc : Finset V → Finset ↥T := Finset.subtype (· ∈ T)
  let U := univ.biUnion W
  let w : Weight ↥T := fun A => if A ∈ U.image enc then 1/((D*r : ℕ) : ℝ) else 0
  have hD : 0 < D := by omega
  have hr' : 0 < r := by omega
  have hd' : 0 < ((D*r : ℕ) : ℝ) := by positivity
  have recover (A : Finset V) (hA : A ∈ U) :
      (enc A).map (Function.Embedding.subtype (· ∈ T)) = A := by
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hA
    exact subtype_map_of_mem (fun _ h => (shape e A he).1 h)
  have inj : Set.InjOn enc ↑U := by
    intro A hA B hB hab
    calc
      A = (enc A).map (Function.Embedding.subtype (· ∈ T)) := (recover A hA).symm
      _ = B := by rw [hab, recover B hB]
  have disj : (↑(univ : Finset E) : Set E).PairwiseDisjoint W := by
    intro e _ f _ hef
    exact disjoint_left.mpr fun A he hf => hef (uniq e f A he hf)
  have pos (A) : 0 ≤ w A := by unfold w; split <;> positivity
  have source (A) (h : 0 < w A) : ∃ B ∈ U, enc B = A := by
    apply mem_image.mp
    by_contra ha
    simp only [w, ite_eq_right ha, lt_self_iff_false] at h
  have rank (A) (h : 0 < w A) : A.card = r := by
    obtain ⟨B, hB, rfl⟩ := source A h
    have hc := congrArg Finset.card (recover B hB)
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hB
    simpa [(shape e B he).2] using hc
  -- A single counting identity deals with both one and two vertices.
  have load (P : Finset ↥T → Prop) (Q : Finset V → Prop) [DecidablePred Q]
      (h : ∀ B, P (enc B) ↔ Q B) :
      (∑ A, w A * flag (P A)) =
      ((∑ e, ((W e).filter Q).card : ℕ) : ℝ) / ((D*r : ℕ) : ℝ) := by
    simp only [w, ite_mul, zero_mul]
    rw [Fintype.sum_ite_mem, sum_image inj, sum_biUnion disj]
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro B _
    by_cases hb : Q B <;> simp [h, hb]
  have degree (x : ↥T) : deg w x = (Cover.deg W x : ℝ) / ((D*r : ℕ) : ℝ) :=
    load (fun A => x ∈ A) (fun B => x.val ∈ B) (fun _ => mem_subtype)
  have reg (x : ↥T) : deg w x ≤ 1 := by
    rw [degree, div_le_iff₀ hd', one_mul]
    exact_mod_cast hdeg x x.property
  have low (x y : ↥T) (hne : x ≠ y) : pair w x y ≤ 1/(D : ℝ) := by
    have hp : pair w x y = (Cover.pair W x y : ℝ) / ((D*r : ℕ) : ℝ) :=
      load (fun A => x ∈ A ∧ y ∈ A) (fun B => x.val ∈ B ∧ y.val ∈ B)
        (fun _ => and_congr mem_subtype mem_subtype)
    have le : (Cover.pair W x y : ℝ) ≤ r := by
      exact_mod_cast hpair x x.property y y.property (fun h => hne (Subtype.ext h))
    rw [hp]
    refine (div_le_div_of_nonneg_right le hd'.le).trans_eq ?_
    rw [Nat.cast_mul]
    field_simp
  obtain ⟨J, supp, size, full⟩ := cover ↥T w pos rank reg low
  have pre (A : ↥J) : ∃ p : E × Finset V, p.2 ∈ W p.1 ∧ enc p.2 = A.val := by
    obtain ⟨B, hB, eq⟩ := source _ (supp _ A.property)
    obtain ⟨e, _, he⟩ := mem_biUnion.mp hB
    exact ⟨(e, B), he, eq⟩
  choose back ok eq using pre
  refine ⟨J.attach.image back, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨A, _, rfl⟩ := mem_image.mp hp
    exact ok A
  · have bound : (J.attach.image back).card ≤ J.card :=
      card_image_le.trans_eq card_attach
    exact (Nat.cast_le.mpr bound).trans (by simpa using size)
  · intro x hx he
    have hfull : deg w ⟨x,hx⟩ = 1 := by
      rw [degree, he, div_self hd'.ne']
    obtain ⟨A, hA, hxA⟩ := full _ hfull
    let a : ↥J := ⟨A,hA⟩
    refine ⟨back a, mem_image.mpr ⟨a, mem_attach _ _, rfl⟩, ?_⟩
    have hm : (⟨x,hx⟩ : ↥T) ∈ enc (back a).2 := by rw [eq]; exact hxA
    exact mem_subtype.mp hm

end Sharp

#print axioms Sharp.partial_of_weighted

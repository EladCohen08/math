import Parity.Rank
/-! # Selecting equations or observations by a common rank argument -/
namespace Parity
open Submodule Finset
variable {ι : Type} {k s : ℕ} {A B : Set (V ι)}

/-- From a family of feature vectors keep a subset preserving the answer
to every question "does this linear form vanish on the family?". -/
theorem select_features {α E : Type} [AddCommGroup E] [Module F E] [Module.Finite F E]
    (v : α → E) (U : Set α) :
    ∃ T : Finset α, ↑T ⊆ U ∧ T.card ≤ Module.finrank F E ∧
    ∀ L : E →ₗ[F] F, (∃ a ∈ U, L (v a) ≠ 0) ↔ ∃ a ∈ T, L (v a) ≠ 0 := by
  classical
  obtain ⟨t,sub,sz,sp,_⟩ := exists_finset_span_eq_linearIndepOn F (v '' U)
  have pick (z : t) : ∃ a ∈ U, v a = z.val := sub z.property
  choose g hmem heq using pick
  let T := univ.image g
  have incl : (↑T : Set α) ⊆ U := by
    intro a h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact hmem z
  refine ⟨T,incl,?_,fun L => ⟨?_,?_⟩⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe,sz]
    exact Submodule.finrank_le _
  · rintro ⟨a,ha,hne⟩
    by_contra! h
    have hv : span F (v '' U) ≤ LinearMap.ker L := by
      rw [← sp,span_le]
      intro z hz
      let j : t := ⟨z,hz⟩
      change L z = 0
      exact (congrArg L (heq j)).symm.trans (h _ (mem_image_of_mem g (mem_univ j)))
    exact hne (hv (subset_span ⟨a,ha,rfl⟩))
  · rintro ⟨a,ha,hh⟩
    exact ⟨a,incl ha,hh⟩

theorem closed_of_cover (h : Cover k s Aᶜ) : ParityClosed k A := by
  classical
  obtain ⟨_,_,P,_,eq⟩ := h
  intro x hx
  by_contra hn
  obtain ⟨j,hj⟩ := (eq x).mp hn
  obtain ⟨y,hy,hit⟩ := hx (P j) hj
  exact (eq y).mpr ⟨j,hit⟩ hy

noncomputable def evaluation (ι : Type) [Fintype ι] (k : ℕ) (x : V ι) : low ι k →ₗ[F] F :=
  (LinearMap.proj x).comp (low ι k).subtype

theorem cover_upper [Fintype ι] (ha : ParityClosed k A) :
    Cover k (∑ i ∈ range (k+1), (Fintype.card ι).choose i) Aᶜ := by
  classical
  let U := {P : Flat ι k | ∀ y ∈ A, ¬ P.hit y}
  let v : Flat ι k → low ι k := fun P => ⟨P.indicator,P.indicator_mem⟩
  obtain ⟨T,incl,size,h⟩ := select_features v U
  refine ⟨T,inferInstance,Subtype.val,?_,fun x => ?_⟩
  · rw [Fintype.card_coe]
    exact size.trans (rank_low ι k)
  · constructor
    · intro hx
      have neg : ¬ (∀ P : Flat ι k, P.hit x → ∃ y ∈ A, P.hit y) :=
        fun he => hx (ha x he)
      push Not at neg
      obtain ⟨P,hit,avoid⟩ := neg
      obtain ⟨Q,hQ,good⟩ := (h (evaluation ι k x)).mp
        ⟨P,avoid,(P.indicator_ne_zero x).mpr hit⟩
      exact ⟨⟨Q,hQ⟩,(Q.indicator_ne_zero x).mp good⟩
    · rintro ⟨P,hp⟩ hx
      exact incl P.property x hx hp

theorem parityClosed_iff [Fintype ι] : ParityClosed k A ↔ ∃ s, Circuit k s A :=
  ⟨fun h => ⟨_,circuit_iff_cover.mpr (cover_upper h)⟩,
    fun ⟨_,h⟩ => closed_of_cover (Cover.of_circuit h)⟩

/-- Sample compression, preserving all simultaneous answers to k parity queries,
even for a training sample which is not itself closed. -/
theorem compress_sample [Fintype ι] (k : ℕ) (S : Set (V ι)) :
    ∃ T : Finset (V ι), ↑T ⊆ S ∧
      T.card ≤ ∑ j ∈ range (k+1), (Fintype.card ι).choose j ∧
      ∀ P : Flat ι k, (∃ x ∈ S, P.hit x) ↔ ∃ x ∈ T, P.hit x := by
  classical
  obtain ⟨T,incl,sz,h⟩ := select_features (evaluation ι k) S
  refine ⟨T,incl,?_,fun P => ?_⟩
  · rw [Module.finrank_linearMap,Module.finrank_self,mul_one] at sz
    exact sz.trans (rank_low ι k)
  · let f : low ι k := ⟨P.indicator,P.indicator_mem⟩
    let L : (low ι k →ₗ[F] F) →ₗ[F] F := { toFun := fun g => g f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have e (x : V ι) : L (evaluation ι k x) ≠ 0 ↔ P.hit x := P.indicator_ne_zero x
    simpa only [e] using h L

end Parity
#print axioms Parity.cover_upper
#print axioms Parity.parityClosed_iff
#print axioms Parity.compress_sample

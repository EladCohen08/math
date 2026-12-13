import Parity.Compression

/-!
# A joint bound for clauses and examples
Selecting independent rows of the incidence matrix compresses clauses.
Selecting independent columns in their annihilator compresses positive data.
Neither step needs the other side to be chosen optimally.
-/
namespace Parity
open Submodule Finset Module
variable {ι : Type} [Fintype ι] {k s : ℕ} {A : Set (V ι)}

/-- Keeping this sample preserves the result of every width-k parity query. -/
def Faithful (k : ℕ) (A : Set (V ι)) (T : Finset (V ι)) : Prop :=
  ↑T ⊆ A ∧ ∀ P : Flat ι k, (∃ x ∈ A, P.hit x) ↔ ∃ x ∈ T, P.hit x

/-- The two sizes share one budget. The selected clauses are original clauses.
Every parity query on the original examples is preserved exactly. -/
theorem joint_selection {J : Type} (p : J → Flat ι k)
    (ha : ∀ x, x ∈ A ↔ ∀ j, ¬ (p j).hit x) :
    ∃ (R : Finset J) (T : Finset (V ι)),
      (∀ x, x ∈ A ↔ ∀ j ∈ R, ¬ (p j).hit x) ∧ Faithful k A T ∧
      R.card + T.card ≤ ∑ i ∈ range (k+1), (Fintype.card ι).choose i := by
  classical
  let W : Submodule F (low ι k) := ⨅ x : A, LinearMap.ker (evaluation ι k x)
  have vanish (j : J) : (⟨(p j).indicator,(p j).indicator_mem⟩ : low ι k) ∈ W := by
    apply (Submodule.mem_iInf _).mpr
    intro x
    change (p j).indicator x = 0
    exact not_ne_iff.mp (fun ne => (ha x).mp x.property j (((p j).indicator_ne_zero x).mp ne))
  let row : J → W := fun j => ⟨_,vanish j⟩
  have ann (x : A) : evaluation ι k x ∈ W.dualAnnihilator := by
    rw [mem_dualAnnihilator]
    exact fun f hf => ((Submodule.mem_iInf _).mp hf x : f ∈ LinearMap.ker (evaluation ι k x))
  let col : A → W.dualAnnihilator := fun x => ⟨_,ann x⟩
  obtain ⟨R,_,nr,hR⟩ := select_features row Set.univ
  obtain ⟨U,_,nu,hU⟩ := select_features col Set.univ
  let T := U.image (fun a : A => a.val)
  refine ⟨R,T,fun x => ?_,⟨?_,fun P => ?_⟩,?_⟩
  · rw [ha x]
    have test := hR ((evaluation ι k x).comp W.subtype)
    have e (j : J) : ((evaluation ι k x).comp W.subtype) (row j) ≠ 0 ↔
        (p j).hit x := (p j).indicator_ne_zero x
    simpa only [e, Set.mem_univ,true_and, not_exists,not_and] using not_congr test
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact a.property
  · let f : low ι k := ⟨P.indicator,P.indicator_mem⟩
    let L : W.dualAnnihilator →ₗ[F] F :=
      { toFun := fun g => g.val f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have e (x : A) : L (col x) ≠ 0 ↔ P.hit x := P.indicator_ne_zero x
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨a,hu,hp'⟩ := (hU L).mp ⟨⟨x,hx⟩,Set.mem_univ _,(e _).mpr hp⟩
      exact ⟨a,mem_image_of_mem (fun a : A => a.val) hu,(e a).mp hp'⟩
    · rintro ⟨x,hx,hp⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      exact ⟨a,a.property,hp⟩
  · apply (Nat.add_le_add nr ((card_image_le (f := fun a : A => a.val)).trans nu)).trans
    rw [Subspace.finrank_add_finrank_dualAnnihilator_eq]
    exact rank_low ι k

omit [Fintype ι] in
/-- Learning interpretation: for every other circuit, agreement with the
positive examples on T suffices to force acceptance on the entire set A. -/
theorem Faithful.transfer {T : Finset (V ι)} (ht : Faithful k A T)
    {D : Set (V ι)} (hd : Circuit k s D) (sub : ↑T ⊆ D) : A ⊆ D := by
  obtain ⟨J,inst,P,_,h⟩ := Cover.of_circuit hd
  intro x hx
  by_contra hn
  obtain ⟨j,hp⟩ := (h x).mp hn
  obtain ⟨y,hy,hq⟩ := (ht.2 (P j)).mp ⟨x,hx,hp⟩
  exact (h y).mpr ⟨j,hq⟩ (sub hy)

theorem joint_bound (ha : ParityClosed k A) :
    ∃ T : Finset (V ι), Faithful k A T ∧
      cost k A + T.card ≤ ∑ i ∈ range (k+1), (Fintype.card ι).choose i := by
  classical
  obtain ⟨J,inst,P,_,eq⟩ := cover_upper ha
  have spec (x : V ι) : x ∈ A ↔ ∀ j, ¬ (P j).hit x := by
    simpa only [Set.mem_compl_iff,not_not,not_exists] using not_congr (eq x)
  obtain ⟨R,T,e,h,b⟩ := joint_selection P spec
  have cov : Cover k R.card Aᶜ := by
    refine ⟨R,inferInstance,fun j => P j.val, by simp,fun x => ?_⟩
    simp only [Set.mem_compl_iff,e,not_forall,not_not,Subtype.exists,exists_prop]
  exact ⟨T,h,(Nat.add_le_add_right (Nat.sInf_le (s := {s | Cover k s Aᶜ}) cov) _).trans b⟩

end Parity
#print axioms Parity.joint_selection
#print axioms Parity.Faithful.transfer
#print axioms Parity.joint_bound

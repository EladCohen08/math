import Parity.Extrema
/-! # Matching the paper's geometric definition and testing binary codes -/
namespace Parity
open Module Submodule
variable {ι : Type} [Fintype ι] {A : Set (V ι)} {k n s : ℕ}

/-- Verbatim geometric definition, testing every translate of a subspace
of codimension exactly k through the given point. -/
def GeometricClosed (k : ℕ) (A : Set (V ι)) : Prop :=
  ∀ x, (∀ W : Submodule F (V ι), finrank F W + k = Fintype.card ι →
        ∃ y ∈ A, y - x ∈ W) → x ∈ A

lemma equations_for_subspace (W : Submodule F (V ι)) (h : finrank F W + k = Fintype.card ι) :
    ∃ L : V ι →ₗ[F] V (Fin k), ∀ x y, L x = L y ↔ x - y ∈ W := by
  have hd := W.finrank_quotient_add_finrank
  rw [show finrank F (V ι) = Fintype.card ι from finrank_pi _] at hd
  have sz : finrank F (V ι ⧸ W) = finrank F (V (Fin k)) := by
    rw [show finrank F (V (Fin k)) = k by simp [V]]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ sz
  exact ⟨e.toLinearMap.comp W.mkQ,fun _ _ => e.injective.eq_iff.trans (Submodule.Quotient.eq W)⟩

lemma geometric_iff (hk : k ≤ Fintype.card ι) :
    GeometricClosed k A ↔ ParityClosed k A := by
  constructor
  · intro ha x hx
    apply ha x
    intro W dim
    obtain ⟨L,hL⟩ := equations_for_subspace W dim
    obtain ⟨y,hy,eq⟩ := hx ⟨L,L x⟩ rfl
    exact ⟨y,hy,(hL y x).mp eq⟩
  · intro ha x hx
    apply ha x
    rintro ⟨L,w⟩ (eq : L x = w)
    have hd := L.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le (LinearMap.range L)
    rw [show finrank F (V ι) = Fintype.card ι from finrank_pi _] at hd
    rw [show finrank F (V (Fin k)) = k by simp [V]] at le
    obtain ⟨g,hg⟩ := exists_linearIndependent_of_le_finrank
      (show Fintype.card ι - k ≤ finrank F (LinearMap.ker L) by omega)
    let W := (span F (Set.range g)).map (LinearMap.ker L).subtype
    have hw : finrank F W + k = Fintype.card ι := by
      rw [show finrank F W = _ from finrank_map_subtype_eq _ _,
          finrank_span_eq_card hg,Fintype.card_fin]
      omega
    obtain ⟨y,hy,mem⟩ := hx W hw
    have hyx : y - x ∈ LinearMap.ker L := map_subtype_le _ _ mem
    exact ⟨y,hy,(LinearMap.sub_mem_ker_iff.mp hyx).trans eq⟩

theorem geometric_circuit (hk : k ≤ Fintype.card ι) :
    GeometricClosed k A ↔ ∃ s, Circuit k s A :=
  (geometric_iff hk).trans parityClosed_iff

/-- Every accepted point of a circuit with s clauses lies in an accepted
affine subspace of codimension at most s, regardless of parity width. -/
theorem through_point (h : Cover k s Aᶜ) {x : V ι} (hx : x ∈ A) :
    ∃ W : Submodule F (V ι), Fintype.card ι ≤ finrank F W + s ∧
      ∀ y, y - x ∈ W → y ∈ A := by
  classical
  obtain ⟨J,inst,P,le,eq⟩ := h
  have pick (j : J) : ∃ i, (P j).L x i ≠ (P j).w i := by
    by_contra! hn
    exact (eq x).mpr ⟨j,funext hn⟩ hx
  choose i hi using pick
  let L : V ι →ₗ[F] V J := LinearMap.pi (fun j => (LinearMap.proj (i j)).comp (P j).L)
  refine ⟨LinearMap.ker L,?_,fun y hy => ?_⟩
  · have hd := L.finrank_range_add_finrank_ker
    have bound := Submodule.finrank_le (LinearMap.range L)
    rw [show finrank F (V ι) = Fintype.card ι from finrank_pi _] at hd
    rw [show finrank F (V J) = Fintype.card J from finrank_pi _] at bound
    omega
  · by_contra hn
    obtain ⟨j,hj⟩ := (eq y).mp hn
    exact hi j ((congrFun (LinearMap.sub_mem_ker_iff.mp hy) j).symm.trans
      (congrFun hj (i j)))

/-- An affine binary code is tested optimally by independent parity checks.
Even ORs of arbitrary width cannot reduce the number of clauses. -/
theorem affine_code (W : Submodule F (V ι)) (z : V ι) (hk : 1 ≤ k) :
    Circuit k s {x | x - z ∈ W} ↔ Fintype.card ι - finrank F W ≤ s := by
  classical
  rw [circuit_iff_cover]
  constructor
  · intro h
    obtain ⟨D,b,good⟩ := through_point h (x := z) (by simp)
    have le : D ≤ W := by
      intro v hv
      have hi : (v + z) - z ∈ W := good (v + z) (by simpa using hv)
      simpa using hi
    have hd := Submodule.finrank_mono le
    omega
  · intro bound
    let d := Fintype.card ι - finrank F W
    have hw : finrank F W ≤ Fintype.card ι := by simpa [V] using W.finrank_le
    obtain ⟨L,eq⟩ := equations_for_subspace W (k := d) (by unfold d; omega)
    let P (i : Fin d) : Flat ι k :=
      ⟨LinearMap.pi fun _ => (LinearMap.proj i).comp L, fun _ => L z i + 1⟩
    refine ⟨Fin d,inferInstance,P,by simpa only [Fintype.card_fin] using bound,fun x => ?_⟩
    have bit (a b : F) : a ≠ b ↔ a = b + 1 := by
      exact (by decide : ∀ u v : F, u ≠ v ↔ u = v + 1) a b
    change x - z ∉ W ↔ _
    rw [← eq x z]
    change L x ≠ L z ↔ _
    rw [Function.ne_iff]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,funext fun _ => (bit _ _).mp hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,(bit _ _).mpr (congrFun hi ⟨0,hk⟩)⟩

theorem singleton (n k s : ℕ) (hk : 1 ≤ k) :
    Circuit k s ({0} : Set (V (Fin n))) ↔ n ≤ s := by
  simpa using (affine_code (ι := Fin n) (s := s) ⊥ 0 hk)

theorem singleton_lower (n k : ℕ) (hk : 1 ≤ k) : n ≤ worst n k := by
  have ht : ParityClosed k ({0} : Set (V (Fin n))) :=
    parityClosed_iff.mpr ⟨n,(singleton n k n hk).mpr le_rfl⟩
  exact ((singleton n k _ hk).mp ((cost_iff ht).mp le_rfl)).trans (le_worst ht)

end Parity
#print axioms Parity.geometric_circuit
#print axioms Parity.through_point
#print axioms Parity.affine_code
#print axioms Parity.singleton_lower

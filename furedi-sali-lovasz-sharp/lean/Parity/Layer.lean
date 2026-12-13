import Parity.Learning
/-! # A nearly maximal shattered sample
Delete the first bit from the weight-k layer on n+1 coordinates. The missing
bit is recovered from parity and the known weight of the layer.
-/
namespace Parity
open Finset
noncomputable section
variable {n k : ℕ}

private def entry (s : Finset (Fin (n+1))) (i : Fin (n+1)) : F :=
  if i ∈ s then 1 else 0

private def point (s : Finset (Fin (n+1))) : X n := fun i => entry s i.succ

private def readBit : Fin (n+1) → X n →ₗ[F] F :=
  Fin.cases (∑ i : Fin n, LinearMap.proj i) (fun i => LinearMap.proj i)

private lemma total (s : Finset (Fin (n+1))) :
    entry s 0 + readBit 0 (point s) = (s.card : F) := by
  have eq : ∑ i, entry s i = (s.card : F) := by
    simp only [entry, sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  rw [Fin.sum_univ_succ] at eq
  change entry s 0 + (∑ i : Fin n, (LinearMap.proj i : X n →ₗ[F] F)) (point s) = _
  rw [LinearMap.sum_apply]
  exact eq

private lemma agree (s t : Finset (Fin (n+1))) (h : s.card = t.card)
    (i : Fin (n+1)) (eq : readBit i (point s) = readBit i (point t)) :
    entry s i = entry t i := by
  cases i using Fin.cases with
  | zero =>
    apply add_right_cancel (b := readBit 0 (point s))
    rw [total,h,eq,total]
  | succ j => exact eq

private lemma unique_point (s t : Finset (Fin (n+1))) (h : s.card = t.card)
    (e : ∀ i ∈ s, readBit i (point s) = readBit i (point t)) : s = t := by
  refine eq_of_subset_of_card_le ?_ h.ge
  intro i hi
  by_contra hn
  have eq := agree s t h i (e i hi)
  simp [entry,hi,hn] at eq

theorem layer_sample (n k : ℕ) :
    ∃ S : Finset (X n), S.card = (n+1).choose k ∧ Isolated k S := by
  classical
  let W := (univ : Finset (Fin (n+1))).powersetCard k
  have sz (s) (h : s ∈ W) : s.card = k := (mem_powersetCard.mp h).2
  refine ⟨W.image point,?_,?_⟩
  · have inj : Set.InjOn (point (n := n)) (↑W : Set (Finset (Fin (n+1)))) := by
      intro s hs t ht e
      exact unique_point s t ((sz s hs).trans (sz t ht).symm) (fun i _ => congrArg (readBit i) e)
    rw [card_image_of_injOn inj]
    simp [W]
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    let e : ↥s ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sz s hs])
    let L : X n →ₗ[F] V (Fin k) := LinearMap.pi fun i => readBit (e.symm i).val
    refine ⟨⟨L,L (point s)⟩,fun y hy => ⟨?_,fun h => h.symm ▸ rfl⟩⟩
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    intro h
    have eq : s = t := by
      refine unique_point s t ((sz s hs).trans (sz t ht).symm) ?_
      intro i hi
      have ev := congrFun (show L (point t) = L (point s) from h).symm (e ⟨i,hi⟩)
      simpa only [L,LinearMap.pi_apply,Equiv.symm_apply_apply] using ev
    exact congrArg point eq.symm

theorem vc_sandwich (n k : ℕ) :
    (n+1).choose k ≤ (concepts n k).vcDim ∧
    (concepts n k).vcDim ≤ ∑ i ∈ range (k+1), n.choose i := by
  obtain ⟨S,card,iso⟩ := layer_sample n k
  exact ⟨card ▸ (shatter_iff_isolated.mpr iso).card_le_vcDim,vc_upper n k⟩

theorem sharp_sample (n k : ℕ) :
    ∃ S : Finset (X n), S.card = (concepts n k).vcDim ∧
    ∀ T : Finset (X n), Faithful k (S : Set (X n)) T → T = S := by
  classical
  have ne : (concepts n k).shatterer.Nonempty :=
    ⟨∅,mem_shatterer.mpr (shatter_iff_isolated.mpr (by simp [Isolated]))⟩
  obtain ⟨S,hS,h⟩ := exists_max_image _ card ne
  have sh := mem_shatterer.mp hS
  refine ⟨S,le_antisymm sh.card_le_vcDim (Finset.sup_le h),fun T ht => ?_⟩
  exact Subset.antisymm (show T ⊆ S from fun _ h => ht.1 h)
    (ht.forced (shatter_iff_isolated.mp sh))

end
end Parity
#print axioms Parity.vc_sandwich
#print axioms Parity.sharp_sample

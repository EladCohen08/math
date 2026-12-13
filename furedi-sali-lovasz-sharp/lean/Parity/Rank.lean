import Parity.Syntax
/-! # Degree bound and exact compression on arbitrary samples
The indicator of a width k rejection belongs to the span of squarefree
monomials of degree at most k. We also allow the restriction to a sample.
-/
namespace Parity
open Finset Submodule
variable {ι : Type} [Fintype ι] {k : ℕ}

def monomial (s : Finset ι) (x : V ι) : F := ∏ i ∈ s, x i

noncomputable def smallSets (ι : Type) [Fintype ι] (k : ℕ) : Finset (Finset ι) := by
  classical
  exact (range (k+1)).biUnion (fun i => univ.powersetCard i)

lemma mem_smallSets {s : Finset ι} : s ∈ smallSets ι k ↔ s.card ≤ k := by
  classical
  simp only [smallSets,mem_biUnion,mem_range,mem_powersetCard,subset_univ,true_and]
  exact ⟨fun ⟨i,hi,e⟩ => by omega,fun h => ⟨s.card,by omega,rfl⟩⟩

lemma small_card (ι : Type) [Fintype ι] (k : ℕ) :
    (smallSets ι k).card ≤ ∑ i ∈ range (k+1), (Fintype.card ι).choose i := by
  classical
  unfold smallSets
  apply card_biUnion_le.trans
  simp only [card_powersetCard,card_univ,le_refl]

noncomputable def low (ι : Type) [Fintype ι] (k : ℕ) : Submodule F (V ι → F) :=
  span F (monomial '' (↑(smallSets ι k) : Set (Finset ι)))

lemma rank_low (ι : Type) [Fintype ι] (k : ℕ) :
    Module.finrank F (low ι k) ≤ ∑ i ∈ range (k+1), (Fintype.card ι).choose i := by
  classical
  refine (finrank_span_le_card _).trans ?_
  simpa only [Set.toFinset_image, Finset.toFinset_coe] using
    (card_image_le (f := @monomial ι) (s := smallSets ι k)).trans (small_card ι k)

lemma monomial_mem {s : Finset ι} (h : s.card ≤ k) : monomial s ∈ low ι k :=
  subset_span ⟨s,mem_smallSets.mpr h,rfl⟩

lemma one_mem_low : (1 : V ι → F) ∈ low ι k := by
  have h := monomial_mem (ι := ι) (s := ∅) (k := k) (by simp)
  rw [show monomial (∅ : Finset ι) = 1 by ext; simp [monomial]] at h
  exact h

private lemma times_bit (s : Finset ι) (hs : s.card ≤ k) (i : ι) :
    (fun x => x i * monomial s x) ∈ low ι (k+1) := by
  classical
  have eq : (fun x => x i * monomial s x) = monomial (insert i s) := by
    funext x
    unfold monomial
    by_cases hi : i ∈ s
    · rw [insert_eq_of_mem hi, ← mul_prod_erase s (fun j => x j) hi, ← mul_assoc,
        ← pow_two,ZMod.pow_card]
    · rw [prod_insert hi]
  rw [eq]
  exact monomial_mem ((card_insert_le i s).trans (by omega))

private lemma times_affine (L : V ι →ₗ[F] F) (c : F) (f : V ι → F)
    (hf : f ∈ low ι k) : (fun x => (c + L x) * f x) ∈ low ι (k+1) := by
  classical
  unfold low at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s,h,rfl⟩ := hg
    have hs := mem_smallSets.mp h
    obtain ⟨T,ht⟩ := linear_is_parity L
    have e : (fun x => (c + L x) * monomial s x) =
        c • monomial s + ∑ i ∈ T, (fun x => x i * monomial s x) := by
      funext x
      simp only [ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,add_mul,sum_mul]
    rw [e]
    exact add_mem (smul_mem _ _ (monomial_mem (by omega)))
      (sum_mem fun i _ => times_bit s hs i)
  | zero => simp only [Pi.zero_apply,mul_zero]; exact zero_mem _
  | add f g _ _ hf hg =>
    simpa only [Pi.add_apply, mul_add, ← Pi.add_def] using
      (add_mem hf hg : _ ∈ low ι (k+1))
  | smul a f _ hf =>
    have e : (fun x => (c + L x) * (a • f) x) = a • (fun x => (c + L x) * f x) := by
      funext x
      simp only [Pi.smul_apply,smul_eq_mul]; ring
    rw [e]
    exact smul_mem _ _ hf

def Flat.indicator (P : Flat ι k) (x : V ι) : F :=
  ∏ i, ((1 - P.w i) + P.L x i)

omit [Fintype ι] in
lemma Flat.indicator_ne_zero (P : Flat ι k) (x : V ι) :
    P.indicator x ≠ 0 ↔ P.hit x := by
  have h : ∀ a b : F, 1 - a + b ≠ 0 ↔ b = a := by decide
  simp only [Flat.indicator, prod_ne_zero_iff,mem_univ,forall_true_left,h,Flat.hit,funext_iff]

lemma Flat.indicator_mem (P : Flat ι k) : P.indicator ∈ low ι k := by
  classical
  suffices aux : ∀ s : Finset (Fin k),
      (fun x => ∏ i ∈ s, ((1 - P.w i) + P.L x i)) ∈ low ι s.card by
    unfold Flat.indicator
    simpa only [card_univ,Fintype.card_fin] using aux univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa [Pi.one_def] using (one_mem_low (ι := ι) (k := 0))
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi]
    exact times_affine ((LinearMap.proj i).comp P.L) _ _ ih

end Parity
#print axioms Parity.rank_low
#print axioms Parity.Flat.indicator_mem

import Covers.Base

/-!
# Avoiding a lightly occupied line

Removing up to half as many points as the sample size costs at most
a factor of four per point in the count of available samples.
-/

namespace Sharp
open Finset Real

private lemma choose_remove {D a : ℕ} (ha : 2*a ≤ D) :
    (2*D).choose D ≤ 4^a * (2*D-a).choose D := by
  induction a with
  | zero => simp
  | succ a ih =>
    let n := 2*D-(a+1)
    have hn : 2*D-a = n+1 := by unfold n; omega
    have hp : 0 < n+1-D := by unfold n; omega
    have hr : n+1 ≤ 4*(n+1-D) := by unfold n; omega
    have step : (n+1).choose D ≤ 4*n.choose D := by
      apply Nat.le_of_mul_le_mul_left _ hp
      calc
        _ = n.choose D * (n+1) := by rw [Nat.mul_comm, Nat.choose_mul_succ_eq]
        _ ≤ n.choose D * (4*(n+1-D)) := Nat.mul_le_mul_left _ hr
        _ = _ := by ring
    specialize ih (by omega)
    rw [hn] at ih
    rw [pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ step)

theorem avoid {X : Type} [DecidableEq X] (s J : Finset X) {D a : ℕ}
    (hs : s.card = 2*D) (ha : 2*a ≤ D) (light : (s ∩ J).card ≤ a) :
    let B := s.powersetCard D
    ((B.filter (fun u => ¬Disjoint J u)).card : ℝ) ≤ (B.card : ℝ)*(1-(1/4:ℝ)^a) := by
  intro B
  let good := B.filter (fun u => Disjoint J u)
  have sub : (s \ J).powersetCard D ⊆ good := by
    intro u hu
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hu
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub.trans sdiff_subset, hcard⟩,
      disjoint_left.mpr fun _ hj hx => (mem_sdiff.mp (hsub hx)).2 hj⟩
  have hcount : B.card ≤ 4^a * good.card := by
    have hsize : 2*D-a ≤ (s \ J).card := by
      have := card_sdiff_add_card_inter s J
      omega
    calc
      _ = (2*D).choose D := by rw [show B = s.powersetCard D from rfl,
        card_powersetCard, hs]
      _ ≤ 4^a * (2*D-a).choose D := choose_remove ha
      _ ≤ 4^a * (s \ J).card.choose D := Nat.mul_le_mul_left _ (Nat.choose_le_choose D hsize)
      _ ≤ _ := by rw [← card_powersetCard]; exact Nat.mul_le_mul_left _ (card_le_card sub)
  have hgood : (B.card : ℝ)*(1/4:ℝ)^a ≤ good.card := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hcount
  have hsplit : (good.card : ℝ) + (B.filter (fun u => ¬Disjoint J u)).card = B.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := B) (fun u => Disjoint J u)
  linarith only [hgood, hsplit]

end Sharp

#print axioms Sharp.avoid

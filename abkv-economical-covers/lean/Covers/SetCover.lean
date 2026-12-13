import Covers.Pack
import Covers.Trim

/-! # Fractional set cover at arbitrary ranks and without regularity

The cost depends on the fractional mass through pairs. There is no
restriction on how many points two sets may have in common.
-/
namespace Sharp
open Finset Real
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {D r : ℕ}

private theorem exact_cover_cost (hd : 2 ≤ D) (hr : 2 ≤ r) (lo : 4*(r:ℝ) ≤ log D)
    (w : Weight V) (pos : ∀ A, 0 ≤ w A) (reg : ∀ x, deg w x = 1)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ)) (z : ℝ) (hz : 0 ≤ z) :
    ∃ J : Family V, (∀ A ∈ J, 0 < w A) ∧ (∀ x, ∃ A ∈ J, x ∈ A) ∧
      (J.card:ℝ) ≤ (z+1000) * (∑ A, w A) + 200 / r * (Fintype.card V * exp (-z)) := by
  have wp : 0 ≤ ∑ A, w A := sum_nonneg fun A _ => pos A
  rcases mass_or_small hd w pos reg low with small | mass
  · have ex (x : V) : ∃ A, 0 < w A ∧ x ∈ A := by
      by_contra! h
      have zero : deg w x = 0 := by
        apply sum_eq_zero
        intro A _
        rcases (pos A).eq_or_lt with e|e
        · rw [← e,zero_mul]
        · rw [no (h A e),mul_zero]
      linarith [reg x]
    choose f hf hs using ex
    refine ⟨univ.image f, ?_,fun x => ⟨f x,mem_image_of_mem _ (mem_univ _),hs x⟩,?_⟩
    · intro A ha
      obtain ⟨x,_,rfl⟩ := mem_image.mp ha
      exact hf x
    · have cnt : (univ.image f).card ≤ Fintype.card V := card_image_le.trans_eq card_univ
      refine (Nat.cast_le.mpr cnt).trans (small.trans ?_)
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) wp
  obtain ⟨P,J,ok,cost,prob⟩ := first_draw w pos reg z hz
  let T := fun b => rest univ (J b)
  obtain ⟨b,hb⟩ := pick P (fun b => ((J b).card:ℝ) + 200/r * (T b).card)
  rw [mean_add, mean_scale, mean_card P T prob] at hb
  obtain ⟨K,supp,size,doneK⟩ := pack hd hr lo w pos reg low mass (T b)
  refine ⟨J b ∪ K,fun A hA => (mem_union.mp hA).elim (ok b A) (supp A),?_,?_⟩
  · intro x
    by_cases h : x ∈ (J b).biUnion id
    · obtain ⟨A,ha,hx⟩ := mem_biUnion.mp h
      exact ⟨A, mem_union_left _ ha, hx⟩
    · obtain ⟨A,ha,hx⟩ := doneK x (mem_sdiff.mpr ⟨mem_univ _,h⟩)
      exact ⟨A, mem_union_right _ ha, hx⟩
  · have cnt : ((J b ∪ K).card:ℝ) ≤ (J b).card + (K.card:ℝ) := by
      exact_mod_cast card_union_le (J b) K
    linarith only [cnt,hb,cost,size]

/-- Adjustable first-stage intensity z. The input may overcover points. -/
theorem set_cover_rate (hd : 2 ≤ D) (large : 8 ≤ log D)
    (w : Weight V) (pos : ∀ A, 0 ≤ w A) (full : ∀ x, 1 ≤ deg w x)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ)) (z : ℝ) (hz : 0 ≤ z) :
    ∃ J : Family V, (∀ A ∈ J, 0 < w A) ∧ (∀ x, ∃ A ∈ J, x ∈ A) ∧
      (J.card:ℝ) ≤ (z+1000) * (∑ A, w A) + 1600 / log D * (Fintype.card V * exp (-z)) := by
  let r := ⌊log D / 4⌋₊
  have hr : 2 ≤ r := Nat.le_floor (by norm_num; linarith)
  have lp : 0 < log D := by linarith
  have rp : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have lo : 4*(r:ℝ) ≤ log D := by
    linarith [show (r:ℝ) ≤ log D / 4 from Nat.floor_le (by positivity)]
  have hi : log D ≤ 8*(r:ℝ) := by
    linarith [show log D/4 < (r:ℝ)+1 from Nat.lt_floor_add_one _]
  obtain ⟨u,up,us,reg,ul,uc⟩ := trim w pos full
  obtain ⟨J,ok,cov,cost⟩ := exact_cover_cost hd hr lo u up reg
    (fun x y h => (ul x y).trans (low x y h)) z hz
  have src (A : ↥J) : ∃ B, 0 < w B ∧ A.val ⊆ B := us _ (ok _ A.property)
  choose f hf sub using src
  refine ⟨J.attach.image f, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨A,_,rfl⟩ := mem_image.mp hB
    exact hf A
  · intro x
    obtain ⟨A,ha,hx⟩ := cov x
    let a : ↥J := ⟨A,ha⟩
    exact ⟨f a,mem_image.mpr ⟨a,mem_attach _ _,rfl⟩,sub a hx⟩
  · have cnt : (J.attach.image f).card ≤ J.card := card_image_le.trans_eq card_attach
    refine (Nat.cast_le.mpr cnt).trans (cost.trans (add_le_add
      (mul_le_mul_of_nonneg_left uc (by positivity)) (mul_le_mul_of_nonneg_right ?_ (by positivity))))
    rw [div_le_div_iff₀ rp lp]
    linarith

/-- The fractional cost W and the pair bound suffice, even for
nonuniform set systems with arbitrary intersections. -/
theorem fractional_cover (hd : 2 ≤ D) (large : 8 ≤ log D)
    (w : Weight V) (pos : ∀ A, 0 ≤ w A) (full : ∀ x, 1 ≤ deg w x)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ))
    {W : ℝ} (wp : 0 < W) (budget : (∑ A, w A) ≤ W) :
    ∃ J : Family V, (∀ A ∈ J, 0 < w A) ∧ (∀ x, ∃ A ∈ J, x ∈ A) ∧
      (J.card:ℝ) ≤ (log (1 + Fintype.card V / (W * log D)) + 2600) * W := by
  have lp : 0 < log D := by linarith
  let a := 1 + Fintype.card V / (W * log D)
  have a1 : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ap : 0 < a := by linarith
  have hz := log_nonneg a1
  obtain ⟨J,s,c,h⟩ := set_cover_rate hd large w pos full low (log a) hz
  refine ⟨J,s,c,h.trans ?_⟩
  have tail : 1600 / log D * (Fintype.card V * exp (-log a)) ≤ 1600*W := by
    rw [exp_neg, exp_log ap]
    have b : (Fintype.card V:ℝ) ≤ a * (W * log D) :=
      (div_le_iff₀ (by positivity : 0 < W * log D)).mp (le_add_of_nonneg_left zero_le_one)
    field_simp
    linarith
  change _ ≤ (log a + 2600) * W
  linarith only [tail, mul_le_mul_of_nonneg_left budget (show 0 ≤ log a + 1000 by positivity)]
end
end Sharp
#print axioms Sharp.set_cover_rate
#print axioms Sharp.fractional_cover

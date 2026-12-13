import Covers.Base

/-!
# Completion of a weighted hypergraph to a regular frame

Keep each original edge within each copy. For a vertex of degree below
one, distribute its deficit over all r-subsets of its copies. Taking
D * (r - 1) + 1 copies makes the ratio of the two-point and one-point
incidence counts exactly 1 / D.
-/

namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {D r : ℕ}

private lemma count_supersets (S : Finset V) (hs : S.card ≤ r) :
    ((powersetCard r (univ : Finset V)).filter (fun T => S ⊆ T)).card =
      (Fintype.card V - S.card).choose (r - S.card) := by
  calc
    _ = (powersetCard (r - S.card) (univ \ S)).card := by
      apply card_bij (fun T _ => T \ S)
      · intro T hT
        obtain ⟨hm, hst⟩ := mem_filter.mp hT
        obtain ⟨hu, hc⟩ := mem_powersetCard.mp hm
        exact mem_powersetCard.mpr
          ⟨sdiff_subset_sdiff_left S hu, by rw [card_sdiff_of_subset hst, hc]⟩
      · intro T hT U hU heq
        simpa only [sdiff_union_of_subset (mem_filter.mp hT).2,
          sdiff_union_of_subset (mem_filter.mp hU).2] using congrArg (· ∪ S) heq
      · intro T hT
        obtain ⟨ht, hc⟩ := mem_powersetCard.mp hT
        have hdis : Disjoint T S := disjoint_left.mpr fun _ ha => (mem_sdiff.mp (ht ha)).2
        refine ⟨T ∪ S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          subset_union_right⟩, union_sdiff_cancel_right hdis⟩
        rw [card_union_of_disjoint hdis, hc, Nat.sub_add_cancel hs]
    _ = _ := by rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

private lemma choose_ratio (D : ℕ) (hr : 2 ≤ r) :
    (D * (r - 1)).choose (r - 1) =
      D * (D * (r - 1) - 1).choose (r - 2) := by
  have h := Nat.choose_mul (n := D * (r - 1)) (k := r - 1) (s := 1) (by omega)
  rw [Nat.choose_one_right, Nat.choose_one_right, Nat.sub_sub] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r - 1 by omega)
  rw [h]
  ac_rfl

private lemma copy_frame (hd : 2 ≤ D) (hr : 2 ≤ r) :
    Nonempty (Frame (Fin (D * (r - 1) + 1)) r (1 / (D : ℝ))) := by
  let m := D * (r - 1) + 1
  let d : ℝ := (D * (r - 1)).choose (r - 1)
  have hD : 0 < D := by omega
  have hdp : 0 < d := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left _ hD))
  let f : Weight (Fin m) := fun T =>
    if T ∈ powersetCard r univ then 1 / d else 0
  have counts (S : Finset (Fin m)) (hs : S.card ≤ r) :
      (∑ T, f T * flag (S ⊆ T)) =
        ((m - S.card).choose (r - S.card) : ℝ) * (1 / d) := by
    calc
      _ = ∑ _T ∈ (powersetCard r (univ : Finset (Fin m))).filter (fun T => S ⊆ T), 1 / d := by
        rw [sum_filter, ← Fintype.sum_ite_mem (powersetCard r (univ : Finset (Fin m)))
          (fun T => if S ⊆ T then 1 / d else 0)]
        apply sum_congr rfl
        intro T _
        by_cases h : S ⊆ T <;> simp [f, h]
      _ = _ := by rw [sum_const, count_supersets S hs, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨⟨f, ?_, ?_, ?_, ?_⟩⟩
  · intro T
    unfold f
    split <;> positivity
  · intro T hT
    unfold f at hT
    split at hT
    · next h => exact (mem_powersetCard.mp h).2
    · exact (lt_irrefl _ hT).elim
  · intro i
    have h := counts {i} (by simp; omega)
    simp only [singleton_subset_iff, card_singleton] at h
    rw [deg, h, show m - 1 = D * (r - 1) by simp [m]]
    exact mul_one_div_cancel hdp.ne'
  · intro i j hij
    have h := counts {i, j} (by rw [card_pair hij]; exact hr)
    simp only [insert_subset_iff, singleton_subset_iff, card_pair hij] at h
    rw [pair, h, show m - 2 = D * (r - 1) - 1 by unfold m; omega]
    have heq : d = (D : ℝ) * ((D * (r - 1) - 1).choose (r - 2) : ℝ) := by
      unfold d
      rw [choose_ratio D hr, Nat.cast_mul]
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    apply le_of_eq
    field_simp
    linarith

/-- Accumulate the masses of all labels giving the same edge. -/
private def collect {ι : Type} [Fintype ι] (e : ι → Finset V) (u : ι → ℝ) : Weight V :=
  fun A => ∑ t, if e t = A then u t else 0

private lemma collect_sum {ι : Type} [Fintype ι] (e : ι → Finset V) (u : ι → ℝ)
    (g : Finset V → ℝ) :
    ∑ A, collect e u A * g A = ∑ t, u t * g (e t) := by
  simp only [collect, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp [ite_mul]

omit [Fintype V] in
private lemma collect_origin {ι : Type} [Fintype ι] (e : ι → Finset V) (u : ι → ℝ)
    (hu : ∀ t, 0 ≤ u t) {A : Finset V} (ha : 0 < collect e u A) :
    ∃ t, 0 < u t ∧ A = e t := by
  unfold collect at ha
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero ha.ne'
  by_cases h : e t = A
  · rw [ite_eq_left h] at ht
    exact ⟨t, (hu t).lt_of_ne ht.symm, h.symm⟩
  · simp [h] at ht

variable {Y : Type} [Fintype Y] [DecidableEq Y]

private abbrev Label (V Y : Type) := (Y × Finset V) ⊕ (V × Finset Y)

private def edge : Label V Y → Finset (V × Y)
  | .inl (i, B) => B.image (fun x => (x, i))
  | .inr (x, T) => T.image (fun i => (x, i))

private def mass (w : Weight V) (f : Weight Y) : Label V Y → ℝ
  | .inl (_, B) => w B
  | .inr (x, T) => (1 - deg w x) * f T

private def filled (w : Weight V) (f : Weight Y) : Weight (V × Y) :=
  collect edge (mass w f)

private lemma filled_deg (w : Weight V) (f : Weight Y) (x : V) (i : Y) :
    deg (filled w f) (x, i) = deg w x + (1 - deg w x) * deg f i := by
  rw [deg, filled, collect_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · rw [sum_eq_single i]
    · simp [mass, edge, deg]
    · intro j _ hji
      simp [mass, edge, hji]
    · simp
  · rw [sum_eq_single x]
    · simp [mass, edge, deg, mul_sum, mul_assoc]
    · intro y _ hyx
      simp [mass, edge, hyx]
    · simp

private lemma filled_pair (w : Weight V) (f : Weight Y) (x y : V) (i j : Y) :
    pair (filled w f) (x, i) (y, j) =
      (if i = j then pair w x y else 0) +
      (if x = y then (1 - deg w x) * pair f i j else 0) := by
  rw [pair, filled, collect_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  congr 1
  · rw [sum_eq_single i]
    · by_cases hij : i = j <;> simp [mass, edge, hij, pair]
    · intro a _ hai
      simp [mass, edge, hai]
    · simp
  · rw [sum_eq_single x]
    · by_cases hxy : x = y <;> simp [mass, edge, hxy, pair, mul_sum, mul_assoc]
    · intro a _ hax
      simp [mass, edge, hax]
    · simp

/-- Completion preserves rank and the pair bound. At a full-degree
vertex every positive edge still comes from its own copy. -/
theorem complete (hd : 2 ≤ D) (hr : 2 ≤ r) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (rank : ∀ A, 0 < w A → A.card = r) (sub : ∀ x, deg w x ≤ 1)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1 / (D : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ ∃ F : Frame (V × Fin m) r (1 / (D : ℝ)),
      ∀ A, 0 < F.w A → ∀ x i, (x, i) ∈ A → deg w x = 1 →
        ∃ B, 0 < w B ∧ A = B.image (fun v => (v, i)) := by
  let m := D * (r - 1) + 1
  obtain ⟨G⟩ := copy_frame hd hr
  have mp (t : Label V (Fin m)) : 0 ≤ mass w G.w t := by
    rcases t with ⟨i, B⟩ | ⟨x, T⟩
    · exact pos B
    · exact mul_nonneg (sub_nonneg.mpr (sub x)) (G.pos T)
  have wp (A : Finset (V × Fin m)) : 0 ≤ filled w G.w A := by
    apply sum_nonneg
    intro t _
    split
    · exact mp t
    · exact le_rfl
  have rk (A : Finset (V × Fin m)) (ha : 0 < filled w G.w A) : A.card = r := by
    obtain ⟨t, ht, rfl⟩ := collect_origin edge _ mp ha
    rcases t with ⟨i, B⟩ | ⟨x, T⟩
    · rw [edge, card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      exact rank B ht
    · rw [edge, card_image_of_injective _ (fun a b h => congrArg Prod.snd h)]
      apply G.rank T
      apply (G.pos T).lt_of_ne
      intro hz
      simp [mass, ← hz] at ht
  have reg (z : V × Fin m) : deg (filled w G.w) z = 1 := by
    rcases z with ⟨x, i⟩
    rw [filled_deg, G.reg]
    ring
  have bound (a b : V × Fin m) (hab : a ≠ b) :
      pair (filled w G.w) a b ≤ 1 / (D : ℝ) := by
    rcases a with ⟨x, i⟩
    rcases b with ⟨y, j⟩
    rw [filled_pair]
    by_cases hxy : x = y
    · subst y
      have hij : i ≠ j := fun h => hab (by rw [h])
      rw [ite_eq_right hij, zero_add, ite_eq_left rfl]
      have dn : 0 ≤ deg w x := by
        apply sum_nonneg
        intro A _
        by_cases h : x ∈ A <;> simp [h, pos A]
      exact (mul_le_mul_of_nonneg_left (G.low i j hij) (sub_nonneg.mpr (sub x))).trans
        (mul_le_of_le_one_left (by positivity) (sub_le_self _ dn))
    · rw [ite_eq_right hxy, add_zero]
      split
      · exact low x y hxy
      · positivity
  refine ⟨m, Nat.succ_pos _, ⟨filled w G.w, wp, rk, reg, bound⟩, ?_⟩
  intro A ha x i hxi hfull
  obtain ⟨t, ht, rfl⟩ := collect_origin edge _ mp ha
  rcases t with ⟨j, B⟩ | ⟨y, T⟩
  · obtain ⟨_, _, he⟩ := mem_image.mp hxi
    have hji : j = i := congrArg Prod.snd he
    subst j
    exact ⟨B, ht, rfl⟩
  · obtain ⟨_, _, he⟩ := mem_image.mp hxi
    have hyx : y = x := congrArg Prod.fst he
    subst y
    simp [mass, hfull] at ht

end
end Sharp

#print axioms Sharp.complete

import Parity.Toft

/-! # Blocks, words and positive marker clauses

A word chooses a data point in each of d distinct blocks. Markers record
the individual coordinates of these choices. A clause tests one list in
each of b − d + 1 blocks, so the clause index type is independent of u.
-/

namespace Toft.ManyConstruction
open Finset
noncomputable section
open scoped Classical

abbrev Blocks (b n : ℕ) := ↥((univ : Finset (Fin b)).powersetCard n)
abbrev Data (b d u : ℕ) := Fin b × (Fin d → Fin u)
abbrev Word (b d u : ℕ) := Σ T : Blocks b d, ↥T.val → (Fin d → Fin u)
abbrev Base (b d u : ℕ) := Unit ⊕ (Fin b × Fin d × Fin u)
abbrev Clause (b d : ℕ) := Blocks b (b-d+1) × (Fin b → Fin d)

variable {b d u : ℕ}

lemma blocks_card {n : ℕ} (T : Blocks b n) : T.val.card = n :=
  (mem_powersetCard.mp T.property).2

lemma word_card : Fintype.card (Word b d u) = b.choose d * (u^d)^d := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _ : Blocks b d, (u^d)^d := by
      refine sum_congr rfl fun T _ => ?_
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, blocks_card]
    _ = _ := by simp [Blocks]

def pick (w : Word b d u) (i : ↥w.1.val) : Data b d u := (i.val, w.2 i)

lemma pick_cover (hd : 2 ≤ d) (hb : d ≤ b) (p : Data b d u) :
    ∃ w : Word b d u, ∃ i : ↥w.1.val, pick w i = p := by
  obtain ⟨T, hT, sub, size⟩ := exists_subsuperset_card_eq
    (subset_univ ({p.1} : Finset (Fin b))) (n := d) (by simp; omega) (by simpa using hb)
  let B : Blocks b d := ⟨T, mem_powersetCard.mpr ⟨sub, size⟩⟩
  exact ⟨⟨B, fun _ => p.2⟩, ⟨p.1, hT (mem_singleton_self _)⟩, rfl⟩

def anchor : Base b d u := .inl ()
def marker (i : Fin b) (j : Fin d) (k : Fin u) : Base b d u := .inr (i, j, k)
def listMarker (p : Data b d u) (j : Fin d) : Base b d u := marker p.1 j (p.2 j)

def clause (q : Clause b d) : Finset (Base b d u) :=
  univ.image fun a : ↥q.1.val × Fin u => marker a.1.val (q.2 a.1.val) a.2

lemma clause_bound (q : Clause b d) : (clause (u := u) q).card ≤ b*u := by
  refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (by simpa using card_le_univ q.1.val)

def Satisfies (f : Base b d u → Bool) : Prop :=
  ∀ q : Clause b d, ∃ a ∈ clause q, f a ≠ f anchor

/-- If fewer than d blocks have a blue marker in every list, take
b − d + 1 bad blocks and choose a missing list in each. -/
lemma choose_word (hd : 2 ≤ d) (hb : d ≤ b) (f : Base b d u → Bool) (hf : Satisfies f) :
    ∃ w : Word b d u, ∀ i : ↥w.1.val, ∀ j : Fin d,
      f (listMarker (pick w i) j) ≠ f anchor := by
  let good := univ.filter fun i : Fin b =>
    ∀ j : Fin d, ∃ k : Fin u, f (marker i j k) ≠ f anchor
  have enough : d ≤ good.card := by
    by_contra! few
    have hsize : b-d+1 ≤ goodᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      omega
    obtain ⟨U, sub, size⟩ := exists_subset_card_eq hsize
    have miss (i : Fin b) : ∃ j : Fin d, i ∈ U → ∀ k : Fin u, f (marker i j k) = f anchor := by
      by_cases hi : i ∈ U
      · have bad := mem_compl.mp (sub hi)
        simp only [good, mem_filter, mem_univ, true_and] at bad
        push Not at bad
        obtain ⟨j, hj⟩ := bad
        exact ⟨j, fun _ => hj⟩
      · exact ⟨⟨0, by omega⟩, fun h => (hi h).elim⟩
    choose g hg using miss
    let B : Blocks b (b-d+1) := ⟨U, mem_powersetCard.mpr ⟨subset_univ _, size⟩⟩
    obtain ⟨a, ha, ne⟩ := hf (B, g)
    obtain ⟨⟨i, k⟩, _, rfl⟩ := mem_image.mp ha
    exact ne (hg i.val i.property k)
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq enough
  let B : Blocks b d := ⟨T, mem_powersetCard.mpr ⟨subset_univ _, size⟩⟩
  have blue (i : ↥B.val) (j : Fin d) : ∃ k : Fin u, f (marker i.val j k) ≠ f anchor :=
    (mem_filter.mp (sub i.property)).2 j
  choose x hx using blue
  exact ⟨⟨B, x⟩, hx⟩

/-- The anchor is red (false). Only markers belonging to the word are blue. -/
def paint (w : Word b d u) : Base b d u → Bool
  | .inl _ => false
  | .inr (i, j, k) => decide (∃ h : i ∈ w.1.val, w.2 ⟨i, h⟩ j = k)

lemma paint_pick (w : Word b d u) (i : ↥w.1.val) (j : Fin d) :
    paint w (listMarker (pick w i) j) = true := by
  exact decide_eq_true ⟨i.property, rfl⟩

lemma paint_satisfies (w : Word b d u) : Satisfies (paint w) := by
  intro q
  have hlt : w.1.valᶜ.card < q.1.val.card := by
    rw [card_compl, Fintype.card_fin, blocks_card, blocks_card]
    omega
  obtain ⟨i, hq, hi⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hw : i ∈ w.1.val := by simpa using hi
  let a : ↥w.1.val := ⟨i, hw⟩
  refine ⟨listMarker (pick w a) (q.2 i), mem_image.mpr
    ⟨(⟨i, hq⟩, w.2 a (q.2 i)), mem_univ _, rfl⟩, ?_⟩
  rw [paint_pick]
  change true ≠ false
  decide

/-- All the selected markers determine the word, including its block set. -/
lemma determined (hd : 2 ≤ d) (v w : Word b d u)
    (h : ∀ i : ↥v.1.val, ∀ j : Fin d, paint w (listMarker (pick v i) j) = true) :
    v = w := by
  have coords (i : ↥v.1.val) (j : Fin d) :
      ∃ hi : i.val ∈ w.1.val, w.2 ⟨i.val, hi⟩ j = v.2 i j :=
    of_decide_eq_true (h i j)
  have he : v.1 = w.1 := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le
    · intro i hi
      exact (coords ⟨i, hi⟩ ⟨0, by omega⟩).choose
    · rw [blocks_card, blocks_card]
  rcases v with ⟨T, x⟩
  rcases w with ⟨U, y⟩
  change T = U at he
  subst U
  have e : x = y := by
    funext i j
    obtain ⟨_, hxy⟩ := coords i j
    exact hxy.symm
  rw [e]

end
end Toft.ManyConstruction

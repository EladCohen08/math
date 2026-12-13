import Parity.OrGadgetCore

/-!
A reservoir of `2 * (r - 1)` vertices carrying every `r`-edge has exactly
`r - 1` vertices of each color in any proper coloring. Include every way
to pad the terminals to an `r`-edge with vertices from that reservoir.
-/
namespace Toft.OrGadget
open Finset

variable {V : Type} {r : ℕ}

private theorem enough (Y : Finset V) (hy : Y.card = 2 * (r - 1)) (f : V → Bool)
    (h : ∀ e ⊆ Y, e.card = r → Split f e) (c : Bool) :
    r - 1 ≤ (Y.filter fun v => f v = c).card := by
  have bound : (Y.filter fun v => ¬f v = c).card < r := by
    by_contra! hlarge
    obtain ⟨e, _, he, hr⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _) hlarge
    obtain ⟨x, hx, y, hy', hxy⟩ := h e (he.trans (filter_subset _ _)) hr
    exact hxy ((Bool.eq_not_of_ne (mem_filter.mp (he hx)).2).trans
      (Bool.eq_not_of_ne (mem_filter.mp (he hy')).2).symm)
  have count := card_filter_add_card_filter_not (s := Y) (fun v => f v = c)
  omega

/-- A short anchored disjunction. The anchor counts among the terminals. -/
theorem short [Fintype V] (x : V) (t : Finset V) (hx : x ∈ t) (ht : t.card ≤ r) :
    Encodes r (2 * (r - 1)) (fun f => ∃ y ∈ t, f y ≠ f x) := by
  classical
  let W := Bool × Fin (r - 1)
  let Y : Finset (V ⊕ W) := univ.map Function.Embedding.inr
  let T : Finset (V ⊕ W) := t.map Function.Embedding.inl
  let E : Graph (V ⊕ W) := univ.filter fun e =>
    e.card = r ∧ (e ⊆ Y ∨ (T ⊆ e ∧ e ⊆ T ∪ Y))
  have hw : Fintype.card W = 2 * (r - 1) := by simp [W]
  have hy : Y.card = 2 * (r - 1) := by simp [Y, hw]
  have ht' : T.card = t.card := card_map _
  have dis : Disjoint T Y := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨a, _, rfl⟩ := mem_map.mp hz
    obtain ⟨b, _, heq⟩ := mem_map.mp hz'
    cases heq
  have mem (e : Finset (V ⊕ W)) :
      e ∈ E ↔ e.card = r ∧ (e ⊆ Y ∨ (T ⊆ e ∧ e ⊆ T ∪ Y)) := by
    simp [E]
  refine ⟨W, inferInstance, E, hw.le, fun e he => ((mem e).mp he).1, ?_⟩
  intro f
  constructor
  · rintro ⟨g, hg⟩
    by_contra! mono
    let F := Sum.elim f g
    let C := Y.filter fun v => F v = f x
    have hc : r - 1 ≤ C.card :=
      enough Y hy F (fun e sub size => hg e ((mem e).mpr ⟨size, .inl sub⟩)) (f x)
    have sub : C ⊆ Y := filter_subset _ _
    have large : r ≤ (T ∪ C).card := by
      rw [card_union_of_disjoint (dis.mono_right sub), ht']
      have := card_pos.mpr (show t.Nonempty from ⟨x, hx⟩)
      omega
    obtain ⟨e, he, he', hr⟩ := exists_subsuperset_card_eq subset_union_left
      (ht'.le.trans ht) large
    have same (z) (hz : z ∈ e) : F z = f x := by
      rcases mem_union.mp (he' hz) with h | h
      · obtain ⟨v, hv, rfl⟩ := mem_map.mp h
        exact mono v hv
      · exact (mem_filter.mp h).2
    obtain ⟨v, hv, w, hw', hne⟩ := hg e ((mem e).mpr
      ⟨hr, .inr ⟨he, he'.trans (union_subset_union (Subset.refl _) sub)⟩⟩)
    exact hne ((same _ hv).trans (same _ hw').symm)
  · rintro ⟨y, hy', hne⟩
    refine ⟨Prod.fst, ?_⟩
    intro e he
    obtain ⟨hr, hs | ⟨hts, _⟩⟩ := (mem e).mp he
    · by_contra hmono
      have : 0 < r := (card_pos.mpr (show t.Nonempty from ⟨x, hx⟩)).trans_le ht
      obtain ⟨z, hz⟩ := card_pos.mp (hr.symm ▸ this : 0 < e.card)
      let c := Sum.elim f (Prod.fst : W → Bool) z
      let fiber := (univ : Finset (Fin (r - 1))).image fun i =>
        (Sum.inr (c, i) : V ⊕ W)
      have hf : e ⊆ fiber := by
        intro v hv
        obtain ⟨⟨b, i⟩, _, rfl⟩ := mem_map.mp (hs hv)
        have hb : b = c := by
          by_contra hbc
          exact hmono ⟨_, hv, z, hz, hbc⟩
        exact mem_image.mpr ⟨i, mem_univ _, by rw [hb]; rfl⟩
      have hsmall : e.card ≤ r - 1 := (card_le_card hf).trans
        (card_image_le.trans (by simp))
      omega
    · exact ⟨Sum.inl y, hts (mem_map.mpr ⟨y, hy', rfl⟩),
        Sum.inl x, hts (mem_map.mpr ⟨x, hx, rfl⟩), hne⟩

end Toft.OrGadget

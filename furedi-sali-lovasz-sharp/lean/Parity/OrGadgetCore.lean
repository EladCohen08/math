import Parity.Toft

/-! Composition rules for encoding Boolean constraints as uniform hypergraphs. -/
namespace Toft.OrGadget
open Finset

variable {V U : Type} {r k l : ℕ} {P Q : (V → Bool) → Prop}

/-- The extra vertices are private to the constraint, with a budget of `k`. -/
def Encodes (r k : ℕ) (P : (V → Bool) → Prop) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (E : Graph (V ⊕ W)),
    Fintype.card W ≤ k ∧ Uniform r E ∧
    ∀ f, (∃ g, Proper E (Sum.elim f g)) ↔ P f

theorem Encodes.change (h : Encodes r k P) (le : k ≤ l) (eq : ∀ f, P f ↔ Q f) :
    Encodes r l Q := by
  obtain ⟨W, inst, E, hw, hu, he⟩ := h
  exact ⟨W, inst, E, hw.trans le, hu, fun f => (he f).trans (eq f)⟩

private theorem uniform_image [DecidableEq U] (ι : V ↪ U) {E : Graph V} (h : Uniform r E) :
    Uniform r (E.image (map ι)) := by
  intro e he
  obtain ⟨s, hs, rfl⟩ := mem_image.mp he
  rw [card_map, h s hs]

private theorem proper_image [DecidableEq U] (ι : V ↪ U) (E : Graph V) (f : U → Bool) :
    Proper (E.image (map ι)) f ↔ Proper E (f ∘ ι) := by
  constructor
  · intro h s hs
    obtain ⟨x, hx, y, hy, hxy⟩ := h _ (mem_image_of_mem (map ι) hs)
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact ⟨a, ha, b, hb, hxy⟩
  · intro h e he
    obtain ⟨s, hs, rfl⟩ := mem_image.mp he
    obtain ⟨a, ha, b, hb, hab⟩ := h s hs
    exact ⟨ι a, mem_map.mpr ⟨a, ha, rfl⟩, ι b, mem_map.mpr ⟨b, hb, rfl⟩, hab⟩

/-- Combine any finite family, using a distinct summand of fresh vertices for each member. -/
theorem combine {J : Type} [Fintype J] {n : J → ℕ} {R : J → (V → Bool) → Prop}
    (h : ∀ j, Encodes r (n j) (R j)) :
    Encodes r (∑ j, n j) (fun f => ∀ j, R j f) := by
  classical
  unfold Encodes at h
  choose W inst E hw hu he using h
  let instances : ∀ j, Fintype (W j) := inst
  let ι (j : J) : V ⊕ W j ↪ V ⊕ (Σ j, W j) :=
    Function.Embedding.sumMap (Function.Embedding.refl V) (Function.Embedding.sigmaMk j)
  let G := univ.biUnion fun j => (E j).image (map (ι j))
  refine ⟨Σ j, W j, inferInstance, G, ?_, ?_, ?_⟩
  · rw [Fintype.card_sigma]
    exact sum_le_sum fun j _ => hw j
  · intro e he'
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he'
    exact uniform_image (ι j) (hu j) e hj
  · intro f
    have restrict (g : (Σ j, W j) → Bool) (j : J) :
        Sum.elim f g ∘ ι j = Sum.elim f (fun w => g ⟨j, w⟩) := by
      funext x
      cases x <;> rfl
    constructor
    · rintro ⟨g, hg⟩ j
      apply (he j f).mp
      refine ⟨fun w => g ⟨j, w⟩, ?_⟩
      rw [← restrict, ← proper_image]
      exact fun e hmem => hg e (mem_biUnion.mpr ⟨j, mem_univ j, hmem⟩)
    · intro hR
      choose g hg using fun j => (he j f).mpr (hR j)
      refine ⟨fun p => g p.1 p.2, ?_⟩
      intro e hmem
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hmem
      apply (proper_image (ι j) (E j) _).mpr _ e hj
      rw [restrict]
      exact hg j

theorem Encodes.and (hp : Encodes r k P) (hq : Encodes r l Q) :
    Encodes r (k + l) (fun f => P f ∧ Q f) := by
  let R (b : Bool) := bif b then P else Q
  let n (b : Bool) := bif b then k else l
  have h : ∀ b, Encodes r (n b) (R b) := by
    intro b
    cases b
    · exact hq
    · exact hp
  simpa [R, n, Fintype.sum_bool, and_comm, Nat.add_comm] using combine h

/-- Hide an auxiliary block of terminals by re-associating the vertex sum. -/
theorem Encodes.hide [Fintype U] {R : (V ⊕ U → Bool) → Prop} (h : Encodes r k R) :
    Encodes r (Fintype.card U + k) (fun f => ∃ b, R (Sum.elim f b)) := by
  classical
  obtain ⟨W, inst, E, hw, hu, he⟩ := h
  let ι := (Equiv.sumAssoc V U W).toEmbedding
  refine ⟨U ⊕ W, inferInstance, E.image (map ι), ?_, uniform_image ι hu, ?_⟩
  · rw [Fintype.card_sum]
    exact Nat.add_le_add_left hw _
  · intro f
    have restrict (g : U ⊕ W → Bool) : Sum.elim f g ∘ ι =
        Sum.elim (Sum.elim f (g ∘ Sum.inl)) (g ∘ Sum.inr) := by
      funext x
      rcases x with (x | y) | z <;> rfl
    constructor
    · rintro ⟨g, hg⟩
      rw [proper_image, restrict] at hg
      exact ⟨g ∘ Sum.inl, (he _).mp ⟨_, hg⟩⟩
    · rintro ⟨b, hb⟩
      obtain ⟨g, hg⟩ := (he _).mpr hb
      refine ⟨Sum.elim b g, ?_⟩
      rw [proper_image, restrict]
      exact hg

end Toft.OrGadget

import Parity.ManyCore
import Parity.ManyMarkers

/-! # Many indispensable edges in a uniform hypergraph

Each star consists of the anchor and a word's d data points. Each data
point is tied to the d markers encoding it by one more edge. The gadget
only sees the anchor and markers, keeping its vertex cost linear in u.
-/

namespace Toft
open Finset
namespace ManyConstruction
noncomputable section

section Fan
variable {V I : Type} [DecidableEq V] [Fintype I]

private def fan (a : V) (s : I → V) : Finset V := insert a (univ.image s)

private lemma fan_card {a : V} {s : I → V} (inj : Function.Injective s)
    (dis : ∀ i, s i ≠ a) : (fan a s).card = Fintype.card I + 1 := by
  have h : a ∉ univ.image s := by
    rintro hm
    obtain ⟨i, _, hi⟩ := mem_image.mp hm
    exact dis i hi
  rw [fan, card_insert_of_notMem h, card_image_of_injective _ inj, card_univ]

private lemma split_fan {a : V} {s : I → V} {f : V → Bool} :
    Split f (fan a s) ↔ ∃ i, f (s i) ≠ f a := by
  constructor
  · rintro ⟨x, hx, y, hy, hne⟩
    by_contra! h
    have mono (z : V) (hz : z ∈ fan a s) : f z = f a := by
      rcases mem_insert.mp hz with rfl | hz
      · rfl
      obtain ⟨i, _, rfl⟩ := mem_image.mp hz
      exact h i
    exact hne ((mono x hx).trans (mono y hy).symm)
  · rintro ⟨i, hi⟩
    exact ⟨s i, mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), a, mem_insert_self .., hi⟩

omit [DecidableEq V] in
private lemma split_map {A : Type} {e : Finset A} {ι : A ↪ V} {f : V → Bool} :
    Split f (e.map ι) ↔ Split (f ∘ ι) e := by
  simp [Split, mem_map]

end Fan

abbrev Vertex (b d u : ℕ) (W : Type) := Data b d u ⊕ (Base b d u ⊕ W)
variable {b d u : ℕ} {W : Type} [DecidableEq W]

-- Equality on finite sets of these nested sums needs a larger instance term.
set_option synthInstance.maxSize 256

def star (w : Word b d u) : Finset (Vertex b d u W) :=
  fan (.inr (.inl anchor)) fun i => .inl (pick w i)

def link (p : Data b d u) : Finset (Vertex b d u W) :=
  fan (.inl p) fun j => .inr (.inl (listMarker p j))

def graph (E : Graph (Base b d u ⊕ W)) : Graph (Vertex b d u W) :=
  univ.image star ∪ (univ.image link ∪ E.image (Finset.map Function.Embedding.inr))

lemma graph_all (E : Graph (Base b d u ⊕ W)) (P : Finset (Vertex b d u W) → Prop) :
    (∀ e ∈ graph E, P e) ↔ (∀ w, P (star w)) ∧ (∀ p, P (link p)) ∧
      ∀ e ∈ E, P (e.map Function.Embedding.inr) := by
  simp only [graph, forall_mem_union, forall_mem_image, mem_univ, forall_true_left]

lemma uniform (E : Graph (Base b d u ⊕ W)) (hE : Uniform (d+1) E) :
    Uniform (d+1) (graph E) := by
  apply (graph_all E (fun e => e.card = d+1)).mpr
  refine ⟨fun w => ?_, fun p => ?_, fun e he => ?_⟩
  · unfold star
    rw [fan_card, Fintype.card_coe, blocks_card]
    · intro i j h
      exact Subtype.ext (congrArg Prod.fst (Sum.inl.inj h))
    · simp
  · unfold link
    rw [fan_card, Fintype.card_fin]
    · intro i j h
      exact congrArg (fun x : Fin b × Fin d × Fin u => x.2.1)
        (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj h)))
    · simp
  · rw [card_map, hE e he]

lemma star_injective (hd : 2 ≤ d) :
    Function.Injective (star (b := b) (d := d) (u := u) (W := W)) := by
  intro v w h
  apply determined hd
  intro i j
  have hm : Sum.inl (pick v i) ∈ star (W := W) v :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  rw [h] at hm
  obtain ⟨k, _, hk⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left (by simp))
  rw [← Sum.inl.inj hk]
  exact paint_pick w k j

lemma star_cover (hd : 2 ≤ d) (hb : d ≤ b) (p : Data b d u) :
    ∃ w : Word b d u, Sum.inl p ∈ star (W := W) w := by
  obtain ⟨w, i, rfl⟩ := pick_cover hd hb p
  exact ⟨w, mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))⟩

variable (E : Graph (Base b d u ⊕ W))
  (works : ∀ f : Base b d u → Bool, (∃ g : W → Bool, Proper E (Sum.elim f g)) ↔ Satisfies f)

include works in
/-- The clauses force a word of blue markers. Its links force all its
data points red, making the corresponding star monochromatic. -/
lemma not_colorable (hd : 2 ≤ d) (hb : d ≤ b) : ¬ ∃ c, Proper (graph E) c := by
  rintro ⟨c, hc⟩
  obtain ⟨hs, hl, hg⟩ := (graph_all E (Split c)).mp hc
  let f (x : Base b d u) := c (.inr (.inl x))
  let g (x : W) := c (.inr (.inr x))
  have hf : Satisfies f := by
    refine (works f).mp ⟨g, fun e he => ?_⟩
    have eq : Sum.elim f g = c ∘ Function.Embedding.inr := by
      funext x
      cases x <;> rfl
    rw [eq]
    exact split_map.mp (hg e he)
  obtain ⟨w, hw⟩ := choose_word hd hb f hf
  obtain ⟨i, ne⟩ := split_fan.mp (hs w)
  obtain ⟨j, diff⟩ := split_fan.mp (hl (pick w i))
  exact diff ((Bool.eq_not_of_ne (hw i j)).trans (Bool.eq_not_of_ne ne).symm)

include works in
/-- A data point is red precisely when all its markers are blue.
The gadget extends this coloring and only the specified star can fail. -/
lemma force_star (hd : 2 ≤ d) (w : Word b d u) :
    ∃ c, Proper ((graph E).erase (star w)) c := by
  obtain ⟨g, hg⟩ := (works (paint w)).mpr (paint_satisfies w)
  let data (p : Data b d u) :=
    if ∀ j, paint w (listMarker p j) = true then false else true
  let c : Vertex b d u W → Bool := Sum.elim data (Sum.elim (paint w) g)
  suffices h : ∀ e ∈ graph E, e ≠ star w → Split c e from
    ⟨c, fun e he => h e (mem_erase.mp he).2 (mem_erase.mp he).1⟩
  apply (graph_all E (fun e => e ≠ star w → Split c e)).mpr
  refine ⟨fun v ne => ?_, fun p _ => ?_, fun e he _ => ?_⟩
  · apply split_fan.mpr
    change ∃ i : ↥v.1.val, data (pick v i) ≠ false
    by_contra! h
    apply ne
    apply congrArg star
    apply determined hd
    intro i
    simpa [data] using h i
  · apply split_fan.mpr
    change ∃ j : Fin d, paint w (listMarker p j) ≠ data p
    by_cases h : ∀ j, paint w (listMarker p j) = true
    · exact ⟨⟨0, by omega⟩, by simp [data, h]⟩
    · obtain ⟨j, hj⟩ := not_forall.mp h
      exact ⟨j, by simpa only [data, ite_eq_right h] using hj⟩
  · exact split_map.mpr (hg e he)

end
end ManyConstruction

open ManyConstruction

/-- An OR gadget on the markers yields critical (d+1)-graphs with
at least one edge per transversal of d distinct blocks. -/
theorem many (d b : ℕ) (hd : 2 ≤ d) (hb : d ≤ b) (gadget : ORGadget (d+1)) : Many d b := by
  classical
  let C := 32 * (d+1) * Fintype.card (Clause b d)
  refine ⟨1 + b*d + C*(b+1), fun u hu => ?_⟩
  obtain ⟨W, inst, E, bound, hE, works⟩ :=
    gadget (Base b d u) (Clause b d) anchor clause (b*u) clause_bound
  obtain ⟨V, vfin, veq, H, crit, lo, hi, num⟩ :=
    extract (graph E) (uniform E hE) (not_colorable E works hd hb)
      star (star_injective hd) (force_star E works hd)
      Function.Embedding.inl (star_cover hd hb)
  have size : Fintype.card (Data b d u) = b * u^d := by
    simp [Data]
  rw [size] at lo
  rw [word_card] at num
  refine ⟨V, vfin, veq, H, crit, lo, hi.trans ?_, num⟩
  rw [Fintype.card_sum, size, Fintype.card_sum]
  apply Nat.add_le_add_left
  have aux : Fintype.card W ≤ C * ((b+1)*u) := by
    refine bound.trans (Nat.mul_le_mul_left C ?_)
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ = 1 + b*(d*u) + Fintype.card W := by simp [Base]
    _ ≤ u + b*(d*u) + C*((b+1)*u) := by omega
    _ = _ := by ring

end Toft
#print axioms Toft.many

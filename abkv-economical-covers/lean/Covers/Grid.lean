import Covers.Core

/-!
# Regular linear hypergraphs from grids

The vertices are the points of a D-dimensional grid with k values
available on each axis. An edge is an axis-parallel line, represented by
its direction and the unique point whose coordinate in that direction is zero.
-/

namespace Cover

open Finset Function

/-- A finite, nonempty, D-regular, k-uniform linear hypergraph. -/
structure Instance (D k : ℕ) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  [dv : DecidableEq V]
  [de : DecidableEq E]
  [nv : Nonempty V]
  H : E → Finset V
  prop : Linear H D k

attribute [instance] Instance.fv Instance.fe Instance.dv Instance.de Instance.nv

namespace Grid

abbrev Point (D k : ℕ) := Fin D → Fin k

abbrev Edge (D k : ℕ) [NeZero k] :=
  {p : Fin D × Point D k // p.2 p.1 = 0}

variable {D k : ℕ} [NeZero k]

def line (e : Edge D k) : Finset (Point D k) :=
  univ.image (update e.1.2 e.1.1)

def through (x : Point D k) (i : Fin D) : Edge D k :=
  ⟨(i, update x i 0), update_self i 0 x⟩

lemma mem_through (x : Point D k) (i : Fin D) : x ∈ line (through x i) := by
  refine mem_image.mpr ⟨x i, mem_univ _, ?_⟩
  change update (update x i 0) i (x i) = x
  rw [update_idem, update_eq_self]

lemma through_eq {x : Point D k} {e : Edge D k} (hx : x ∈ line e) :
    through x e.1.1 = e := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change update (update e.1.2 e.1.1 a) e.1.1 0 = e.1.2
  rw [update_idem]
  exact (congrArg (update e.1.2 e.1.1) e.property.symm).trans (update_eq_self _ _)

lemma incidence (x : Point D k) : inc line x = univ.image (through x) := by
  ext e
  rw [inc, mem_filter, mem_image]
  constructor
  · exact fun h => ⟨e.1.1, mem_univ _, through_eq h.2⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨mem_univ _, mem_through x i⟩

lemma direction {x y : Point D k} {e : Edge D k} {i : Fin D}
    (hne : x i ≠ y i) (hx : x ∈ line e) (hy : y ∈ line e) : i = e.1.1 := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  by_contra h
  exact hne ((update_of_ne h a e.1.2).trans (update_of_ne h b e.1.2).symm)

theorem linear : Linear (line (D := D) (k := k)) D k where
  size e := by
    rw [line, card_image_of_injective _ (update_injective _ _), card_univ, Fintype.card_fin]
  deg x := by
    have hi : Injective (through x) := fun _ _ h => congrArg (fun e => e.1.1) h
    rw [incidence, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  unique := by
    intro x y hxy e f hxe hye hxf hyf
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have same := (direction hi hxe hye).symm.trans (direction hi hxf hyf)
    exact (through_eq hxe).symm.trans ((congrArg (through x) same).trans (through_eq hxf))

end Grid

theorem grid {D k : ℕ} (hd : 2 ≤ D) (hk : 2 ≤ k) : Nonempty (Instance D k) := by
  have hdk := le_min hd hk
  have : NeZero k := ⟨(lt_of_lt_of_le (by decide : 0 < 2) (hdk.trans (min_le_right D k))).ne'⟩
  exact ⟨{ V := Grid.Point D k, E := Grid.Edge D k, H := Grid.line, prop := Grid.linear }⟩

#print axioms grid

end Cover

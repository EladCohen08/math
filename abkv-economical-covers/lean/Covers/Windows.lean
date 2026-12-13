import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Regular families of cyclic windows

A nonempty proper interval of a cycle has a unique point whose predecessor
is absent. Thus its translates are distinct, and every vertex lies in exactly
one translate per possible offset.
-/

open Finset

namespace Cover
namespace Windows

variable {n : ℕ}

def window (r a : Fin n) : Finset (Fin n) := (Iio r).image (a + ·)

lemma card_window (r a : Fin n) : (window r a).card = r.val := by
  rw [window, card_image_of_injective _ (add_right_injective a), Fin.card_Iio]

variable [NeZero n]

lemma start {r : Fin n} (hr : 0 < r.val) (a : Fin n) : a ∈ window r a :=
  mem_image.mpr ⟨0, mem_Iio.mpr (Fin.lt_def.mpr hr), add_zero a⟩

lemma before {r : Fin n} (hr : 0 < r.val) (a : Fin n) : a - 1 ∉ window r a := by
  intro h
  obtain ⟨i, hi, he⟩ := mem_image.mp h
  have hi' := Fin.lt_def.mp (mem_Iio.mp hi)
  have e : i = -1 := add_left_cancel (he.trans (sub_eq_add_neg a 1))
  have hn : 1 < n := by omega
  have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt hn)
  have hne : (1 : Fin n) ≠ 0 := by
    intro hz
    rw [hz, Fin.val_zero] at h1
    contradiction
  rw [e, Fin.val_neg, ite_eq_right hne, h1] at hi'
  omega

lemma unique_start {r a b : Fin n} (hb : b ∈ window r a) (hp : b - 1 ∉ window r a) :
    a = b := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  by_cases e : i = 0
  · simp [e]
  apply False.elim
  apply hp
  refine mem_image.mpr ⟨i - 1, mem_Iio.mpr ?_, (add_sub_assoc a i 1).symm⟩
  have hi' := Fin.lt_def.mp (mem_Iio.mp hi)
  rw [Fin.lt_def, Fin.val_sub_one_of_ne_zero e]
  omega

lemma distinct {r : Fin n} (hr : 0 < r.val) : Function.Injective (window r) := by
  intro a b h
  apply unique_start (r := r)
  · rw [h]
    exact start hr b
  · rw [h]
    exact before hr b

lemma frequency (r x : Fin n) :
    (univ.filter fun a => x ∈ window r a).card = r.val := by
  have e : (univ.filter fun a => x ∈ window r a) = (Iio r).image (x - ·) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, window, mem_image, sub_eq_iff_eq_add]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  rw [e, card_image_of_injective _ sub_right_injective, Fin.card_Iio]

end Windows

open Windows

/-- A finite set admits a simple regular r-uniform family of degree r. -/
theorem windows {V : Type} [DecidableEq V] (s : Finset V) {r : ℕ}
    (hr : 0 < r) (hs : r < s.card) :
    ∃ W : Finset (Finset V), (∀ u ∈ W, u ⊆ s ∧ u.card = r) ∧
      ∀ x ∈ s, (W.filter fun u => x ∈ u).card = r := by
  have : NeZero s.card := ⟨by omega⟩
  let e : Fin s.card ↪ V := s.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let b : Fin s.card := ⟨r, hs⟩
  let f : Fin s.card ↪ Finset V :=
    ⟨fun a => (window b a).map e, (map_injective e).comp (distinct hr)⟩
  refine ⟨univ.map f, ?_, ?_⟩
  · intro u hu
    obtain ⟨a, _, rfl⟩ := mem_map.mp hu
    change (window b a).map e ⊆ s ∧ ((window b a).map e).card = r
    constructor
    · intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (s.equivFin.symm i).property
    · rw [card_map, card_window]
  · intro x hx
    obtain ⟨i, hi⟩ := s.equivFin.symm.surjective ⟨x, hx⟩
    have he : e i = x := congrArg Subtype.val hi
    rw [← he, filter_map, card_map]
    refine Eq.trans (congrArg Finset.card (filter_congr ?_)) (frequency b i)
    intro a _
    exact mem_map' e

#print axioms windows

end Cover

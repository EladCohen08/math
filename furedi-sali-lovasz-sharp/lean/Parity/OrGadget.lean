import Parity.OrGadgetPad

/-! # Encoding positive OR clauses by uniform hypergraphs -/
namespace Toft
open Finset

namespace OrGadget
variable {V I : Type} [Fintype V] {r : ℕ}

private theorem pair (hr : 3 ≤ r) (x y : V) :
    Encodes r (2 * (r - 1)) (fun f => f y ≠ f x) := by
  classical
  have h := short (r := r) x {y, x} (by simp) (by
    have := card_insert_le y ({x} : Finset V)
    rw [card_singleton] at this
    omega)
  exact h.change le_rfl (by simp)

private theorem triple (hr : 3 ≤ r) (x y z : V) :
    Encodes r (2 * (r - 1)) (fun f => f x ≠ f z ∨ f y ≠ f z) := by
  classical
  have h := short (r := r) z {x, y, z} (by simp) (by
    have hy := card_insert_le y ({z} : Finset V)
    have hx := card_insert_le x ({y, z} : Finset V)
    rw [card_singleton] at hy
    omega)
  exact h.change le_rfl (by simp)

/-- Compress two literals to a single new literal. If both were the anchor color,
the triple forces the first auxiliary color away from it. The pair then forces
the new literal back to the anchor color. -/
private theorem step (a x y : Bool) (P : Prop) :
    (∃ b : Bool → Bool, ((x ≠ b false ∨ y ≠ b false) ∧ b true ≠ b false) ∧
      (b true ≠ a ∨ P)) ↔ x ≠ a ∨ y ≠ a ∨ P := by
  constructor
  · rintro ⟨b, ⟨h, hn⟩, h'⟩
    by_contra! hf
    have he : b true = !a := Bool.eq_not_of_ne (h'.resolve_right hf.2.2)
    have hb : b false = a := by
      rw [Bool.eq_not_of_ne (Ne.symm hn), he, Bool.not_not]
    simp [hb, hf.1, hf.2.1] at h
  · intro h
    by_cases hxy : x ≠ a ∨ y ≠ a
    · exact ⟨fun i => bif i then !a else a, ⟨hxy, by simp⟩, .inl (by simp)⟩
    · push Not at hxy
      exact ⟨fun i => bif i then a else !a, ⟨.inl (by simp [hxy.1]), by simp⟩,
        .inr (by simpa [hxy.1, hxy.2] using h)⟩

/-- Keep a distinguished literal `x` alongside the indexed literals. The index
map may identify any of them with one another or with the anchor. -/
theorem clause (hr : 3 ≤ r) (s : Finset I) (a x : V) (i : I → V) :
    Encodes r (4 * r * (s.card + 1))
      (fun f => f x ≠ f a ∨ ∃ j ∈ s, f (i j) ≠ f a) := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty =>
    apply (pair hr a x).change
    · simp
      omega
    · simp
  | @insert y s hy ih =>
    let u : V ⊕ Bool := Sum.inr false
    let v : V ⊕ Bool := Sum.inr true
    have gate := (triple hr (Sum.inl x) (Sum.inl (i y)) u).and (pair hr u v)
    have rest := ih (Sum.inl a) v (Sum.inl ∘ i)
    apply (gate.and rest).hide.change
    · rw [Fintype.card_bool, card_insert_of_notMem hy, Nat.mul_succ (4 * r) (s.card + 1)]
      omega
    · intro f
      simpa [u, v] using step (f a) (f x) (f (i y)) (∃ j ∈ s, f (i j) ≠ f a)

end OrGadget

/-- Every bounded family of anchored positive clauses admits a linear-size
extension by `r`-uniform edges. An empty clause gives an unsplit singleton. -/
theorem or_gadget (r : ℕ) (hr : 3 ≤ r) : ORGadget r := by
  intro V J _ _ a S len hlen
  have h (j : J) : OrGadget.Encodes r (32 * r * (len + 1))
      (fun f => ∃ i ∈ S j, f i ≠ f a) := by
    apply (OrGadget.clause hr (S j) a a id).change
    · exact Nat.mul_le_mul (Nat.mul_le_mul_right r (by decide : 4 ≤ 32))
        (Nat.add_le_add_right (hlen j) 1)
    · simp
  have all := OrGadget.combine h
  unfold OrGadget.Encodes at all
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all

end Toft

import Parity.Toft

/-! # Lovász's upper bound for critical uniform hypergraphs

Each edge gives a row of the incidence matrix on its codimension-one faces.
A colouring proper after deleting one edge gives face weights that annihilate
every other row and have nonzero pairing with the deleted row.
-/

namespace Toft
open Finset

variable {V : Type} [DecidableEq V]

/-- The arguments count the two colour classes on a face. -/
def weight (a b : ℕ) : ℚ :=
  (-1 : ℚ)^a * a.factorial * b.factorial

/-- Deleting a vertex of either colour gives two contributions that cancel
exactly when both colours occur on the original nonempty edge. -/
private lemma cancel_iff (a b : ℕ) (h : 0 < a + b) :
    (a : ℚ) * weight (a - 1) b + (b : ℚ) * weight a (b - 1) = 0 ↔
      0 < a ∧ 0 < b := by
  cases a <;> cases b
  · omega
  · simp [weight, Nat.factorial_ne_zero]
    positivity
  · simp [weight, Nat.factorial_ne_zero]
    positivity
  · simp only [Nat.succ_sub_one, Nat.succ_pos, and_self, iff_true, weight,
      Nat.factorial_succ, pow_succ]
    push_cast
    ring

def faceWeight (f : V → Bool) (s : Finset V) : ℚ :=
  weight (s.filter fun x => f x = true).card (s.filter fun x => f x ≠ true).card

lemma sum_faces_eq_zero_iff (f : V → Bool) (e : Finset V) (he : 0 < e.card) :
    (∑ x ∈ e, faceWeight f (e.erase x)) = 0 ↔ Split f e := by
  let p := fun x => f x = true
  let A := e.filter p
  let B := e.filter fun x => ¬p x
  have ha (x) (hx : x ∈ A) :
      faceWeight f (e.erase x) = weight (A.card - 1) B.card := by
    have hx' : x ∉ B := fun h => (mem_filter.mp h).2 (mem_filter.mp hx).2
    unfold faceWeight
    rw [filter_erase, filter_erase, card_erase_of_mem hx, erase_eq_of_notMem hx']
  have hb (x) (hx : x ∈ B) :
      faceWeight f (e.erase x) = weight A.card (B.card - 1) := by
    have hx' : x ∉ A := fun h => (mem_filter.mp hx).2 (mem_filter.mp h).2
    unfold faceWeight
    rw [filter_erase, filter_erase, card_erase_of_mem hx, erase_eq_of_notMem hx']
  have hn : 0 < A.card + B.card := by
    rwa [show A.card + B.card = e.card from card_filter_add_card_filter_not p]
  rw [← sum_filter_add_sum_filter_not e p, sum_congr rfl ha, sum_congr rfl hb,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, cancel_iff _ _ hn, card_pos, card_pos]
  simp only [A, B, p, Finset.Nonempty, mem_filter, Split]
  constructor
  · rintro ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩
    exact ⟨x, hx, y, hy, fun h => hyf (h.symm.trans hxt)⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    by_cases h : f x = true
    · exact ⟨⟨x, hx, h⟩, ⟨y, hy, fun h' => hxy (h.trans h'.symm)⟩⟩
    · exact ⟨⟨y, hy, by grind⟩, ⟨x, hx, h⟩⟩

/-- Every edge has a two-coloring making it the sole monochromatic edge.
The whole graph is allowed to have a proper two-coloring. -/
def Irredundant (r : ℕ) (E : Graph V) : Prop :=
  Uniform r E ∧ ∀ e ∈ E, ∃ f, ¬Split f e ∧ Proper (E.erase e) f

theorem Critical.irredundant {r : ℕ} {E : Graph V} (h : Critical r E) :
    Irredundant r E := by
  refine ⟨h.1,fun e he => ?_⟩
  obtain ⟨f,hf⟩ := h.2.2.2 e he
  refine ⟨f,fun hs => ?_,hf⟩
  apply h.2.2.1
  refine ⟨f,fun t ht => ?_⟩
  by_cases eq : t = e
  · exact eq.symm ▸ hs
  · exact hf t (mem_erase.mpr ⟨eq,ht⟩)

/-- The incidence argument only requires individual witnesses. -/
theorem Irredundant.lovasz {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {E : Graph V}
    (h : Irredundant (d+1) E) : E.card ≤ (Fintype.card V).choose d := by
  let D := ↥((univ : Finset V).powersetCard d)
  let face (e : E) (x : e.val) : D :=
    ⟨e.val.erase x, mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem x.property, h.1 e e.property, Nat.add_sub_cancel]⟩⟩
  let row (e : E) : Module.Dual ℚ (D → ℚ) := ∑ x : e.val, LinearMap.proj (face e x)
  have pairing (f : V → Bool) (e : E) :
      row e (fun s => faceWeight f s.val) = 0 ↔ Split f e.val := by
    rw [← sum_faces_eq_zero_iff f e.val (by rw [h.1 e e.property]; omega)]
    simp only [row, LinearMap.sum_apply, LinearMap.proj_apply, face]
    rw [sum_coe_sort e.val (fun x => faceWeight f (e.val.erase x))]
  have independent : LinearIndependent ℚ row := by
    refine Fintype.linearIndependent_iff.mpr fun c hc e => ?_
    obtain ⟨f,mono,hf⟩ := h.2 e e.property
    have eq := DFunLike.congr_fun hc (fun s => faceWeight f s.val)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at eq
    rw [sum_eq_single_of_mem e (mem_univ e) (by
      intro t _ ht
      have hs := hf t (mem_erase.mpr ⟨fun he => ht (Subtype.ext he), t.property⟩)
      rw [(pairing f t).mpr hs, mul_zero])] at eq
    exact (mul_eq_zero.mp eq).resolve_right (mt (pairing f e).mp mono)
  simpa only [D, Fintype.card_coe, Subspace.dual_finrank_eq, Module.finrank_pi,
    card_powersetCard, card_univ] using independent.fintype_card_le_finrank

theorem lovasz {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {E : Graph V}
    (h : Critical (d+1) E) : E.card ≤ (Fintype.card V).choose d :=
  h.irredundant.lovasz

end Toft
#print axioms Toft.lovasz

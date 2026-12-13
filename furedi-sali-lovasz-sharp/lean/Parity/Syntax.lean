import Parity.Basic

/-! # From literal syntax to equations, and back
Each parity in the circuit is an explicit sum of selected input bits plus
a constant. All forms, including constants and repetitions, are allowed.
A clause with fewer than k terms is padded with identically false literals.
-/
namespace Parity
open Finset
variable {ι : Type} {k s : ℕ} {A : Set (V ι)}

structure Literal (ι : Type) where
  bits : Finset ι
  offset : F

def Literal.eval (a : Literal ι) (x : V ι) : F :=
  (∑ i ∈ a.bits, x i) + a.offset

def Circuit (k s : ℕ) (A : Set (V ι)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : J → Fin k → Literal ι),
    Fintype.card J ≤ s ∧ ∀ x, x ∈ A ↔ ∀ j, ∃ t, (p j t).eval x = 1

lemma bit_cases (x : F) : x = 0 ∨ x = 1 := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact h x

lemma bit_one_iff (x : F) : x = 1 ↔ x ≠ 0 := by
  rcases bit_cases x with h|h <;> simp [h]

def Literal.lin (a : Literal ι) : V ι →ₗ[F] F :=
  ∑ i ∈ a.bits, LinearMap.proj i

def toFlat (q : Fin k → Literal ι) : Flat ι k :=
  ⟨LinearMap.pi (fun i => (q i).lin), fun i => -(q i).offset⟩

lemma toFlat_hit (q : Fin k → Literal ι) (x : V ι) :
    (toFlat q).hit x ↔ ∀ i, (q i).eval x = 0 := by
  simp only [Flat.hit, toFlat, funext_iff, LinearMap.pi_apply, Literal.lin,
    LinearMap.sum_apply,LinearMap.proj_apply,Literal.eval,eq_neg_iff_add_eq_zero]

theorem Cover.of_circuit (h : Circuit k s A) : Cover k s Aᶜ := by
  classical
  obtain ⟨J,inst,p,size,test⟩ := h
  refine ⟨J,inst,fun j => toFlat (p j),size,fun x => ?_⟩
  simp only [Set.mem_compl_iff, test, not_forall, not_exists, bit_one_iff,
    not_not, toFlat_hit]

variable [Fintype ι]

theorem linear_is_parity (L : V ι →ₗ[F] F) :
    ∃ S : Finset ι, ∀ x, L x = ∑ i ∈ S, x i := by
  classical
  let b := Pi.basisFun F ι
  refine ⟨univ.filter (fun i => L (b i) = 1), fun x => ?_⟩
  have h := congrArg L (b.sum_repr x)
  rw [← h, map_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  change x i * L (b i) = _
  rcases bit_cases (L (b i)) with he|he <;> simp [he]

theorem circuit_iff_cover : Circuit k s A ↔ Cover k s Aᶜ := by
  classical
  refine ⟨Cover.of_circuit,?_⟩
  rintro ⟨J,inst,P,size,test⟩
  choose bits hb using fun (j : J) (i : Fin k) =>
    linear_is_parity ((LinearMap.proj i).comp (P j).L)
  let q (j : J) (i : Fin k) : Literal ι := ⟨bits j i,-(P j).w i⟩
  have term (j : J) (i : Fin k) (x : V ι) :
      (q j i).eval x = 1 ↔ (P j).L x i ≠ (P j).w i := by
    rw [bit_one_iff]
    change (∑ u ∈ bits j i, x u) + -(P j).w i ≠ 0 ↔ _
    rw [← hb j i x, ← sub_eq_add_neg, sub_ne_zero]
    rfl
  refine ⟨J,inst,q,size, fun x => ?_⟩
  rw [← not_iff_not]
  change x ∈ Aᶜ ↔ _
  simp only [test, Flat.hit, funext_iff, not_forall, not_exists, term, not_not]

end Parity
#print axioms Parity.circuit_iff_cover

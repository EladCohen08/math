import Parity.PathBound

namespace PartitionPath
open Finset

/-- Definition 6 of Füredi and Sali on {0,...,n-1}.
A i is the first side of the prescribed partition. Its other side is E i \ A i.
The witnessing partition is C i and its complement. Neither side is required
to be nonempty. Injectivity imposes the simple hypergraph condition. -/
def Prescribed (n k t : ℕ) : Prop :=
  ∃ E A C : Fin t → Finset ℕ, Function.Injective E ∧
    (∀ i, E i ⊆ range n ∧ (E i).card = k ∧ C i ⊆ range n ∧ C i ∩ E i = A i) ∧
    ∀ j i, j < i → C i ∩ E j ≠ A j ∧ (range n \ C i) ∩ E j ≠ A j

def side (n : ℕ) (f : Paint) := (range n).filter fun x => f x = true

lemma side_iff {n : ℕ} {s : Edge} (hs : s ⊆ range n) (f g : Paint) :
    Matches s f g ↔ side n f ∩ s = side n g ∩ s ∨
      (range n \ side n f) ∩ s = side n g ∩ s := by
  constructor
  · rintro ⟨b,hb⟩
    cases b
    · left
      ext x
      by_cases hx : x ∈ s <;> simp [side,hx]
      simp [hb x hx]
    · right
      ext x
      by_cases hx : x ∈ s
      · simp [side,hx,hs hx,hb x hx]
      · simp [hx]
  rintro (h|h)
  · refine ⟨false,fun i hi => ?_⟩
    have e := Iff.of_eq (congrArg (fun S => i ∈ S) h)
    simp [side,hi,hs hi] at e
    simpa using e
  · refine ⟨true,fun i hi => ?_⟩
    have e := Iff.of_eq (congrArg (fun S => i ∈ S) h)
    simp [side,hi,hs hi] at e
    simpa using e

variable {n k t : ℕ}

theorem to_sets {R : List Row} (h : Critical n k R) : Prescribed n k R.length := by
  let E (i : Fin R.length) := (R.get i).set
  let C (i : Fin R.length) := side n (R.get i).paint
  refine ⟨E,fun i => C i ∩ E i,C,?_,?_,?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact ((List.pairwise_iff_get.mp h.2 i j lt).1 eq).elim
    · exact e
    exact ((List.pairwise_iff_get.mp h.2 j i gt).1 eq.symm).elim
  · intro i
    have hh := h.1 (R.get i) (List.get_mem _ _)
    exact ⟨hh.1,hh.2,filter_subset _ _,rfl⟩
  · intro j i lt
    have hh := h.1 (R.get j) (List.get_mem _ _)
    exact not_or.mp (mt (side_iff hh.1 _ _).mpr (List.pairwise_iff_get.mp h.2 j i lt).2)

theorem from_sets (h : Prescribed n k t) : ∃ R, Critical n k R ∧ R.length = t := by
  obtain ⟨E,A,C,inj,he,ho⟩ := h
  let f (i : Fin t) : Paint := fun x => decide (x ∈ C i)
  let r (i : Fin t) : Row := ⟨E i,f i,false,false⟩
  have eq (i) : side n (f i) = C i := by
    ext x
    simp [side,f]
    exact fun a => mem_range.mp ((he i).2.2.1 a)
  refine ⟨List.ofFn r,⟨?_,?_⟩,List.length_ofFn⟩
  · intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨(he i).1,(he i).2.1⟩
  · have pair (i j : Fin t) (lt : i < j) : Before (r i) (r j) := by
      refine ⟨fun e => (ne_of_lt lt) (inj e),?_⟩
      change ¬ Matches (E i) (f j) (f i)
      rw [side_iff (he i).1,eq,eq,(he i).2.2.2]
      exact not_or.mpr (ho i j lt)
    apply List.pairwise_iff_get.mpr
    intro i j lt
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    exact pair _ _ lt

theorem prescribed_upper (hk : 1 ≤ k) (h : Prescribed n k t) : t ≤ bound n k := by
  obtain ⟨R,hR,rfl⟩ := from_sets h
  exact upper hk hR

/-- Exact maximum for simple, uniform partition-critical hypergraphs. -/
theorem exact_maximum (hk : 1 ≤ k) (hn : 2^(k-1) + (k-1) ≤ n) :
    IsGreatest {t : ℕ | Prescribed n k t} (∑ d ∈ range k, (n-1).choose d) := by
  obtain ⟨R,hR,hr⟩ := attain n k hk hn
  exact ⟨show Prescribed n k (bound n k) from hr ▸ to_sets hR,
    fun _ h => prescribed_upper hk h⟩

noncomputable def maximum (n k : ℕ) := sSup {t : ℕ | Prescribed n k t}

theorem value (hk : 1 ≤ k) (hn : 2^(k-1) + (k-1) ≤ n) :
    maximum n k = bound n k := (exact_maximum hk hn).csSup_eq

/-- Failure of the proposed asymptotic lower bound, for each k ≥ 4. -/
theorem conjecture14_false (hk : 4 ≤ k) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n : ℝ)^(k-4) ≤ (bound n k : ℝ) - maximum n k := by
  rintro ⟨c,hc,N,h⟩
  let n := N + 2^(k-1) + (k-1)
  have hn : 2^(k-1) + (k-1) ≤ n := by unfold n; omega
  have hp : 0 < n := by unfold n; positivity
  have hi := h n ((Nat.le_add_right N _).trans (Nat.le_add_right _ _))
  rw [value (by omega) hn,sub_self] at hi
  exact (not_lt.mpr hi) (by positivity)

end PartitionPath

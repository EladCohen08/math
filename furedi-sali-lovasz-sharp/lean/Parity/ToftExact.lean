import Parity.ToftCounts
/-! # Matching the proper-subhypergraph definition and filling the order gaps -/
namespace Toft
open Finset Filter Topology

/-- The subgraph with vertex set S and edge family F is proper if at least
one of the two sets is strictly smaller. A coloring of S can be extended
arbitrarily off S. -/
def ThreeCritical {V : Type} [Fintype V] (r : ℕ) (E : Graph V) : Prop :=
  Uniform r E ∧ (¬ ∃ f, Proper E f) ∧
    ∀ (S : Finset V) (F : Graph V), F ⊆ E → (∀ e ∈ F, e ⊆ S) →
      (S ≠ univ ∨ F ≠ E) → ∃ f, Proper F f

theorem critical_iff {V : Type} [Fintype V] [DecidableEq V] {E : Graph V} {r : ℕ} :
    Critical r E ↔ ThreeCritical r E := by
  constructor
  · rintro ⟨hu, cover, no, del⟩
    refine ⟨hu, no, fun S F sub onS ne => ?_⟩
    have diff : ¬ E ⊆ F := by
      intro h
      have eq := Subset.antisymm sub h
      apply ne.elim _ (fun hn => hn eq)
      intro hn
      apply hn
      apply eq_univ_of_forall
      intro x
      obtain ⟨e, he, hx⟩ := cover x
      exact onS e (h he) hx
    obtain ⟨e,he,hf⟩ := not_subset.mp diff
    obtain ⟨f,h⟩ := del e he
    exact ⟨f,fun t ht => h t (mem_erase.mpr ⟨fun eq => hf (eq ▸ ht),sub ht⟩)⟩
  · rintro ⟨hu, no, all⟩
    refine ⟨hu, fun x => ?_, no, fun e he => ?_⟩
    · by_contra! h
      apply no
      apply all (univ.erase x) E Subset.rfl _ (.inl (by simp))
      exact fun e he y hy => mem_erase.mpr ⟨fun eq => h e he (eq ▸ hy), mem_univ _⟩
    · exact all univ (E.erase e) (erase_subset _ _) (fun _ _ => subset_univ _)
        (.inr (fun eq => notMem_erase e E (eq.symm ▸ he)))

def CanAdd (d a : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {E : Graph V}, Critical (d+1) E →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : Graph W),
      Critical (d+1) G ∧ Fintype.card W = Fintype.card V + a ∧ E.card ≤ G.card

lemma add_both {d a b : ℕ} (h : CanAdd d a) (g : CanAdd d b) : CanAdd d (a+b) := by
  intro V _ _ E he
  obtain ⟨W, _, _, G, hg, sz, m⟩ := h he
  obtain ⟨U, i, j, F, hf, s, k⟩ := g hg
  exact ⟨U, i, j, F, hf, by omega, m.trans k⟩

lemma add_times {d a : ℕ} (h : CanAdd d a) (k : ℕ) : CanAdd d (a*k) := by
  induction k with
  | zero =>
    intro V i j E he
    exact ⟨V, i, j, E, he, by simp, le_rfl⟩
  | succ k ih => rw [Nat.mul_succ]; exact add_both ih h

lemma add_large {d a : ℕ} (ha : 0 < a) (h : CanAdd d a) (g : CanAdd d (a+1))
    (k : ℕ) (hk : a*a ≤ k) : CanAdd d k := by
  have hq := (Nat.le_div_iff_mul_le ha).mpr hk
  have hr := Nat.mod_lt k ha
  have eq : a*(k/a-k%a) + (a+1)*(k%a) = k := by
    rw [Nat.mul_sub, Nat.add_mul, one_mul, ← add_assoc,
      Nat.sub_add_cancel (Nat.mul_le_mul_left _ (by omega : k%a ≤ k/a))]
    exact Nat.div_add_mod _ _
  rw [← eq]
  intro V _ _ E he
  exact add_both (add_times h (k/a-k%a)) (add_times g (k%a)) he

theorem dense_of_padding {d : ℕ} (hd : 2 ≤ d) (p : CanAdd d (2*d))
    (q : CanAdd d (2*d+1)) : Dense d (fun n => maximum n (d+1)) := by
  intro b hb
  obtain ⟨c,hc⟩ := transversals d b hd hb
  refine ⟨c + (2*d)*(2*d), fun u hu n hn => ?_⟩
  obtain ⟨V, _, _, E, he, _, high, edges⟩ := hc u hu
  have gap : (2*d)*(2*d) ≤ n - Fintype.card V := by
    rw [Nat.add_mul] at hn
    have := Nat.le_mul_of_pos_right ((2*d)*(2*d)) hu
    omega
  obtain ⟨W, _, _, G, hg, sz, count⟩ := add_large (by omega) p q _ gap he
  have : 0 < (2*d)*(2*d) := by positivity
  have h := le_maximum hg
  rw [show Fintype.card W = n by omega] at h
  exact edges.trans (count.trans h)

end Toft
#print axioms Toft.critical_iff

import Parity.Pad
import Parity.ToftExact

/-! # The sharp asymptotic for every fixed uniformity r ≥ 3 -/
namespace Toft
open Filter Topology

/-- Toft's maximum, with 0 used only when the class is empty. -/
theorem maximum_spec {n r : ℕ} (hr : 3 ≤ r) (m : ℕ) :
    m ≤ maximum n r ↔ m = 0 ∨
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Graph V),
        Fintype.card V = n ∧ ThreeCritical r E ∧ m ≤ E.card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  constructor
  · intro h
    rcases maximum_mem n d with hz | ⟨V, i, j, E, hn, he, eq⟩
    · exact .inl (Nat.eq_zero_of_le_zero (h.trans hz.le))
    exact .inr ⟨V, i, j, E, hn, critical_iff.mp he, h.trans eq.ge⟩
  · rintro (rfl | ⟨V, i, j, E, rfl, he, h⟩)
    · exact Nat.zero_le _
    exact h.trans (le_maximum (critical_iff.mpr he))

theorem dense {d : ℕ} (hd : 2 ≤ d) : Dense d (fun n => maximum n (d+1)) := by
  apply dense_of_padding hd
  · intro V _ _ E h
    exact pad_step hd h _ (.inl rfl)
  · intro V _ _ E h
    exact pad_step hd h _ (.inr rfl)

/-- The full limit, with the order of the vertex set exactly n. -/
theorem toft_limit (r : ℕ) (hr : 3 ≤ r) :
    Tendsto (fun n : ℕ => (maximum n r : ℝ) / (n.choose (r-1) : ℝ)) atTop (𝓝 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hd : 2 ≤ d := by omega
  exact dense_limit hd (dense hd) (fun n => maximum_le n d)

/-- The question just after Theorem 5 of Füredi and Sali (2012). -/
theorem furedi_sali (r : ℕ) (hr : 3 ≤ r) :
    limsup (fun n : ℕ => (maximum n r : ℝ) / (n.choose (r-1) : ℝ)) atTop = 1 :=
  (toft_limit r hr).limsup_eq

/-- Direct statement without a maximum, using all proper subhypergraphs. -/
theorem near_lovasz (r : ℕ) (hr : 3 ≤ r) (a : ℝ) (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Graph V),
      Fintype.card V = n ∧ ThreeCritical r E ∧ a * (n.choose (r-1):ℝ) < E.card := by
  filter_upwards [eventually_ge_atTop (r-1),
    (toft_limit r hr).eventually (lt_mem_nhds (max_lt ha zero_lt_one))] with n hn h
  have pos : (0:ℝ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos hn
  have gt := (lt_div_iff₀ pos).mp h
  have p : 0 < maximum n r := by
    have h₀ := lt_of_le_of_lt (mul_nonneg (le_max_right a 0) pos.le) gt
    exact_mod_cast h₀
  obtain ⟨V,i,j,E,sz,he,ge⟩ :=
    ((maximum_spec (n := n) hr _).mp le_rfl).resolve_left p.ne'
  exact ⟨V,i,j,E,sz,he,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) pos.le)
    (lt_of_lt_of_le gt (Nat.cast_le.mpr ge))⟩

end Toft
#print axioms Toft.maximum_spec
#print axioms Toft.toft_limit
#print axioms Toft.furedi_sali
#print axioms Toft.near_lovasz

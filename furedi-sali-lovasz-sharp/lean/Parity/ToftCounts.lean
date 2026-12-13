import Parity.Lovasz
import Parity.Many
import Parity.OrGadget
import Parity.Limit

/-! # Toft's maximum, counting only graphs with no isolated vertices -/
namespace Toft
open Filter Topology
noncomputable section

def sizes (n r : ℕ) : Set ℕ := {m | m = 0 ∨
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (E : Graph V),
    Fintype.card V = n ∧ Critical r E ∧ E.card = m}

def maximum (n r : ℕ) : ℕ := sSup (sizes n r)

lemma sizes_le {n d m : ℕ} (hm : m ∈ sizes n (d+1)) : m ≤ n.choose d := by
  rcases hm with rfl | ⟨V, _, _, E, rfl, h, rfl⟩
  · exact Nat.zero_le _
  exact lovasz h

theorem maximum_le (n d : ℕ) : maximum n (d+1) ≤ n.choose d :=
  csSup_le (show (sizes n (d+1)).Nonempty from ⟨0, .inl rfl⟩) fun _ h => sizes_le h

theorem le_maximum {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} {E : Graph V}
    (h : Critical (d+1) E) : E.card ≤ maximum (Fintype.card V) (d+1) :=
  le_csSup (show BddAbove (sizes (Fintype.card V) (d+1)) from
    ⟨_, fun _ hm => sizes_le hm⟩) (.inr ⟨V, inferInstance, inferInstance, E, rfl, h, rfl⟩)

theorem maximum_mem (n d : ℕ) : maximum n (d+1) ∈ sizes n (d+1) :=
  Nat.sSup_mem (show (sizes n (d+1)).Nonempty from ⟨0, .inl rfl⟩)
    ⟨_, fun _ h => sizes_le h⟩

theorem transversals (d b : ℕ) (hd : 2 ≤ d) (hb : d ≤ b) : Many d b :=
  many d b hd hb (or_gadget _ (by omega))

/-- Every sufficiently large order admits the lower bound from word length u. -/
def Dense (d : ℕ) (M : ℕ → ℕ) : Prop := ∀ b, d ≤ b →
  ∃ c : ℕ, ∀ u : ℕ, 1 ≤ u → ∀ n, b*u^d + c*u ≤ n → b.choose d * (u^d)^d ≤ M n

private lemma growth {b c d : ℕ} (hd : 2 ≤ d) :
    Tendsto (fun u : ℕ => ((b * (u+1)^d + c*(u+1) : ℕ) : ℝ) / (u:ℝ)^d)
      atTop (𝓝 (b:ℝ)) := by
  have h₁ : Tendsto (fun u : ℕ => ((u:ℝ) + 1) / (u:ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun u : ℕ => 1 / (u:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply (show Tendsto (fun u : ℕ => 1 + 1 / (u:ℝ)) atTop (𝓝 1) by
      simpa using h.const_add 1).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with u hu
    rw [add_div, div_self (by positivity : (u:ℝ) ≠ 0)]
  have h₂ : Tendsto (fun u : ℕ => (c:ℝ) / (u:ℝ)^(d-1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by omega : d-1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h := ((h₁.pow d).const_mul (b:ℝ)).add (h₂.mul h₁)
  simp only [one_pow, mul_one, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with u hu
  push_cast
  rw [div_pow, ← mul_div_assoc, div_mul_div_comm, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ d), ← add_div]

private lemma dense_lower {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ} (hm : Dense d M)
    {a : ℝ} (ha : a < 1 / (d.factorial : ℝ)) :
    ∀ᶠ n : ℕ in atTop, a < (M n : ℝ) / (n:ℝ)^d := by
  obtain ⟨b,hb,ab⟩ := ((eventually_ge_atTop d).and
    ((Parity.choose_limit d).eventually (lt_mem_nhds ha))).exists
  obtain ⟨c,hc⟩ := hm b hb
  have bp : 0 < b := by omega
  have lim := (tendsto_const_nhds (x := (b.choose d:ℝ))).div
    ((growth (b := b) (c := c) hd).pow d) (by positivity)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (lim.eventually (lt_mem_nhds ab))
  filter_upwards [eventually_ge_atTop (b*(U+1)^d+c*(U+1)), eventually_ge_atTop (U+1)]
    with n hn hn'
  let P : ℕ → Prop := fun u => b*u^d + c*u ≤ n
  let inst : DecidablePred P := fun _ => Nat.decLe _ _
  let u := Nat.findGreatest P n
  have hu : U+1 ≤ u := Nat.le_findGreatest (P := P) hn' hn
  have lower := hc u (by omega) n (Nat.findGreatest_spec (P := P) hn' hn)
  have upper : n < b*(u+1)^d + c*(u+1) := by
    by_contra! h
    have hle : u+1 ≤ n := calc
      _ ≤ (u+1)^d := Nat.le_self_pow (by omega) _
      _ ≤ b*(u+1)^d := Nat.le_mul_of_pos_left _ bp
      _ ≤ n := by omega
    exact Nat.findGreatest_is_greatest (P := P) (show u < u+1 by omega) hle h
  have hu' : 0 < u := by omega
  have hn'' : 0 < n := by omega
  have h := hU u (by omega)
  simp only [Pi.div_apply] at h
  rw [div_pow, div_div_eq_mul_div] at h
  refine h.trans_le ?_
  have cast : (b.choose d : ℝ) * ((u:ℝ)^d)^d ≤ (M n : ℝ) := by exact_mod_cast lower
  have bd : (n:ℝ) ≤ ((b*(u+1)^d + c*(u+1) : ℕ):ℝ) := by exact_mod_cast upper.le
  gcongr

theorem dense_limit {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ} (hm : Dense d M)
    (upper : ∀ n, M n ≤ n.choose d) :
    Tendsto (fun n : ℕ => (M n : ℝ) / (n.choose d:ℝ)) atTop (𝓝 1) := by
  have scaled : Tendsto (fun n : ℕ => (M n : ℝ) / (n:ℝ)^d) atTop
      (𝓝 (1 / (d.factorial:ℝ))) := by
    refine tendsto_order.2 ⟨fun _ ha => dense_lower hd hm ha, ?_⟩
    intro a ha
    filter_upwards [(Parity.choose_limit d).eventually (gt_mem_nhds ha)] with n he
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (upper n))
      (by positivity)) he
  have pos : 1 / (d.factorial:ℝ) ≠ 0 := by positivity
  have h := scaled.div (Parity.choose_limit d) pos
  rw [div_self pos] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_div_div_cancel_right₀ (by positivity : (n : ℝ)^d ≠ 0) _ _

end
end Toft

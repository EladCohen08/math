import Covers.Trace
import Covers.Cost
import Covers.Rate

/-!
# Lifting an economical cover of small rank to large rank

PartialCover is an explicit hypothesis, specialized to rank r and degree D*r.
Sharp.low_rank in Main.lean proves this for 4r ≤ log D.
-/
namespace Cover
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {H : E → Finset V} {D k r : ℕ} {C : ℝ}

private theorem lift_trace (h : Linear H D k) (hr : 2 ≤ r)
    (input : PartialCover V E r (D*r) C) (b : E → Bool) :
    ∃ J : Finset E, Covers H J ∧
      (J.card : ℝ) ≤ (chosen b).card + ((short H b r).card : ℝ) +
        C*(residual (inc H) b univ).card/r := by
  let T := residual (inc H) b univ
  obtain ⟨L,hL,hl⟩ := trace_cover h hr input T
  refine ⟨(chosen b ∪ short H b r) ∪ L,?_,?_⟩
  · intro x
    by_cases hx : x ∈ T
    · by_cases long : ∀ e, x ∈ H e → r < (H e ∩ T).card
      · obtain ⟨e,he,hx'⟩ := hl x hx long
        exact ⟨e,mem_union_right _ he,hx'⟩
      push Not at long
      obtain ⟨e,he,small⟩ := long
      have kept_e : b e = true := (mem_filter.mp hx).2 e (mem_filter.mpr ⟨mem_univ _,he⟩)
      have sub : residual (fun v => (inc H v).erase e) b (H e) ⊆ H e ∩ T := by
        intro v hv
        obtain ⟨hv,hv'⟩ := mem_filter.mp hv
        refine mem_inter.mpr ⟨hv,mem_filter.mpr ⟨mem_univ _,fun f hf => ?_⟩⟩
        by_cases eq : f = e
        · rwa [eq]
        exact hv' f (mem_erase.mpr ⟨eq,hf⟩)
      have ee : e ∈ short H b r := mem_filter.mpr ⟨mem_univ _,(card_le_card sub).trans small⟩
      exact ⟨e,mem_union_left _ (mem_union_right _ ee),he⟩
    · simp only [T, residual, mem_filter, mem_univ, true_and] at hx
      push Not at hx
      obtain ⟨e,he,be⟩ := hx
      have ee : e ∈ chosen b := mem_filter.mpr ⟨mem_univ _,by simpa using be⟩
      exact ⟨e,mem_union_left _ (mem_union_left _ ee),(mem_filter.mp he).2⟩
  · have nat := (card_union_le (chosen b ∪ short H b r) L).trans
      (Nat.add_le_add (card_union_le (chosen b) (short H b r)) (le_refl _))
    exact (show ((↑((chosen b ∪ short H b r) ∪ L).card : ℝ)) ≤
      (chosen b).card + ((short H b r).card : ℝ) + L.card by exact_mod_cast nat).trans
        (add_le_add_right hL _)

/-- The finite transfer bound with a free thinning parameter. -/
theorem transfer (h : Linear H D k) (hr : 2 ≤ r)
    (input : PartialCover V E r (D*r) C)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∃ J : Finset E, Covers H J ∧
    (J.card : ℝ) ≤ (Fintype.card E : ℝ)*(1-t + (r:ℝ)*2^r*(1-t^(D-1)/2)^k)
      + C*Fintype.card V*t^D/r := by
  obtain ⟨b,hb⟩ := cost h hr ht hu C
  obtain ⟨J,cover,le⟩ := lift_trace h hr input b
  exact ⟨J,cover,le.trans hb⟩

/-- Section 6, first question, in the previously missing range. The
small-rank partial-cover theorem is the only mathematical input. -/
theorem economical (h : Linear H D k) (hD : 2 ≤ D) (hr : 2 ≤ r)
    (hlo : 4*(r:ℝ) ≤ Real.log D) (hhi : Real.log D ≤ 8*(r:ℝ))
    (hk : 100*Real.log D ≤ (k:ℝ)) (hC : 0 ≤ C)
    (input : PartialCover V E r (D*r) C) :
    ∃ J : Finset E, Covers H J ∧
      (k:ℝ)*J.card ≤ (Fintype.card V : ℝ)*(Real.log ((k:ℝ)/Real.log D) + 1 + 800*C) := by
  obtain ⟨t,ht,hcost⟩ := rate hD hr hlo hhi hk hC
  obtain ⟨J,c,hj⟩ := transfer h hr input ht.1 ht.2
  refine ⟨J,c,?_⟩
  have e : (Fintype.card E:ℝ)*k = (Fintype.card V:ℝ)*D := by exact_mod_cast h.count.symm
  have pos : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  refine (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg k)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hcost
    (Nat.cast_nonneg (Fintype.card V)))
  rw [mul_add, mul_left_comm (k:ℝ) (Fintype.card E:ℝ), ← mul_assoc (Fintype.card E:ℝ), e]
  have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  field_simp

end Cover

#print axioms Cover.transfer
#print axioms Cover.economical

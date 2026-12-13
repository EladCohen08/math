import Covers.Run
import Covers.Finish
import Covers.Partial
import Covers.Complete
import Covers.Projection
import Covers.AllRanks

/-!
# Economical covers without a covering theorem as a hypothesis

The multistage procedure proves a low-rank fractional covering result.
Completion and projection supply the partial-cover input required for
the large-rank argument. The final theorem uses only finite incidence
hypotheses, the two integer lower bounds and ordinary mathematics.
-/

namespace Sharp
open Real Finset

variable {V : Type} [Fintype V] [DecidableEq V] {k D : ℕ} {δ : ℝ}

/-- Exact degree one, rank k, and pair weights at most exp(-4k) suffice. -/
theorem weighted (F : Frame V k δ) (hk : 1 ≤ k) (hd : 0 ≤ δ)
    (h : δ ≤ exp (-4*(k:ℝ))) :
    ∃ J : Family V, (∀ A ∈ J, 0 < F.w A) ∧
      (J.card : ℝ) ≤ 100*Fintype.card V/k ∧ ∀ x, ∃ A ∈ J, x ∈ A := by
  by_cases big : 100 ≤ k
  · obtain ⟨γ,d,⟨s⟩,bound⟩ := schedule F big hd h
    obtain ⟨J,j,cov,full⟩ := finish F s
    exact ⟨J,j,cov.trans (bound.trans (by gcongr; norm_num)),full⟩
  obtain ⟨J,j,hj,full⟩ := trivial_cover F
  refine ⟨J,j,?_,full⟩
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < k from hk)),mul_comm]
  have : (k:ℝ) ≤ 100 := by exact_mod_cast (le_of_not_ge big)
  gcongr

omit [Fintype V] in
theorem low_rank {E : Type} [Fintype E] {r : ℕ} (hd : 2 ≤ D)
    (hr : 2 ≤ r) (lo : 4*(r:ℝ) ≤ log D) :
    Cover.PartialCover V E r (D*r) 100 := by
  apply partial_of_weighted hd hr
  intro X fx dx w pos rank sub low
  obtain ⟨m,hm,F,hproj⟩ := complete hd hr w pos rank sub low
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have small : 1/(D:ℝ) ≤ exp (-4*(r:ℝ)) := by
    rw [one_div,← exp_log hp, ← exp_neg]
    apply exp_le_exp.mpr
    linarith
  obtain ⟨J,hJ,size,full⟩ := weighted F (by omega) (by positivity) small
  exact project hm w J size full (fun A ha => hproj A (hJ A ha))

/-- ABKV §6, first question, upper bound for all D,k ≥ 2.
For any finite D-regular linear k-uniform hypergraph there exists
an edge cover of normalized size at most log(2 + k/log D) + O(1). -/
theorem economical_cover {E : Type} [Fintype E] [DecidableEq E] {H : E → Finset V}
    (h : Cover.Linear H D k) (hd : 2 ≤ D) (hk : 2 ≤ k) :
    ∃ J : Finset E, Cover.Covers H J ∧ (k:ℝ)*J.card ≤
      (Fintype.card V:ℝ) * min (D:ℝ) (log (2 + (k:ℝ)/log D) + exp 8 + 80001) := by
  obtain ⟨J,hj,size⟩ := Cover.all_ranks h hd hk (by norm_num : (0:ℝ) ≤ 100)
    (fun _ hr lo => low_rank hd hr lo)
  rw [show log (2 + (k:ℝ)/log D) + exp 8 + 1 + 800*100 =
      log (2 + (k:ℝ)/log D) + exp 8 + 80001 by ring] at size
  exact ⟨J,hj,size⟩
end Sharp

#print axioms Sharp.weighted
#print axioms Sharp.low_rank
#print axioms Sharp.economical_cover

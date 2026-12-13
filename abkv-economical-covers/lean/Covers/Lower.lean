import Covers.Light
import Covers.SplitGrid
import Covers.Avoid
import Covers.CountSets
import Covers.LowerRate

/-!
# A finite lower bound from random splits of grid lines

For every fixed choice of D and k a grid of side 2D in dimension k
suffices. The counting argument takes place in a finite product of
families of D-subsets. All outcomes give linear incidence structures.
-/
namespace Sharp
open Finset Real
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
  {D k a : ℕ} {H : I → Finset X}

theorem exists_split [Nonempty X] (h : Cover.Linear H k (2*D))
    (hd : 2 ≤ D) (ha : 1 ≤ a) (cap : 2*a ≤ D)
    (gap : (4+(a:ℝ)*log D)*(4:ℝ)^a < k) :
    ∃ A : I → Finset X, (∀ i, A i ⊆ H i) ∧ (∀ i, (A i).card = D) ∧
      ∀ J : Finset X, (∀ i, ¬Disjoint J (A i)) → a*Fintype.card X ≤ 4*D*J.card := by
  let B := fun i => (H i).powersetCard D
  let Ω := Fintype.piFinset B
  let bad := fun J : Finset X => Fintype.piFinset
    (fun i => (B i).filter fun u => ¬Disjoint J u)
  let S := (univ : Finset (Finset X)).filter (fun J => 4*D*J.card ≤ a*Fintype.card X)
  let p := (1/4:ℝ)^a
  let t := exp (-((Fintype.card I:ℝ)/2)*p)
  have hp : 0 < p := by unfold p; positivity
  have ht : 0 < t := exp_pos _
  have many : (0:ℝ) < Ω.card := by
    unfold Ω
    rw [Fintype.card_piFinset, Nat.cast_prod]
    apply prod_pos
    intro i _
    exact_mod_cast card_pos.mpr (powersetCard_nonempty.mpr
      (show D ≤ (H i).card by rw [h.size]; omega))
  have local_bound (J) (small : J ∈ S) : ((bad J).card:ℝ) ≤ Ω.card * t := by
    let T := light H J a
    have half : (Fintype.card I:ℝ) ≤ 2 * (T.card:ℝ) := by
      exact_mod_cast light_size h hd ha J (mem_filter.mp small).2
    have prod_bound : (∏ i : I, if i ∈ T then exp (-p) else 1) ≤ t := by
      rw [prod_ite_mem univ T (fun _ => exp (-p)), univ_inter, prod_const, ← exp_nat_mul]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right half hp.le]
    unfold bad Ω
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Nat.cast_prod, Nat.cast_prod]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left prod_bound (by positivity))
    rw [← prod_mul_distrib]
    apply prod_le_prod₀ (by intros; positivity)
    intro i _
    split
    · rename_i hi
      have smalli : (H i ∩ J).card ≤ a := (mem_filter.mp hi).2
      exact (avoid (H i) J (h.size i) cap smalli).trans
        (mul_le_mul_of_nonneg_left (show 1-p ≤ exp (-p) by
          linarith only [add_one_le_exp (-p)]) (by positivity))
    · rw [mul_one]
      exact_mod_cast card_filter_le _ _
  have rare : ((S.biUnion bad).card:ℝ) < Ω.card := by
    calc
      _ ≤ ((∑ J ∈ S, (bad J).card : ℕ):ℝ) := by exact_mod_cast card_biUnion_le
      _ = ∑ J ∈ S, ((bad J).card:ℝ) := by rw [Nat.cast_sum]
      _ ≤ S.card * ((Ω.card:ℝ) * t) := by
        simpa only [nsmul_eq_mul] using
          sum_le_card_nsmul S (fun J => ((bad J).card:ℝ)) _ local_bound
      _ = (Ω.card:ℝ) * (S.card * t) := by ring
      _ < _ := by
        apply mul_lt_of_lt_one_right many
        exact (mul_le_mul_of_nonneg_right (count_sets (X:=X) (a:=a) hd) ht.le).trans_lt
          (exponent_gap Fintype.card_pos hd h.count gap)
  obtain ⟨A,hA,good⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.biUnion bad).card < Ω.card by exact_mod_cast rare)
  have spec (i) : A i ⊆ H i ∧ (A i).card = D :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hA i)
  refine ⟨A, fun i => (spec i).1, fun i => (spec i).2, fun J hits => ?_⟩
  by_contra! small
  exact good (mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨mem_univ _,small.le⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp hA i,hits i⟩⟩)

theorem hard_grid (hd : 2 ≤ D) (hk : 2 ≤ k) (ha : 1 ≤ a) (cap : 2*a ≤ D)
    (gap : (4+(a:ℝ)*log D)*(4:ℝ)^a < k) :
    ∃ G : Cover.Instance D k, ∀ J : Finset G.E, Cover.Covers G.H J →
      a * Fintype.card G.V ≤ 4*k*J.card := by
  obtain ⟨B⟩ := Cover.grid hk (show 2 ≤ 2*D by omega)
  obtain ⟨A,sub,size,hard⟩ := exists_split B.prop hd ha cap gap
  obtain ⟨G,hG,hits⟩ := split_grid B.prop A sub size
  obtain ⟨x⟩ := B.nv
  obtain ⟨e,_⟩ := B.prop.exists_edge (by omega) x
  let : Nonempty B.E := ⟨e⟩
  refine ⟨{ V := B.E × Bool, E := B.V, H := G, prop := hG }, ?_⟩
  change ∀ J : Finset B.V, Cover.Covers G J → a*Fintype.card (B.E × Bool) ≤ 4*k*J.card
  intro J hJ
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D by omega)
  calc
    _ = a * (Fintype.card (B.E × Bool) * D) := by ring
    _ = a * (Fintype.card B.V * k) := by rw [hG.count]
    _ = a * Fintype.card B.V * k := by ring
    _ ≤ 4*D*J.card*k := Nat.mul_le_mul_right _ (hard J (hits J hJ))
    _ = _ := by ring

/-- ABKV §6, first question, matching lower bound for each pair of parameters. -/
theorem lower_bound (hd : 2 ≤ D) (hk : 2 ≤ k) :
    ∃ G : Cover.Instance D k, ∀ J : Finset G.E, Cover.Covers G.H J →
      min (D:ℝ) (log (2+(k:ℝ)/log D)) * Fintype.card G.V ≤ 64 * ((k:ℝ)*J.card) := by
  let L := min (D:ℝ) (log (2+(k:ℝ)/log D))
  have ex : ∃ a : ℕ, L ≤ 16*(a:ℝ) ∧ ∃ G : Cover.Instance D k,
      ∀ J : Finset G.E, Cover.Covers G.H J → a * Fintype.card G.V ≤ 4*k*J.card := by
    by_cases big : 16 ≤ L
    · obtain ⟨a,ha,small,large,cond⟩ := Cover.lower_rate hd hk big
      have cap : 8*a ≤ D := by exact_mod_cast small
      exact ⟨a,large,hard_grid hd hk ha (by omega) cond⟩
    · obtain ⟨G⟩ := Cover.grid hd hk
      refine ⟨1,by simpa using (le_of_not_ge big),G,fun J hj => ?_⟩
      have sub : (univ : Finset G.V) ⊆ J.biUnion G.H := by
        intro x _
        exact mem_biUnion.mpr (hj x)
      have cnt : Fintype.card G.V ≤ k * J.card := by
        simpa [G.prop.size, Nat.mul_comm] using (card_le_card sub).trans card_biUnion_le
      rw [one_mul,mul_assoc]
      omega
  obtain ⟨a,ha,G,hG⟩ := ex
  refine ⟨G,fun J hj => ?_⟩
  calc
    _ ≤ 16*(a:ℝ) * Fintype.card G.V := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
    _ = 16 * ((a:ℝ) * Fintype.card G.V) := mul_assoc _ _ _
    _ ≤ 16 * (4*(k:ℝ)*J.card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hG J hj) (by norm_num)
    _ = _ := by ring
end Sharp
#print axioms Sharp.exists_split
#print axioms Sharp.hard_grid
#print axioms Sharp.lower_bound

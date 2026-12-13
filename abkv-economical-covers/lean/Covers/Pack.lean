import Covers.Pad
import Covers.Main
import Covers.Cut

/-! # Covering residual sets with weights supported on arbitrary sizes -/
namespace Sharp
open Finset Real
noncomputable section
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {D r : ℕ}

theorem full_points (hd : 2 ≤ D) (hr : 2 ≤ r) (lo : 4*(r:ℝ) ≤ log D)
    (w : Weight V) (pos : ∀ A, 0 ≤ w A) (rank : ∀ A, 0 < w A → A.card = r)
    (sub : ∀ x, deg w x ≤ 1) (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ)) :
    ∃ J : Family V, (∀ A ∈ J, 0 < w A) ∧
      (J.card:ℝ) ≤ 100 * Fintype.card V / r ∧
      ∀ x, deg w x = 1 → ∃ A ∈ J, x ∈ A := by
  obtain ⟨m,hm,F,hproj⟩ := complete hd hr w pos rank sub low
  have dp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have small : 1/(D:ℝ) ≤ exp (-4*(r:ℝ)) := by
    rw [one_div,← exp_log dp, ← exp_neg]
    apply exp_le_exp.mpr
    linarith
  obtain ⟨J,hJ,size,full⟩ := weighted F (by omega) (by positivity) small
  exact project hm w J size full (fun A ha => hproj A (hJ A ha))

/-- Work on T itself, so that vertices already covered incur no charge. -/
theorem pieces_on (hr : 2 ≤ r) (w : Weight V) (pos : ∀ A, 0 ≤ w A)
    (reg : ∀ x, deg w x = 1) (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ))
    (T : Finset V) :
    ∃ v : Weight ↥T, (∀ A, 0 ≤ v A) ∧
      (∀ A, 0 < v A → A.card ≤ r ∧ ∃ B, 0 < w B ∧ ∀ x : ↥T, x ∈ A → x.val ∈ B) ∧
      (∀ x, deg v x = 1) ∧ (∀ x y, x ≠ y → pair v x y ≤ 1/(D:ℝ)) ∧
      (∑ A, v A) ≤ (∑ A, w A) + T.card / (r:ℝ) := by
  obtain ⟨u,up,us,ud,ul,uc⟩ := cut hr w pos T
  let enc : Finset V → Finset ↥T := Finset.subtype (· ∈ T)
  let v : Weight ↥T := fun A => ∑ B, if enc B = A then u B else 0
  have sum (f : Finset ↥T → ℝ) :
      (∑ A, v A * f A) = ∑ B, u B * f (enc B) := by
    simp only [v, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  refine ⟨v, fun A => sum_nonneg (fun B _ => by split; exact up B; exact le_rfl),
    ?_, ?_, ?_, ?_⟩
  · intro A hA
    have src : ∃ B, 0 < u B ∧ enc B = A := by
      by_contra! h
      refine hA.not_ge (sum_nonpos fun B _ => ?_)
      split
      · rename_i eq
        exact le_of_not_gt fun hb => h B hb eq
      · exact le_rfl
    obtain ⟨B,hB,rfl⟩ := src
    obtain ⟨s,C,c,sub⟩ := us B hB
    refine ⟨?_, C,c, fun _ hx => sub (mem_subtype.mp hx)⟩
    exact le_trans (by
      rw [← card_map (Function.Embedding.subtype (· ∈ T)) (s := enc B)]
      apply card_le_card
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact mem_subtype.mp hy) s
  · intro x
    rw [deg, sum (fun A => flag (x ∈ A))]
    simp only [enc, mem_subtype]
    exact (ud x.val).trans (by rw [ite_eq_left x.property,reg])
  · intro x y ne
    rw [pair, sum (fun A => flag (x ∈ A ∧ y ∈ A))]
    simpa only [enc,mem_subtype,pair] using
      (ul x.val y.val).trans (low _ _ (fun h => ne (Subtype.ext h)))
  · have eq : (∑ A, v A) = ∑ A, u A := by simpa using sum (fun _ => 1)
    rw [eq]
    simpa [reg] using uc


/-- Cover the residual points by cutting traces, padding and projecting. -/
theorem pack (hd : 2 ≤ D) (hr : 2 ≤ r) (lo : 4*(r:ℝ) ≤ log D)
    (w : Weight V) (pos : ∀ A, 0 ≤ w A) (reg : ∀ x, deg w x = 1)
    (low : ∀ x y, x ≠ y → pair w x y ≤ 1/(D:ℝ))
    (mass : (D:ℝ) ≤ 6 * ∑ A, w A) (T : Finset V) :
    ∃ K : Family V, (∀ A ∈ K, 0 < w A) ∧
      (K.card:ℝ) ≤ 1000 * (∑ A, w A) + 200 / r * T.card ∧
      ∀ x ∈ T, ∃ A ∈ K, x ∈ A := by
  obtain ⟨v,vp,vs,vd,vl,vc⟩ := pieces_on hr w pos reg low T
  let m := D + ⌈∑ A, v A⌉₊
  have hm : D ≤ m := Nat.le_add_right _ _
  have mc : (∑ A, v A) ≤ m := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (Nat.le_add_left _ D))
  obtain ⟨u,up,us,ud,ub,ul⟩ := pad hd hm v vp (fun A h => (vs A h).1)
    (fun x => (vd x).le) vl mc
  obtain ⟨J,hJ,size,full⟩ := full_points hd hr lo u up (fun A h => (us A h).1) ub ul
  have source (A : ↥J) : ∃ C, 0 < w C ∧ ∀ x : ↥T, Sum.inl x ∈ A.val → x.val ∈ C := by
    obtain ⟨B,hB,s⟩ := (us _ (hJ _ A.property)).2
    obtain ⟨C,hC,t⟩ := (vs B hB).2
    exact ⟨C,hC,fun x hx => t x (s x hx)⟩
  choose f hf sub using source
  refine ⟨J.attach.image f, ?_, ?_, ?_⟩
  · intro A ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp ha
    exact hf B
  · have rp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h1 : (2:ℝ) ≤ D := by exact_mod_cast hd
    have h2 : (m:ℝ) ≤ 10 * (∑ A, w A) + T.card / (r:ℝ) := by
      unfold m
      rw [Nat.cast_add]
      have ha := Nat.ceil_lt_add_one (show 0 ≤ ∑ A, v A from sum_nonneg (fun A _ => vp A))
      linarith
    have c : (J.attach.image f).card ≤ J.card := card_image_le.trans_eq card_attach
    refine (Nat.cast_le.mpr c).trans (size.trans ?_)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Nat.cast_add, Nat.cast_mul]
    calc
      _ = 100 * (T.card / (r:ℝ) + m) := by field_simp
      _ ≤ _ := by
        rw [show 200 / (r:ℝ) * T.card = 200 * (T.card / (r:ℝ)) by ring]
        linarith only [h2]
  · intro x hx
    let t : ↥T := ⟨x,hx⟩
    obtain ⟨A,hA,ht⟩ := full (Sum.inl t) (by rw [ud, vd])
    let a : ↥J := ⟨A,hA⟩
    exact ⟨f a,mem_image.mpr ⟨a,mem_attach _ _,rfl⟩,sub a t ht⟩

end
end Sharp
#print axioms Sharp.full_points
#print axioms Sharp.pieces_on
#print axioms Sharp.pack

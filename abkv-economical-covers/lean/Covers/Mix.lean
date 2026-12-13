import Covers.Base

/-! # Finite averages and successive independent activations -/
namespace Sharp
open Finset Real
noncomputable section
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mean_mono (P : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg P f ≤ avg P g :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (P.pos x))

theorem mean_add (P : Law X) (f g : X → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem mean_scale (P : Law X) (a : ℝ) (f : X → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

@[simp] theorem mean_const (P : Law X) (c : ℝ) : avg P (fun _ => c) = c := by
  rw [avg,← sum_mul,P.total,one_mul]

theorem mean_sum (P : Law X) (f : X → Y → ℝ) :
    avg P (fun x => ∑ y, f x y) = ∑ y, avg P (fun x => f x y) := by
  simp only [avg,mul_sum]
  exact sum_comm

def mix (P : Law X) (Q : X → Law Y) : Law (X × Y) where
  w z := P.w z.1 * (Q z.1).w z.2
  pos z := mul_nonneg (P.pos _) ((Q _).pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,Law.total,mul_one]
    exact P.total

theorem mean_mix (P : Law X) (Q : X → Law Y) (f : X × Y → ℝ) :
    avg (mix P Q) f = avg P (fun x => avg (Q x) (fun y => f (x,y))) := by
  simp only [avg,Fintype.sum_prod_type,mix,mul_sum,mul_assoc]

variable {V : Type} [Fintype V] [DecidableEq V]

theorem mean_card (P : Law X) (T : X → Finset V) {ρ : ℝ}
    (single : ∀ x, avg P (fun i => flag (x ∈ T i)) = ρ) :
    avg P (fun i => ((T i).card : ℝ)) = (Fintype.card V : ℝ)*ρ := by
  have eq (i : X) : ((T i).card : ℝ) = ∑ x, flag (x ∈ T i) := by
    have bit (x : V) : flag (x ∈ T i) = if x ∈ T i then (1:ℝ) else 0 := by
      by_cases h : x ∈ T i <;> simp [flag,h]
    simp_rw [bit]
    rw [sum_boole]
    simp
  simp_rw [eq,mean_sum,single]
  simp

theorem pick (P : Law X) (f : X → ℝ) : ∃ i, f i ≤ avg P f := by
  have hn : Nonempty X := by
    by_contra! h
    simpa [h] using P.total
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact ⟨i, (mean_const P (f i)).symm.le.trans (mean_mono P fun j => hi j (mem_univ _))⟩

def Allowed {k : ℕ} {δ : ℝ} (F : Frame V k δ) (A : Finset V) : Prop :=
  ∃ B, 0 < F.w B ∧ A ⊆ B

def Valid (V : Type) [Fintype V] [DecidableEq V] (ρ γ : ℝ)
    {Ω : Type} [Fintype Ω] (P : Law Ω) (T : Ω → Finset V) : Prop :=
  (∀ x, avg P (fun i => flag (x ∈ T i)) = ρ) ∧
  ∀ S : Finset V, ρ^S.card ≤ avg P (fun i => flag (S ⊆ T i)) ∧
  avg P (fun i => flag (S ⊆ T i)) ≤ ρ^S.card * exp (γ*(S.card:ℝ)^2)

/-- A distribution of partial covers whose remaining vertices have controlled
joint survival probabilities. -/
structure State {k : ℕ} {δ : ℝ} (F : Frame V k δ) (ρ γ price : ℝ) where
  Ω : Type
  [fi : Fintype Ω]
  P : Law Ω
  J : Ω → Family V
  ok : ∀ i, ∀ A ∈ J i, Allowed F A
  cost : avg P (fun i => ((J i).card : ℝ)) ≤ price
  valid : Valid V ρ γ P (fun i => rest univ (J i))

attribute [instance] State.fi

lemma rest_rest (A B : Family V) :
    rest (rest univ A) B = rest univ (A ∪ B) := by
  ext x
  simp [rest,union_biUnion,not_or]

lemma propagate (P : Law X) (T : X → Finset V) {ρ γ b : ℝ} (h : Valid V ρ γ P T)
    (Q : X → Law Y) (J : X → Y → Family V)
    (sing : ∀ i, ∀ x ∈ T i, avg (Q i) (fun y => flag (x ∈ rest (T i) (J i y))) = exp (-1))
    (step : ∀ i, ∀ S ⊆ T i, exp (-(S.card:ℝ)) ≤
      avg (Q i) (fun y => flag (S ⊆ rest (T i) (J i y))) ∧
      avg (Q i) (fun y => flag (S ⊆ rest (T i) (J i y))) ≤
        exp (-(S.card:ℝ) + b*(S.card:ℝ)^2)) :
    Valid V (ρ * exp (-1)) (γ+b) (mix P Q)
      (fun z => rest (T z.1) (J z.1 z.2)) := by
  constructor
  · intro x
    rw [mean_mix, mul_comm, ← h.1 x, ← mean_scale]
    apply congrArg (avg P)
    funext i
    by_cases hx : x ∈ T i
    · simp only [sing i x hx,yes hx,mul_one]
    · simp [rest,hx,flag]
  intro S
  let N := (S.card : ℝ)
  have sub (i) (he : ¬S ⊆ T i) (y : Y) : ¬ S ⊆ rest (T i) (J i y) :=
    fun u => he (u.trans sdiff_subset)
  rw [mean_mix,mul_pow,← exp_nat_mul,mul_neg,mul_one]
  constructor
  · rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (h.2 S).1 (exp_pos _).le).trans ?_
    rw [← mean_scale]
    apply mean_mono
    intro i
    by_cases he : S ⊆ T i
    · rw [yes he,mul_one]; exact (step i S he).1
    simp [no he,no (sub i he _)]
  · have key : exp (-N+b*N^2) * (ρ^S.card * exp (γ*N^2)) =
        ρ^S.card * exp (-N) * exp ((γ+b)*N^2) := by
      rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
      congr 2
      ring
    rw [← key]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.2 S).2 (exp_pos _).le)
    rw [← mean_scale]
    apply mean_mono
    intro i
    by_cases he : S ⊆ T i
    · rw [yes he,mul_one]; exact (step i S he).2
    simp [no he,no (sub i he _)]

end
end Sharp

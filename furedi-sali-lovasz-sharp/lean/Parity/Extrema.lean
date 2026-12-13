import Parity.Compression
/-! # Attainment, padding, and the two worst cases -/
namespace Parity
open Finset
variable {ι κ : Type} {s t k n : ℕ} {A B : Set (V ι)}

def restrict (e : ι ↪ κ) : V κ →ₗ[F] V ι where
  toFun x i := x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pad (e : ι ↪ κ) : V ι →ₗ[F] V κ :=
  LinearMap.pi (Function.extend e (fun i => (LinearMap.proj i : V ι →ₗ[F] F)) (fun _ => 0))

theorem restrict_pad (e : ι ↪ κ) (x : V ι) : restrict e (pad e x) = x := by
  funext i
  change pad e x (e i) = x i
  simp only [pad, LinearMap.pi_apply, e.injective.extend_apply, LinearMap.proj_apply]

theorem Cover.mono (h : Cover k s B) (le : s ≤ t) : Cover k t B := by
  obtain ⟨_,_,P,b,c⟩ := h
  exact ⟨_,_,P,b.trans le,c⟩

theorem Cover.preimage (h : Cover k s B) (g : V κ →ₗ[F] V ι) :
    Cover k s (g ⁻¹' B) := by
  obtain ⟨J,f,P,b,c⟩ := h
  exact ⟨J,f,fun j => ⟨(P j).L.comp g,(P j).w⟩,b, fun x => c (g x)⟩

theorem pad_iff (e : ι ↪ κ) : Cover k s (restrict e ⁻¹' B) ↔ Cover k s B := by
  refine ⟨fun h => ?_,fun h => h.preimage _⟩
  have eq : pad e ⁻¹' (restrict e ⁻¹' B) = B := by ext x; simp [restrict_pad]
  exact eq ▸ h.preimage (pad e)

theorem CoordClosed.pad_iff_mem (h : CoordClosed k A) (e : ι ↪ κ) :
    CoordClosed k (restrict e ⁻¹' A) := by
  classical
  intro x hx
  apply h (restrict e x)
  intro S hs
  obtain ⟨y,hy,eq⟩ := hx (S.map e) (by simpa)
  exact ⟨restrict e y,hy,fun i hi => eq _ (mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem CoordClosed.to_parity (h : CoordClosed k A) : ParityClosed k A := by
  classical
  intro x hx
  apply h x
  intro S hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin k) by simpa)
  let f : V ι →ₗ[F] V (Fin k) := (pad e).comp (restrict (Function.Embedding.subtype (· ∈ S)))
  obtain ⟨y,hy,hit⟩ := hx ⟨f,f x⟩ rfl
  change f y = f x at hit
  have eq := congrArg (restrict e) hit
  simp only [f,LinearMap.comp_apply,restrict_pad] at eq
  exact ⟨y,hy,fun i hi => congrFun eq.symm ⟨i,hi⟩⟩

theorem cost_le (h : Cover k s Aᶜ) : cost k A ≤ s := Nat.sInf_le h

theorem cost_pad (e : ι ↪ κ) : cost k (restrict e ⁻¹' A) = cost k A := by
  unfold cost
  apply congrArg sInf
  exact Set.ext fun j => pad_iff (k := k) (s := j) (B := Aᶜ) e

section
variable [Fintype ι]

theorem at_cost (ha : ParityClosed k A) : Cover k (cost k A) Aᶜ :=
  Nat.sInf_mem (s := {s | Cover k s Aᶜ}) ⟨_,cover_upper ha⟩

theorem cost_iff (ha : ParityClosed k A) : cost k A ≤ s ↔ Circuit k s A :=
  ⟨fun h => circuit_iff_cover.mpr ((at_cost ha).mono h),fun h => cost_le (Cover.of_circuit h)⟩

theorem attained (ha : ParityClosed k A) : IsLeast {s | Circuit k s A} (cost k A) :=
  ⟨(cost_iff ha).mp le_rfl,fun _ h => (cost_iff ha).mpr h⟩

end

theorem cost_bounded (A : Set (V (Fin n))) (ha : ParityClosed k A) :
    cost k A ≤ ∑ i ∈ range (k+1), n.choose i := by
  simpa only [Fintype.card_fin] using cost_le (cover_upper ha)

theorem worst_bounded (n k : ℕ) : worst n k ≤ ∑ i ∈ range (k+1), n.choose i := by
  have h : ParityClosed k (Set.univ : Set (V (Fin n))) := fun _ _ => Set.mem_univ _
  exact csSup_le ⟨_,_,h,rfl⟩ (by rintro _ ⟨A,ha,rfl⟩; exact cost_bounded _ ha)

theorem le_worst {A : Set (V (Fin n))} (ha : ParityClosed k A) : cost k A ≤ worst n k := by
  refine le_csSup ⟨∑ i ∈ range (k+1), n.choose i,?_⟩ ⟨_,ha,rfl⟩
  rintro _ ⟨B,hb,rfl⟩
  exact cost_bounded _ hb

theorem le_ordinary {A : Set (V (Fin n))} (ha : CoordClosed k A) :
    cost k A ≤ ordinary n k := by
  refine le_csSup ⟨∑ i ∈ range (k+1), n.choose i,?_⟩ ⟨_,ha,rfl⟩
  rintro _ ⟨B,hb,rfl⟩
  exact cost_bounded _ hb.to_parity

theorem worst_attained (n k : ℕ) :
    ∃ A : Set (V (Fin n)), ParityClosed k A ∧ cost k A = worst n k := by
  have h : ParityClosed k (Set.univ : Set (V (Fin n))) := fun _ _ => Set.mem_univ _
  unfold worst
  exact Nat.sSup_mem (s := {s | ∃ A : Set (V (Fin n)), ParityClosed k A ∧ cost k A = s})
    ⟨_,_,h,rfl⟩ ⟨_,by rintro _ ⟨A,ha,rfl⟩; exact le_worst ha⟩

theorem ordinary_attained (n k : ℕ) :
    ∃ A : Set (V (Fin n)), CoordClosed k A ∧ cost k A = ordinary n k := by
  have h : CoordClosed k (Set.univ : Set (V (Fin n))) := fun _ _ => Set.mem_univ _
  unfold ordinary
  exact Nat.sSup_mem (s := {s | ∃ A : Set (V (Fin n)), CoordClosed k A ∧ cost k A = s})
    ⟨_,_,h,rfl⟩ ⟨_,by rintro _ ⟨A,ha,rfl⟩; exact le_ordinary ha⟩

theorem family_to_worst [Fintype ι] (size : Fintype.card ι ≤ n) (h : Cover k s B)
    (minimal : ∀ t, Cover k t B → s ≤ t) : s ≤ worst n k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa)
  have cov : Cover k s (restrict e ⁻¹' Bᶜ)ᶜ := by
    rw [← Set.preimage_compl,compl_compl]
    exact h.preimage _
  refine le_trans ?_ (le_worst (closed_of_cover cov))
  rw [cost_pad]
  have ha : ParityClosed k Bᶜ := closed_of_cover (by simpa using h : Cover k s Bᶜᶜ)
  exact minimal _ (by simpa only [compl_compl] using at_cost ha)

end Parity
#print axioms Parity.attained
#print axioms Parity.worst_attained
#print axioms Parity.ordinary_attained
#print axioms Parity.worst_bounded

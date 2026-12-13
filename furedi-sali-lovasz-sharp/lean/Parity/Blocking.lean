import Parity.Layer
/-!
# Shift blocking in finite geometry
The first predicate uses actual subspaces of codimension exactly k.
The second predicate uses k simultaneous parity observations and is useful
in the construction. Both quantify over the entire ambient space.
-/
namespace Parity
open Module Submodule Finset
variable {ι κ : Type} {k n : ℕ}

def Separates (k : ℕ) (S : Set (V ι)) : Prop :=
  ∀ x : V ι, ∃ L : V ι →ₗ[F] V (Fin k), ∀ y ∈ S, L y = L x → y = x

def Nonblocking [Fintype ι] (k : ℕ) (S : Set (V ι)) : Prop :=
  ∀ x : V ι, ∃ W : Submodule F (V ι), finrank F W + k = Fintype.card ι ∧
    ∀ y ∈ S, y - x ∈ W → y = x

noncomputable def beta (n k : ℕ) : ℕ :=
  sSup {s | ∃ S : Finset (X n), Nonblocking k (S : Set (X n)) ∧ S.card = s}

lemma refine_kernel [Fintype ι] (L : V ι →ₗ[F] V (Fin k)) (hk : k ≤ Fintype.card ι) :
    ∃ W : Submodule F (V ι), finrank F W + k = Fintype.card ι ∧ W ≤ LinearMap.ker L := by
  have hd := L.finrank_range_add_finrank_ker
  have le := Submodule.finrank_le (LinearMap.range L)
  rw [show finrank F (V ι) = Fintype.card ι from finrank_pi _] at hd
  rw [show finrank F (V (Fin k)) = k by simp [V]] at le
  obtain ⟨g,hg⟩ := exists_linearIndependent_of_le_finrank
    (show Fintype.card ι - k ≤ finrank F (LinearMap.ker L) by omega)
  refine ⟨(span F (Set.range g)).map (LinearMap.ker L).subtype,?_,map_subtype_le _ _⟩
  rw [finrank_map_subtype_eq,finrank_span_eq_card hg,Fintype.card_fin]
  omega

theorem nonblocking_iff [Fintype ι] (S : Set (V ι)) (hk : k ≤ Fintype.card ι) :
    Nonblocking k S ↔ Separates k S := by
  constructor
  · intro h x
    obtain ⟨W,hw,h⟩ := h x
    obtain ⟨L,hl⟩ := equations_for_subspace W hw
    exact ⟨L,fun y hy eq => h y hy ((hl y x).mp eq)⟩
  · intro h x
    obtain ⟨L,h⟩ := h x
    obtain ⟨W,hw,le⟩ := refine_kernel L hk
    exact ⟨W,hw,fun y hy e => h y hy (LinearMap.sub_mem_ker_iff.mp (le e))⟩

theorem geometry_learning (S : Finset (X n)) (hk : k ≤ n) :
    Nonblocking k (S : Set (X n)) ↔
      ParityClosed k (S : Set (X n)) ∧ (concepts n k).Shatters S := by
  classical
  rw [nonblocking_iff _ (by simpa),shatter_iff_isolated]
  constructor
  · intro h
    constructor
    · intro x hx
      obtain ⟨L,eq⟩ := h x
      obtain ⟨y,hy,hit⟩ := hx ⟨L,L x⟩ rfl
      exact eq y hy hit ▸ hy
    · intro x _
      obtain ⟨L,eq⟩ := h x
      exact ⟨⟨L,L x⟩,fun y hy => ⟨eq y hy,fun e => congrArg L e⟩⟩
  · rintro ⟨ha,iso⟩ x
    by_cases hx : x ∈ S
    · obtain ⟨P,hP⟩ := iso x hx
      refine ⟨P.L,fun y hy h => (hP y hy).mp ?_⟩
      exact h.trans ((hP x hx).mpr rfl)
    · have h : ¬ (∀ P : Flat (Fin n) k, P.hit x → ∃ y ∈ S, P.hit y) :=
        fun h => hx (ha x h)
      push Not at h
      obtain ⟨P,hx,hy⟩ := h
      exact ⟨P.L,fun y h e => (hy y h (e.trans hx)).elim⟩

theorem beta_attained (hk : k ≤ n) :
    ∃ S : Finset (X n), Nonblocking k (S : Set (X n)) ∧ S.card = beta n k := by
  have h : Nonblocking k ((∅ : Finset (X n)) : Set (X n)) := by
    rw [nonblocking_iff _ (by simpa)]
    exact fun x => ⟨0,by simp⟩
  unfold beta
  apply Nat.sSup_mem (s := {s | ∃ S : Finset (X n), Nonblocking k (S : Set (X n)) ∧ S.card = s})
  · exact ⟨_,_,h,rfl⟩
  · exact ⟨Fintype.card (X n),by rintro _ ⟨S,_,rfl⟩; exact card_le_univ S⟩

theorem beta_le_vc (hk : k ≤ n) : beta n k ≤ (concepts n k).vcDim := by
  obtain ⟨S,hS,e⟩ := beta_attained hk
  rw [← e]
  exact ((geometry_learning S hk).mp hS).2.card_le_vcDim

/-- Adding unused coordinates preserves the ambient separation property.
Off the embedded subspace a single parity already separates the point. -/
theorem Separates.embed {S : Set (V ι)} (h : Separates k S) (e : ι ↪ κ) (hk : 1 ≤ k) :
    Separates k (pad e '' S) := by
  classical
  intro x
  by_cases hx : pad e (restrict e x) = x
  · obtain ⟨L,hl⟩ := h (restrict e x)
    refine ⟨L.comp (restrict e), ?_⟩
    rintro _ ⟨y,hy,rfl⟩ eq
    simp only [LinearMap.comp_apply,restrict_pad] at eq
    exact (congrArg (pad e) (hl y hy eq)).trans hx
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    let f : V κ →ₗ[F] F := (LinearMap.proj i).comp ((pad e).comp (restrict e) - LinearMap.id)
    refine ⟨LinearMap.pi (fun _ => f),?_⟩
    rintro _ ⟨y,hy,rfl⟩ eq
    have h' : f (pad e y) = f x := congrFun eq ⟨0,hk⟩
    simp only [f,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,restrict_pad,
      sub_self,map_zero,LinearMap.proj_apply,Pi.sub_apply] at h'
    exact (hi (sub_eq_zero.mp h'.symm)).elim

theorem bound_beta {J : Type} [Fintype ι] [Fintype J] (e : J → V ι)
    (inj : Function.Injective e) (sep : Separates k (Set.range e)) (size : Fintype.card ι ≤ n)
    (hk : 1 ≤ k) (hn : k ≤ n) : Fintype.card J ≤ beta n k := by
  classical
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin n) by simpa)
  let S := univ.image (pad u ∘ e)
  have eq : (S : Set (X n)) = pad u '' Set.range e := by
    ext x
    simp [S]
  have hnbl : Nonblocking k (S : Set (X n)) := by
    rw [nonblocking_iff _ (by simpa),eq]
    exact sep.embed u hk
  have hp : Function.Injective (pad u) := Function.LeftInverse.injective (restrict_pad u)
  have card : S.card = Fintype.card J := (card_image_of_injective _ (hp.comp inj)).trans card_univ
  exact le_csSup (s := {s | ∃ S : Finset (X n), Nonblocking k (S : Set (X n)) ∧ S.card = s})
    ⟨Fintype.card (X n),by rintro _ ⟨T,_,rfl⟩; exact card_le_univ T⟩ ⟨S,hnbl,card⟩
end Parity

#print axioms Parity.geometry_learning
#print axioms Parity.beta_le_vc

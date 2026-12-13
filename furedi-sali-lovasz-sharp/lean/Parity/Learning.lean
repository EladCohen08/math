import Parity.Teaching
import Parity.Geometry

/-! # A learning parameter with sharp leading term
Use Mathlib's shattering and VC dimension on the actual Boolean circuit class.
The minimum sample size here preserves the full answer sets of all simultaneous
parity queries. There are no new input coordinates in the circuit class.
-/
namespace Parity
open Finset
noncomputable section
variable {n k : ℕ}
abbrev X (n : ℕ) := V (Fin n)

def concepts (n k : ℕ) : Finset (Finset (X n)) := by
  classical
  exact univ.filter fun D => ∃ s, Circuit k s (D : Set (X n))

lemma mem_concepts {D : Finset (X n)} :
    D ∈ concepts n k ↔ ∃ s, Circuit k s (D : Set (X n)) := by
  classical
  simp [concepts]

def Isolated (k : ℕ) (S : Finset (X n)) : Prop :=
  ∀ x ∈ S, ∃ P : Flat (Fin n) k, ∀ y ∈ S, P.hit y ↔ y = x

lemma shatter_iff_isolated {S : Finset (X n)} :
    (concepts n k).Shatters S ↔ Isolated k S := by
  classical
  constructor
  · intro sh x hx
    obtain ⟨D,hD,h⟩ := sh (erase_subset x S)
    obtain ⟨s,hc⟩ := mem_concepts.mp hD
    obtain ⟨J,inst,P,_,eq⟩ := Cover.of_circuit hc
    have rel (y : X n) (hy : y ∈ S) : y ∈ D ↔ y ≠ x := by
      have e := congrArg (fun T => y ∈ T) h
      simpa [hy] using e
    obtain ⟨j,hj⟩ := (eq x).mp (fun he => (rel x hx).mp he rfl)
    refine ⟨P j,fun y hy => ⟨fun he => ?_,fun h => h.symm ▸ hj⟩⟩
    by_contra ne
    exact (eq y).mpr ⟨j,he⟩ ((rel y hy).mpr ne)
  · intro iso D sub
    have pick (x : ↥(S \ D)) : ∃ P : Flat (Fin n) k, ∀ y ∈ S, P.hit y ↔ y = x.val :=
      iso x.val (mem_sdiff.mp x.property).1
    choose P hp using pick
    let A : Set (X n) := {y | ∀ x, ¬ (P x).hit y}
    have eq (y : X n) : y ∈ Aᶜ ↔ ∃ x, (P x).hit y := by
      change (¬ ∀ x, ¬ (P x).hit y) ↔ _
      simp only [not_forall,not_not]
    have co : Cover k (S \ D).card Aᶜ := ⟨_,inferInstance,P,by rw [Fintype.card_coe],eq⟩
    refine ⟨A.toFinset,mem_concepts.mpr ⟨_,circuit_iff_cover.mpr (by simpa using co)⟩,?_⟩
    ext y
    simp only [mem_inter, Set.mem_toFinset]
    constructor
    · rintro ⟨hy,ha⟩
      by_contra nD
      let x : ↥(S \ D) := ⟨y,mem_sdiff.mpr ⟨hy,nD⟩⟩
      exact ha x ((hp x y hy).mpr rfl)
    · intro hy
      refine ⟨sub hy,fun x hh => ?_⟩
      exact (mem_sdiff.mp x.property).2 ((hp x y (sub hy)).mp hh ▸ hy)

lemma Faithful.forced {S T : Finset (X n)} (h : Faithful k (S : Set (X n)) T)
    (iso : Isolated k S) : S ⊆ T := by
  intro x hx
  obtain ⟨P,test⟩ := iso x hx
  obtain ⟨y,hy,hp⟩ := (h.2 P).mp ⟨x,hx,(test x hx).mpr rfl⟩
  exact (test y (h.1 hy)).mp hp ▸ hy

theorem vc_upper (n k : ℕ) :
    (concepts n k).vcDim ≤ ∑ i ∈ range (k+1), n.choose i := by
  apply Finset.sup_le
  intro S hs
  have iso := shatter_iff_isolated.mp (mem_shatterer.mp hs)
  obtain ⟨T,h,b,hT⟩ := compress_sample k (S : Set (X n))
  have good : Faithful k (S : Set (X n)) T := ⟨h,hT⟩
  simpa using (card_le_card (good.forced iso)).trans b

/-- A smallest faithful sample is itself shattered. Hence the VC dimension
is the optimal uniform sample bound with this reconstruction rule. -/
theorem sample_of_vc (S : Finset (X n)) (k : ℕ) :
    ∃ T : Finset (X n), Faithful k (S : Set (X n)) T ∧ T.card ≤ (concepts n k).vcDim := by
  classical
  let G := S.powerset.filter (fun T => Faithful k (S : Set (X n)) T)
  have hS : S ∈ G := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    fun _ h => h,fun _ => Iff.rfl⟩
  obtain ⟨T,hT,small⟩ := exists_min_image G card ⟨S,hS⟩
  obtain ⟨sub,faith⟩ := mem_filter.mp hT
  refine ⟨T,faith,Shatters.card_le_vcDim (shatter_iff_isolated.mpr ?_)⟩
  intro x hx
  by_contra! bad
  have fam : T.erase x ∈ G := by
    have inc := (erase_subset x T).trans (mem_powerset.mp sub)
    refine mem_filter.mpr ⟨mem_powerset.mpr inc,fun _ h => inc h,fun P => ⟨?_,?_⟩⟩
    · intro hit
      obtain ⟨y,hy,hp⟩ := (faith.2 P).mp hit
      by_cases ne : y = x
      · subst y
        obtain ⟨z,hz,wrong⟩ := bad P
        have hne : z ≠ x := by
          intro e; subst z; tauto
        exact ⟨z,mem_erase.mpr ⟨hne,hz⟩,by tauto⟩
      · exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,hp⟩
    · rintro ⟨z,hz,hp⟩
      exact ⟨z,inc hz,hp⟩
  exact (card_erase_lt_of_mem hx).not_ge (small _ fam)

end
end Parity
#print axioms Parity.vc_upper
#print axioms Parity.sample_of_vc

import Parity.Blocking

/-! # Marker construction for shift non-blocking sets
There is one marker for each k-subset of b blocks, and m data coordinates
per block. A word marks T and chooses one coordinate from each block in T.
The markers certify all ambient nonmembers using at most two linear tests.
-/

namespace Parity.Markers
open Finset
noncomputable section
variable {b m k : ℕ}
abbrev Groups (b k : ℕ) := ↥((univ : Finset (Fin b)).powersetCard k)
abbrev Input (b m k : ℕ) := Groups b k ⊕ (Fin b × Fin m)
abbrev Word (b m k : ℕ) := (T : Groups b k) × (↥T.val → Fin m)

lemma group_card (T : Groups b k) : T.val.card = k :=
  (mem_powersetCard.mp T.property).2

lemma word_card : Fintype.card (Word b m k) = b.choose k * m^k := by
  classical
  rw [Fintype.card_sigma]
  have h (T : Groups b k) : Fintype.card (↥T.val → Fin m) = m^k := by
    rw [Fintype.card_fun,Fintype.card_coe,group_card,Fintype.card_fin]
  simp only [h,sum_const,card_univ,smul_eq_mul,Groups,Fintype.card_coe,
    card_powersetCard,Fintype.card_fin]

def encode (w : Word b m k) : V (Input b m k)
  | .inl T => if w.1 = T then 1 else 0
  | .inr (i,j) => if hi : i ∈ w.1.val then if w.2 ⟨i,hi⟩ = j then 1 else 0 else 0

lemma tag (w : Word b m k) (T : Groups b k) : encode w (.inl T) = 1 ↔ w.1 = T := by
  simp [encode]

lemma active (w : Word b m k) (i : Fin b) (j : Fin m) :
    encode w (.inr (i,j)) = 1 ↔ ∃ hi : i ∈ w.1.val, w.2 ⟨i,hi⟩ = j := by
  by_cases hi : i ∈ w.1.val <;> simp [encode,hi]

lemma injective : Function.Injective (encode (b := b) (m := m) (k := k)) := by
  rintro ⟨T,f⟩ ⟨U,g⟩ eq
  have et : T = U := (tag _ U).mp ((congrFun eq (.inl U)).trans ((tag _ _).mpr rfl))
  subst U
  congr 1
  funext i
  have e := congrFun eq (.inr (i.val,g i))
  simpa [encode,i.property] using e

lemma data_sum (w : Word b m k) (i : Fin b) :
    (∑ j : Fin m, encode w (.inr (i,j))) = if i ∈ w.1.val then 1 else 0 := by
  by_cases hi : i ∈ w.1.val <;> simp [encode,hi]

/-- A point that cannot be separated must agree with another word on
any chosen list of at most k linear observations. -/
lemma separates (hk : 2 ≤ k) : Separates k (Set.range (encode (b := b) (m := m) (k := k))) := by
  classical
  intro x
  by_contra! bad
  have matchOn {J : Type} [Fintype J] (le : Fintype.card J ≤ k)
      (f : J → V (Input b m k) →ₗ[F] F) :
      ∃ w : Word b m k, (∀ i, f i (encode w) = f i x) ∧ encode w ≠ x := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card J ≤ Fintype.card (Fin k) by simpa)
    obtain ⟨y,⟨w,rfl⟩,eq,ne⟩ := bad ((pad e).comp (LinearMap.pi f))
    have h := congrArg (restrict e) eq
    simp only [LinearMap.comp_apply,restrict_pad] at h
    exact ⟨w,congrFun h,ne⟩
  have two (f g : V (Input b m k) →ₗ[F] F) :
      ∃ w : Word b m k, f (encode w) = f x ∧ g (encode w) = g x := by
    obtain ⟨w,h,_⟩ := matchOn (J := Bool) (by simpa) (fun j => if j then f else g)
    exact ⟨w,h true,h false⟩
  let markers : V (Input b m k) →ₗ[F] F :=
    ∑ T : Groups b k, LinearMap.proj (.inl T)
  obtain ⟨v,hv,_⟩ := two markers markers
  have hx : (∑ T : Groups b k, x (.inl T)) = 1 := by
    have h1 : markers (encode v) = 1 := by
      simp [markers, LinearMap.sum_apply,encode]
    rw [hv] at h1
    simpa [markers,LinearMap.sum_apply] using h1
  obtain ⟨T,ht⟩ : ∃ T : Groups b k, x (.inl T) = 1 := by
    by_contra! h
    have h0 (T : Groups b k) : x (.inl T) = 0 := (bit_cases _).resolve_right (h T)
    simp [h0] at hx
  have byTag (f : V (Input b m k) →ₗ[F] F) :
      ∃ g : ↥T.val → Fin m, f (encode ⟨T,g⟩) = f x := by
    obtain ⟨⟨U,g⟩,hu,hg⟩ := two (LinearMap.proj (.inl T)) f
    have e : U = T := (tag _ _).mp (hu.trans ht)
    subst U
    exact ⟨g,hg⟩
  have chosen (i : ↥T.val) : ∃ j : Fin m, x (.inr (i.val,j)) = 1 := by
    obtain ⟨g,hg⟩ := byTag (∑ j : Fin m, LinearMap.proj (.inr (i.val,j)))
    simp only [LinearMap.sum_apply,LinearMap.proj_apply,data_sum] at hg
    by_contra! h
    have h0 (j : Fin m) : x (.inr (i.val,j)) = 0 := (bit_cases _).resolve_right (h j)
    simp [h0,i.property] at hg
  choose g hg using chosen
  have huniq (i : ↥T.val) (j : Fin m) (hj : x (.inr (i.val,j)) = 1) : g i = j := by
    obtain ⟨w,ha,hb⟩ := two (LinearMap.proj (.inr (i.val,g i))) (LinearMap.proj (.inr (i.val,j)))
    obtain ⟨hi,he⟩ := (active _ _ _).mp (ha.trans (hg i))
    obtain ⟨_,hf⟩ := (active _ _ _).mp (hb.trans hj)
    exact he.symm.trans hf
  have heq : encode (b := b) (m := m) (k := k) ⟨T,g⟩ = x := by
    funext a
    rcases a with U | ⟨i,j⟩
    · obtain ⟨f,hf⟩ := byTag (LinearMap.proj (.inl U))
      exact hf
    · by_cases hi : i ∈ T.val
      · by_cases e : g ⟨i,hi⟩ = j
        · subst j
          exact ((active _ _ _).mpr ⟨hi,rfl⟩).trans (hg ⟨i,hi⟩).symm
        · have hn := (bit_cases (x (.inr (i,j)))).resolve_right (fun hh => e (huniq ⟨i,hi⟩ j hh))
          simp [encode,hi,e,hn]
      · obtain ⟨f,hf⟩ := byTag (LinearMap.proj (.inr (i,j)))
        simpa [encode,hi] using hf
  obtain ⟨w,hw,ne⟩ := matchOn (J := ↥T.val) (by rw [Fintype.card_coe,group_card])
    (fun i => LinearMap.proj (.inr (i.val,g i)))
  have same (i : ↥T.val) := (active w i.val (g i)).mp ((hw i).trans (hg i))
  have hT : T.val = w.1.val := by
    apply eq_of_subset_of_card_le
    · intro i hi
      exact (same ⟨i,hi⟩).choose
    · rw [group_card,group_card]
  have et : w.1 = T := Subtype.ext hT.symm
  rcases w with ⟨U,f⟩
  change U = T at et
  subst U
  have fe : f = g := by
    funext i
    obtain ⟨_,e⟩ := same i
    exact e
  subst f
  exact ne heq

end
end Parity.Markers
#print axioms Parity.Markers.separates

namespace Parity
open Markers
theorem marker_lower {n b m k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (size : b.choose k + b*m ≤ n) : b.choose k * m^k ≤ beta n k := by
  rw [← Markers.word_card]
  apply bound_beta (encode (b := b) (m := m) (k := k)) Markers.injective
    (separates hk) _ (by omega) hn
  simpa [Input, Groups, Fintype.card_sum, Fintype.card_prod] using size
end Parity
#print axioms Parity.marker_lower

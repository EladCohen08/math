import Parity.Toft

/-! # Passing to a critical subhypergraph

A coloring that splits every edge except possibly a specified one forces
that edge to survive in every non-two-colorable subfamily. After minimizing
the family, we restrict the vertices to its support.
-/

namespace Toft.ManyConstruction
open Finset

variable {V : Type} [DecidableEq V] {r : ℕ}

lemma minimal (E : Graph V) (hE : ¬ ∃ f, Proper E f) :
    ∃ F ⊆ E, (¬ ∃ f, Proper F f) ∧ ∀ e ∈ F, ∃ f, Proper (F.erase e) f := by
  classical
  let bad := E.powerset.filter fun F => ¬ ∃ f, Proper F f
  have mem (F : Graph V) : F ∈ bad ↔ F ⊆ E ∧ ¬ ∃ f, Proper F f := by
    simp only [bad, mem_filter, mem_powerset]
  obtain ⟨F, hF, least⟩ := bad.exists_min_image card
    ⟨E, (mem E).mpr ⟨Subset.rfl, hE⟩⟩
  obtain ⟨sub, no⟩ := (mem F).mp hF
  refine ⟨F, sub, no, fun e he => ?_⟩
  by_contra hn
  exact (card_erase_lt_of_mem he).not_ge
    (least (F.erase e) ((mem _).mpr ⟨(erase_subset _ _).trans sub, hn⟩))

lemma restrict_to_support (F : Graph V) (unif : Uniform r F) (no : ¬ ∃ f, Proper F f)
    (del : ∀ e ∈ F, ∃ f, Proper (F.erase e) f) :
    ∃ H : Graph ↥(F.biUnion id), Critical r H ∧ H.card = F.card ∧
      ∀ t : Finset ↥(F.biUnion id),
        t.map (Function.Embedding.subtype (· ∈ F.biUnion id)) ∈ F → t ∈ H := by
  let S := F.biUnion id
  let cut := Finset.subtype (· ∈ S)
  have incl (e : Finset V) (he : e ∈ F) (x : V) (hx : x ∈ e) : x ∈ S :=
    mem_biUnion.mpr ⟨e, he, hx⟩
  have back (e : Finset V) (he : e ∈ F) :
      (cut e).map (Function.Embedding.subtype (· ∈ S)) = e :=
    subtype_map_of_mem (incl e he)
  have inj : Set.InjOn cut (F : Set (Finset V)) := by
    intro e he t ht h
    exact (back e he).symm.trans ((congrArg _ h).trans (back t ht))
  refine ⟨F.image cut, ⟨?_, ?_, ?_, ?_⟩, card_image_of_injOn inj, ?_⟩
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    rw [← card_map (Function.Embedding.subtype (· ∈ S)), back e he, unif e he]
  · intro x
    obtain ⟨e, he, hx⟩ := mem_biUnion.mp x.property
    exact ⟨cut e, mem_image_of_mem _ he, mem_subtype.mpr hx⟩
  · rintro ⟨g, hg⟩
    let f (x : V) := if h : x ∈ S then g ⟨x, h⟩ else false
    refine no ⟨f, fun e he => ?_⟩
    obtain ⟨x, hx, y, hy, hne⟩ := hg (cut e) (mem_image_of_mem _ he)
    refine ⟨x.val, mem_subtype.mp hx, y.val, mem_subtype.mp hy, ?_⟩
    have hf (z : ↥S) : f z.val = g z := by simp [f, z.property]
    exact (hf x).symm ▸ (hf y).symm ▸ hne
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    obtain ⟨f, hf⟩ := del e he
    refine ⟨fun x => f x.val, fun s hs => ?_⟩
    obtain ⟨hne, hs⟩ := mem_erase.mp hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      hf a (mem_erase.mpr ⟨fun h => hne (congrArg cut h), ha⟩)
    exact ⟨⟨x, incl a ha x hx⟩, mem_subtype.mpr hx,
      ⟨y, incl a ha y hy⟩, mem_subtype.mpr hy, hxy⟩

  · intro t ht
    exact mem_image.mpr ⟨_, ht, map_inj.mp (back _ ht)⟩

/-- Retain at least as many edges as there are forced edges, and at least
as many vertices as there are distinguished points covered by these edges. -/
lemma extract [Fintype V] {A I : Type} [Fintype A] [Fintype I]
    (E : Graph V) (unif : Uniform r E) (no : ¬ ∃ f, Proper E f)
    (star : I → Finset V) (inj : Function.Injective star)
    (force : ∀ i, ∃ f, Proper (E.erase (star i)) f)
    (point : A ↪ V) (covered : ∀ x, ∃ i, point x ∈ star i) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Graph U),
      Critical r H ∧ Fintype.card A ≤ Fintype.card U ∧
      Fintype.card U ≤ Fintype.card V ∧ Fintype.card I ≤ H.card := by
  obtain ⟨F, sub, hF, del⟩ := minimal E no
  have keep (i : I) : star i ∈ F := by
    by_contra hn
    obtain ⟨f, hf⟩ := force i
    refine hF ⟨f, fun e he => hf e (mem_erase.mpr ⟨?_, sub he⟩)⟩
    exact fun h => hn (h ▸ he)
  obtain ⟨H, hH, hcard, _⟩ := restrict_to_support F (fun e he => unif e (sub he)) hF del
  refine ⟨↥(F.biUnion id), inferInstance, inferInstance, H, hH, ?_, ?_, ?_⟩
  · have live (x : A) : point x ∈ F.biUnion id := by
      obtain ⟨i, hi⟩ := covered x
      exact mem_biUnion.mpr ⟨star i, keep i, hi⟩
    exact Fintype.card_le_of_injective (fun x => (⟨point x, live x⟩ : ↥(F.biUnion id)))
      (fun _ _ h => point.injective (congrArg Subtype.val h))
  · rw [Fintype.card_coe]
    exact card_le_univ _
  · rw [hcard, ← card_univ, ← card_image_of_injective _ inj]
    exact card_le_card (image_subset_iff.mpr fun i _ => keep i)

end Toft.ManyConstruction

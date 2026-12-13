import Parity.ManyCore

/-!
# Padding a critical uniform hypergraph

Replace one vertex of one edge by a copy. The equality constraint uses
a complete uniform hypergraph with one missing edge, on either entirely
new vertices or all new vertices together with the copied vertex.
-/

namespace Toft
open Finset
namespace Padding

variable {V W : Type} {d : ℕ}

private lemma split_insert [DecidableEq V] (f : V → Bool) (x : V) (s : Finset V) :
    Split f (insert x s) ↔ ∃ y ∈ s, f y ≠ f x := by
  constructor
  · rintro ⟨a, ha, b, hb, hne⟩
    by_contra! h
    have same (y) (hy : y ∈ insert x s) : f y = f x := by
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      exact h y hy
    exact hne ((same _ ha).trans (same _ hb).symm)
  · rintro ⟨y, hy, hne⟩
    exact ⟨y, mem_insert_of_mem hy, x, mem_insert_self .., hne⟩

private lemma split_map (f : W → Bool) (i : V ↪ W) (s : Finset V) :
    Split f (s.map i) ↔ Split (f ∘ i) s := by
  simp [Split, mem_map]

private lemma replace_iff [DecidableEq V] [DecidableEq W] (f : W → Bool) (i : V ↪ W)
    {e : Finset V} {v : V} (hv : v ∈ e) {z : W} (hz : f z = f (i v)) :
    Split f (insert z ((e.erase v).map i)) ↔ Split (f ∘ i) e := by
  have hs := split_insert (f ∘ i) v (e.erase v)
  rw [insert_erase hv] at hs
  rw [hs, split_insert]
  simp [mem_map, hz]

/-- Deleting any single edge still leaves every vertex covered.
Otherwise one can flip the color of a vertex private to that edge. -/
private lemma old_cover [DecidableEq V] (hd : 2 ≤ d) {E : Graph V}
    (h : Critical (d+1) E) {e : Finset V} (he : e ∈ E) (x : V) :
    ∃ t ∈ E.erase e, x ∈ t := by
  by_contra! hx
  obtain ⟨s, hs, hxs⟩ := h.2.1 x
  have hse : s = e := by
    by_contra hn
    exact hx s (mem_erase.mpr ⟨hn, hs⟩) hxs
  subst s
  obtain ⟨f, hf⟩ := h.2.2.2 e he
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by rw [h.1 e he]; omega : 1 < e.card) x
  let g (v : V) := if v = x then !(f y) else f v
  refine h.2.2.1 ⟨g, fun t ht => ?_⟩
  by_cases hte : t = e
  · subst t
    exact ⟨x, hxs, y, hy, by simp [g, hyx]⟩
  have ht' := mem_erase.mpr ⟨hte, ht⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hf t ht'
  have ne (u) (hu : u ∈ t) : u ≠ x := fun hux => hx t ht' (hux ▸ hu)
  exact ⟨a, ha, b, hb, by simpa [g, ne a ha, ne b hb] using hab⟩

section Gadget
variable [DecidableEq W] {K Z Y : Finset W}

/-- A color occurring at least d+1 times on K must have precisely Z
as its color class, since otherwise a forbidden monochrome edge exists. -/
private lemma large_class (hZ : Z.card = d+1) (c : W → Bool)
    (hc : Proper ((K.powersetCard (d+1)).erase Z) c)
    (b : Bool) (hb : d+1 ≤ (K.filter fun x => c x = b).card) :
    (K.filter fun x => c x = b) = Z := by
  refine eq_of_subset_of_card_le ?_ (hZ.le.trans hb)
  intro x hx
  obtain ⟨s, hxs, hsub, hs⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
    (by simp : ({x} : Finset W).card ≤ d+1) hb
  by_contra h
  have ne : s ≠ Z := fun he => h (he ▸ (singleton_subset_iff.mp hxs))
  obtain ⟨a, ha, y, hy, hne⟩ := hc s (mem_erase.mpr ⟨ne, mem_powersetCard.mpr
    ⟨hsub.trans (filter_subset _ _), hs⟩⟩)
  exact hne ((mem_filter.mp (hsub ha)).2.trans (mem_filter.mp (hsub hy)).2.symm)

private lemma agree (hK : K.card = 2*d+1) (hY : Y ⊆ K) (hy : Y.card = d)
    {z v : W} (hz : z ∈ K \ Y) (c : W → Bool)
    (hc : Proper ((K.powersetCard (d+1)).erase (K \ Y)) c)
    (hb : Split c (insert v Y)) : c z = c v := by
  have hZ : (K \ Y).card = d+1 := by rw [card_sdiff_of_subset hY, hK, hy]; omega
  have hex : ∃ b, d+1 ≤ (K.filter fun x => c x = b).card := by
    have hh := card_filter_add_card_filter_not (s := K) (fun x => c x = true)
    simp only [Bool.not_eq_true] at hh
    by_cases ht : d+1 ≤ (K.filter fun x => c x = true).card
    · exact ⟨true, ht⟩
    exact ⟨false, by omega⟩
  obtain ⟨b, hlarge⟩ := hex
  have eq := large_class hZ c hc b hlarge
  have hzb := (mem_filter.mp (eq.symm ▸ hz : z ∈ K.filter fun x => c x = b)).2
  obtain ⟨y, hym, hne⟩ := (split_insert _ _ _).mp hb
  have hyb : c y ≠ b := by
    intro h
    have hm : y ∈ K.filter fun x => c x = b := mem_filter.mpr ⟨hY hym, h⟩
    rw [eq] at hm
    exact (mem_sdiff.mp hm).2 hym
  exact hzb.trans ((Bool.not_inj ((Bool.eq_not_of_ne hyb).symm.trans
    (Bool.eq_not_of_ne hne))))

/-- With d+1 vertices colored b and d of the other color,
only the former class can fail to split. -/
private lemma unique_mono (hK : K.card = 2*d+1) {T : Finset W}
    (hT : T ⊆ K) (ht : T.card = d+1) (c : W → Bool) (b : Bool)
    (hc : ∀ x ∈ K, c x = b ↔ x ∈ T) {s : Finset W} (hs : s ∈ K.powersetCard (d+1))
    (hm : ¬ Split c s) : s = T := by
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hs
  have meet : ∃ x ∈ s, x ∈ T := by
    by_contra! h
    have le := card_le_card (show s ⊆ K \ T from fun x hx =>
      mem_sdiff.mpr ⟨sub hx, h x hx⟩)
    rw [card_sdiff_of_subset hT, ht, hK, size] at le
    omega
  obtain ⟨x, hx, hxt⟩ := meet
  refine eq_of_subset_of_card_le ?_ (ht.trans size.symm).le
  intro y hy
  apply (hc y (sub hy)).mp
  have he : c y = c x := by
    by_contra h
    exact hm ⟨y, hy, x, hx, h⟩
  exact he.trans ((hc x (sub hx)).mpr hxt)

end Gadget
/-- N consists of the new vertices. K can also contain the old vertex i v.
The missing edge is K ∖ Y and z is the copy of v. -/
private structure Block (d : ℕ) (i : V ↪ W) (v : V) [DecidableEq W] where
  N : Finset W
  K : Finset W
  Y : Finset W
  y : W
  z : W
  fresh : ∀ x, i x ∉ N
  cover : ∀ w, w ∈ N ∨ ∃ x, i x = w
  enough : d+1 ≤ N.card
  NK : N ⊆ K
  KN : K ⊆ insert (i v) N
  size : K.card = 2*d+1
  YN : Y ⊆ N
  small : Y.card = d
  hy : y ∈ Y
  hz : z ∈ N \ Y

namespace Block
variable [DecidableEq V] [DecidableEq W] {i : V ↪ W} {v : V}
  (B : Block d i v) {E : Graph V} {e : Finset V}

private def graph (E : Graph V) (e : Finset V) : Graph W :=
  (E.erase e).image (Finset.map i) ∪
    insert (insert B.z ((e.erase v).map i)) (insert (insert (i v) B.Y)
      ((B.K.powersetCard (d+1)).erase (B.K \ B.Y)))

private lemma graph_all (E : Graph V) (e : Finset V) (P : Finset W → Prop) :
    (∀ t ∈ B.graph E e, P t) ↔
      (∀ t ∈ E.erase e, P (t.map i)) ∧
      P (insert B.z ((e.erase v).map i)) ∧ P (insert (i v) B.Y) ∧
      ∀ t ∈ (B.K.powersetCard (d+1)).erase (B.K \ B.Y), P t := by
  simp only [graph, forall_mem_union, forall_mem_image, forall_mem_insert]

private lemma uniform (h : Critical (d+1) E) (he : e ∈ E) (hv : v ∈ e) :
    Uniform (d+1) (B.graph E e) := by
  apply (B.graph_all E e (fun s => s.card = d+1)).mpr
  refine ⟨fun t ht => ?_, ?_, ?_, fun t ht => (mem_powersetCard.mp (mem_erase.mp ht).2).2⟩
  · rw [card_map, h.1 _ (mem_erase.mp ht).2]
  · have hz : B.z ∉ (e.erase v).map i := by
      intro hz
      obtain ⟨x, _, hx⟩ := mem_map.mp hz
      exact B.fresh x (hx.symm ▸ (mem_sdiff.mp B.hz).1)
    rw [card_insert_of_notMem hz, card_map, card_erase_add_one hv, h.1 _ he]
  · rw [card_insert_of_notMem (fun hv => B.fresh v (B.YN hv)), B.small]

private lemma impossible (h : Critical (d+1) E) (hv : v ∈ e) :
    ¬ ∃ c, Proper (B.graph E e) c := by
  rintro ⟨c, hc⟩
  obtain ⟨old, repl, bridge, rest⟩ := (B.graph_all E e (Split c)).mp hc
  have hz := mem_sdiff.mp B.hz
  have eq := agree B.size (B.YN.trans B.NK) B.small
    (mem_sdiff.mpr ⟨B.NK hz.1, hz.2⟩) c rest bridge
  refine h.2.2.1 ⟨c ∘ i, fun t ht => ?_⟩
  by_cases hte : t = e
  · subst t
    exact (replace_iff c i hv eq).mp repl
  exact (split_map c i t).mp (old _ (mem_erase.mpr ⟨hte, ht⟩))

omit [DecidableEq V] in
private lemma extend (f : V → Bool) (T : Finset W) (b : Bool)
    (ht : i v ∈ B.K → (f v = b ↔ i v ∈ T)) :
    ∃ c : W → Bool, c ∘ i = f ∧ ∀ w ∈ B.K, (c w = b ↔ w ∈ T) := by
  let g (w) := if w ∈ T then b else !b
  refine ⟨Function.extend i f g, funext (i.injective.extend_apply f g), ?_⟩
  intro w hw
  rcases mem_insert.mp (B.KN hw) with rfl | hn
  · rw [i.injective.extend_apply]
    exact ht hw
  have hne : ¬ ∃ x, i x = w := by
    rintro ⟨x, rfl⟩
    exact B.fresh x hn
  rw [Function.extend_apply' _ _ _ hne]
  by_cases hw' : w ∈ T <;> simp [g, hw']

private lemma force_old (h : Critical (d+1) E) (he : e ∈ E) (hv : v ∈ e)
    {s : Finset V} (hs : s ∈ E.erase e) :
    ∃ c, Proper ((B.graph E e).erase (s.map i)) c := by
  obtain ⟨hne, hsE⟩ := mem_erase.mp hs
  obtain ⟨f, hf⟩ := h.2.2.2 s hsE
  have hyk := B.YN.trans B.NK
  have hvy : i v ∉ B.Y := fun hv' => B.fresh v (B.YN hv')
  obtain ⟨c, old, color⟩ := B.extend f (B.K \ B.Y) (f v) (fun hkv =>
    iff_of_true rfl (mem_sdiff.mpr ⟨hkv, hvy⟩))
  have cv : c (i v) = f v := congrFun old v
  have hz := mem_sdiff.mp B.hz
  have zk := B.NK hz.1
  have cz := (color B.z zk).mpr (mem_sdiff.mpr ⟨zk, hz.2⟩)
  have all : ∀ t ∈ B.graph E e, t ≠ s.map i → Split c t := by
    apply (B.graph_all E e (fun t => t ≠ s.map i → Split c t)).mpr
    refine ⟨fun t ht hts => ?_, fun _ => ?_, fun _ => ?_, fun t ht _ => ?_⟩
    · rw [split_map, old]
      exact hf t (mem_erase.mpr ⟨fun h => hts (congrArg (Finset.map i) h), (mem_erase.mp ht).2⟩)
    · rw [replace_iff c i hv (cz.trans cv.symm), old]
      exact hf e (mem_erase.mpr ⟨hne.symm, he⟩)
    · apply (split_insert _ _ _).mpr
      refine ⟨B.y, B.hy, fun heq => ?_⟩
      exact (mem_sdiff.mp ((color B.y (hyk B.hy)).mp (heq.trans cv))).2 B.hy
    · by_contra hm
      have size : (B.K \ B.Y).card = d+1 := by
        rw [card_sdiff_of_subset hyk, B.small, B.size]; omega
      exact (mem_erase.mp ht).1
        (unique_mono B.size sdiff_subset size c _ color (mem_erase.mp ht).2 hm)
  exact ⟨c, fun t ht => all t (mem_erase.mp ht).2 (mem_erase.mp ht).1⟩

/-- Color the old graph properly away from e. Every (d+1)-set of new
vertices containing y and z can be made the sole monochrome edge. -/
private def extras : Graph W :=
  (B.N.powersetCard (d+1)).filter fun t => B.y ∈ t ∧ B.z ∈ t

private lemma force_extra (hd : 2 ≤ d) (h : Critical (d+1) E) (he : e ∈ E) (hv : v ∈ e)
    {T : Finset W} (hT : T ∈ B.extras) :
    ∃ c, Proper ((B.graph E e).erase T) c := by
  obtain ⟨hmem, hy, hz⟩ := mem_filter.mp hT
  obtain ⟨sub, size⟩ := mem_powersetCard.mp hmem
  obtain ⟨f, hf⟩ := h.2.2.2 e he
  have same (x : V) (hx : x ∈ e) : f x = f v := by
    by_contra hn
    refine h.2.2.1 ⟨f, fun t ht => ?_⟩
    by_cases hte : t = e
    · subst t
      exact ⟨x, hx, v, hv, hn⟩
    exact hf t (mem_erase.mpr ⟨hte, ht⟩)
  obtain ⟨c, old, color⟩ := B.extend f T (!(f v)) (fun _ =>
    iff_of_false (Bool.not_ne_self _).symm (fun h' => B.fresh v (sub h')))
  have tk := sub.trans B.NK
  have diff (w) (hw : w ∈ T) : c w ≠ f v := by
    rw [(color w (tk hw)).mpr hw]
    exact Bool.not_ne_self _
  have all : ∀ t ∈ B.graph E e, t ≠ T → Split c t := by
    apply (B.graph_all E e (fun t => t ≠ T → Split c t)).mpr
    refine ⟨fun t ht _ => ?_, fun _ => ?_, fun _ => ?_, fun t ht hne => ?_⟩
    · rw [split_map, old]
      exact hf t ht
    · obtain ⟨x, hx, hne⟩ := exists_mem_ne (by rw [h.1 e he]; omega : 1 < e.card) v
      apply (split_insert _ _ _).mpr
      refine ⟨i x, mem_map.mpr ⟨x, mem_erase.mpr ⟨hne, hx⟩, rfl⟩, ?_⟩
      have ci : c (i x) = f v := (congrFun old x).trans (same x hx)
      exact fun heq => diff B.z hz (heq.symm.trans ci)
    · exact (split_insert _ _ _).mpr ⟨B.y, B.hy, fun heq =>
        diff B.y hy (heq.trans (congrFun old v))⟩
    · by_contra hm
      exact hne (unique_mono B.size tk size c _ color (mem_erase.mp ht).2 hm)
  exact ⟨c, fun t ht => all t (mem_erase.mp ht).2 (mem_erase.mp ht).1⟩

omit [DecidableEq V] in
private lemma extra_cover (hd : 2 ≤ d) {w : W} (hw : w ∈ B.N) :
    ∃ t ∈ B.extras, w ∈ t := by
  have sub : ({w, B.y, B.z} : Finset W) ⊆ B.N := by
    simp [insert_subset_iff, hw, B.YN B.hy, (mem_sdiff.mp B.hz).1]
  have small : ({w, B.y, B.z} : Finset W).card ≤ d+1 := by
    have a := card_insert_le w ({B.y, B.z} : Finset W)
    have b := card_insert_le B.y ({B.z} : Finset W)
    rw [card_singleton] at b
    omega
  obtain ⟨t, hm, ht, size⟩ := exists_subsuperset_card_eq sub small B.enough
  exact ⟨t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht, size⟩,
    hm (by simp), hm (by simp)⟩, hm (by simp)⟩

include B in
private lemma extract [Fintype W] (hd : 2 ≤ d) (h : Critical (d+1) E)
    (he : e ∈ E) (hv : v ∈ e) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Graph U),
      Critical (d+1) H ∧ Fintype.card U = Fintype.card W ∧ E.card ≤ H.card := by
  let A := (E.erase e).image (Finset.map i)
  let J := A ∪ B.extras
  have force (j : ↥J) : ∃ c, Proper ((B.graph E e).erase j.val) c := by
    rcases mem_union.mp j.property with hA | hT
    · obtain ⟨s, hs, hj⟩ := mem_image.mp hA
      rw [← hj]
      exact B.force_old h he hv hs
    exact B.force_extra hd h he hv hT
  have cover (w : W) : ∃ j : ↥J, w ∈ j.val := by
    rcases B.cover w with hw | ⟨x, rfl⟩
    · obtain ⟨t, ht, hw'⟩ := B.extra_cover hd hw
      exact ⟨⟨t, mem_union_right _ ht⟩, hw'⟩
    obtain ⟨s, hs, hx⟩ := old_cover hd h he x
    exact ⟨⟨s.map i, mem_union_left _ (mem_image_of_mem _ hs)⟩, mem_map.mpr ⟨x, hx, rfl⟩⟩
  have count : E.card ≤ J.card := by
    obtain ⟨t, ht, hz⟩ := B.extra_cover hd (mem_sdiff.mp B.hz).1
    have hnot : t ∉ A := by
      intro hA
      obtain ⟨s, _, rfl⟩ := mem_image.mp hA
      obtain ⟨x, _, hx⟩ := mem_map.mp hz
      exact B.fresh x (hx.symm ▸ (mem_sdiff.mp B.hz).1)
    have lt : A.card < J.card := card_lt_card
      ((ssubset_iff_of_subset subset_union_left).mpr ⟨t, mem_union_right _ ht, hnot⟩)
    unfold A at lt
    rw [card_image_of_injective _ (map_injective i)] at lt
    rw [← card_erase_add_one he]
    exact lt
  obtain ⟨U, inst, dec, H, crit, lo, hi, size⟩ := ManyConstruction.extract
    (B.graph E e) (B.uniform h he hv) (B.impossible h hv)
    (fun j : ↥J => j.val) Subtype.val_injective force (Function.Embedding.refl W) cover
  rw [Fintype.card_coe] at size
  exact ⟨U, inst, dec, H, crit, le_antisymm hi lo, count.trans size⟩

end Block
end Padding

/-- Add 2d or 2d+1 vertices to a critical (d+1)-uniform hypergraph,
keeping every vertex covered and at least the original number of edges. -/
theorem pad_step {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    {E : Graph V} (h : Critical (d+1) E) (a : ℕ) (ha : a = 2*d ∨ a = 2*d+1) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : Graph W),
      Critical (d+1) G ∧ Fintype.card W = Fintype.card V + a ∧ E.card ≤ G.card := by
  have ne : E.Nonempty := by
    by_contra hn
    exact h.2.2.1 ⟨fun _ => false, fun e he => (hn ⟨e, he⟩).elim⟩
  obtain ⟨e, he⟩ := ne
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < e.card by rw [h.1 e he]; omega)
  let W := V ⊕ Fin a
  let i : V ↪ W := Function.Embedding.inl
  let N : Finset W := univ.map Function.Embedding.inr
  have fresh (x) : i x ∉ N := by
    intro hm
    obtain ⟨y, _, hy⟩ := mem_map.mp hm
    cases hy
  have cover (w : W) : w ∈ N ∨ ∃ x, i x = w := by
    rcases w with x | j
    · exact .inr ⟨x, rfl⟩
    exact .inl (mem_map.mpr ⟨j, mem_univ _, rfl⟩)
  have size : N.card = a := by simp [N]
  have enough : d+1 ≤ N.card := by omega
  obtain ⟨K, nk, kn, hk⟩ := exists_subsuperset_card_eq
    (show N ⊆ insert (i v) N from subset_insert _ _)
    (show N.card ≤ 2*d+1 by omega) (by rw [card_insert_of_notMem (fresh v)]; omega)
  obtain ⟨Y, yn, hy⟩ := exists_subset_card_eq (show d ≤ N.card by omega)
  obtain ⟨y, hym⟩ := card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨z, hzm⟩ := card_pos.mp (show 0 < (N \ Y).card by
    rw [card_sdiff_of_subset yn]; omega)
  let B : Padding.Block d i v :=
    ⟨N, K, Y, y, z, fresh, cover, enough, nk, kn, hk, yn, hy, hym, hzm⟩
  obtain ⟨U, inst, dec, H, hH, hu, count⟩ := B.extract hd h he hv
  exact ⟨U, inst, dec, H, hH, hu.trans (by simp [W]), count⟩

end Toft

#print axioms Toft.pad_step

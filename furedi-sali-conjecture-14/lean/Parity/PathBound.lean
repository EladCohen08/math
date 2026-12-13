import Parity.PathLayers

/-! The upper bound of Füredi and Sali, calculated over the binary field. -/
namespace PartitionPath
open Finset

abbrev K := ZMod 2
def bit (b : Bool) : K := if b then 1 else 0
def normBit (f : Paint) (i : ℕ) := bit (f i ^^ f 0)
def mono (S : Edge) (f : Paint) : K := ∏ i ∈ S, normBit f i

def orient (r : Row) (b : Bool) (f : Paint) :=
  ∏ i ∈ r.set, (normBit f i + bit (!(r.paint i ^^ b)))

def detector (r : Row) (f : Paint) : K := orient r false f - orient r true f

lemma bit_test (x y z b : Bool) :
    (bit (x ^^ z) + bit (!(y ^^ b)) = 0 ↔ x ≠ (y ^^ (b ^^ z))) ∧
    (bit (x ^^ z) + bit (!(y ^^ b)) = 1 ↔ x = (y ^^ (b ^^ z))) := by
  cases x <;> cases y <;> cases z <;> cases b <;> decide

lemma vanish (r : Row) (f : Paint) (h : ¬Matches r.set f r.paint) : detector r f = 0 := by
  have he (b) : orient r b f = 0 := by
    have hx : ¬∀ i ∈ r.set, f i = (r.paint i ^^ (b ^^ f 0)) := fun a => h ⟨_,a⟩
    push Not at hx
    obtain ⟨i,hi,hne⟩ := hx
    exact prod_eq_zero hi ((bit_test _ _ _ _).1.mpr hne)
  rw [detector,he,he,sub_self]

lemma diag (r : Row) (h : r.set.Nonempty) : detector r r.paint ≠ 0 := by
  have a : orient r (r.paint 0) r.paint = 1 := by
    exact prod_eq_one fun i _ => (bit_test _ _ _ _).2.mpr (by simp)
  have b : orient r (!r.paint 0) r.paint = 0 := by
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero hi ((bit_test _ _ _ _).1.mpr
      (by cases r.paint 0 <;> cases r.paint i <;> decide))
  unfold detector
  cases e : r.paint 0 <;> simp [e] at a b <;> simp [a,b]

def support (n k : ℕ) :=
  (range k).biUnion fun d => powersetCard d ((range n).erase 0)

lemma support_size (n k) : (support n k).card = bound n k := by
  have card : ((range n).erase 0).card = n-1 := by
    cases n with
    | zero => simp
    | succ n => rw [card_erase_of_mem (by simp),card_range]
  unfold support bound
  rw [card_biUnion]
  · simp [card_powersetCard,card]
  intro i _ j _ h
  exact disjoint_left.mpr fun s hi hj =>
    h ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

def space (n k : ℕ) := Submodule.span K (Set.range (fun s : support n k => mono s.val))

lemma expansion (r : Row) (b : Bool) (f : Paint) :
    orient r b f =
      (∑ s ∈ r.set.powerset.erase r.set, (∏ i ∈ r.set \ s, bit (!(r.paint i ^^ b))) * mono s f) +
      mono r.set f := by
  unfold orient
  rw [prod_add,← sum_erase_add _ _ (mem_powerset_self r.set)]
  simp [mono,mul_comm]

lemma detector_mem {n k : ℕ} (r : Row) (h : r.set ⊆ range n) (hk : r.set.card = k) :
    detector r ∈ space n k := by
  have part (b : Bool) : orient r b - mono r.set ∈ space n k := by
    have eq : orient r b - mono r.set =
        ∑ s ∈ r.set.powerset.erase r.set, (∏ i ∈ r.set \ s, bit (!(r.paint i ^^ b))) • mono s := by
      ext f
      simp [Pi.sub_apply,expansion,Finset.sum_apply]
    rw [eq]
    apply Submodule.sum_mem
    intro s hs
    apply Submodule.smul_mem
    by_cases h0 : 0 ∈ s
    · have ez : mono s = 0 := by
        ext f
        exact prod_eq_zero h0 (by simp [normBit,bit])
      rw [ez]
      exact Submodule.zero_mem _
    obtain ⟨ne,sub⟩ := mem_erase.mp hs
    have hsub := mem_powerset.mp sub
    have lt : s.card < k := hk ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,ne⟩)
    have hsupp : s ∈ support n k :=
      mem_biUnion.mpr ⟨s.card,mem_range.mpr lt,
        mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr
          ⟨by grind,h (hsub hi)⟩,rfl⟩⟩
    exact Submodule.subset_span (Set.mem_range_self (⟨s,hsupp⟩ : support n k))
  have hd : detector r = (orient r false - mono r.set) - (orient r true - mono r.set) := by
    funext f
    simp [detector]
  rw [hd]
  exact Submodule.sub_mem _ (part false) (part true)

/-- Theorem 7 of Füredi and Sali. -/
theorem upper {n k : ℕ} (hk : 1 ≤ k) {R : List Row} (h : Critical n k R) :
    R.length ≤ bound n k := by
  let A (i : Fin R.length) : space n k :=
    ⟨detector (R.get i),detector_mem _ (h.1 _ (List.get_mem R i)).1
      (h.1 _ (List.get_mem R i)).2⟩
  have li : LinearIndependent K A := by
    refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
    by_contra hi
    let T := univ.filter fun j => c j ≠ 0
    have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let j := T.max' ht
    have hj : c j ≠ 0 := (mem_filter.mp (T.max'_mem ht)).2
    have ev := congrArg (fun x : space n k => x.val (R.get j).paint) he
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Submodule.coe_zero,Pi.zero_apply,A] at ev
    rw [sum_eq_single_of_mem j (mem_univ j) (by
      intro l _ ne
      by_cases hc : c l = 0
      · rw [hc,zero_mul]
      have le : l ≤ j := le_max' T _ (mem_filter.mpr ⟨mem_univ _,hc⟩)
      have pr := List.pairwise_iff_get.mp h.2 l j (lt_of_le_of_ne le ne)
      rw [vanish _ _ pr.2,mul_zero])] at ev
    exact diag _ (card_pos.mp (by rw [(h.1 _ (List.get_mem R j)).2];omega))
      ((mul_eq_zero.mp ev).resolve_left hj)
  have hf : Module.Finite K (space n k) := Module.Finite.span_of_finite K (Set.finite_range _)
  have hu := li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hu
  have he := finrank_range_le_card (R := K) (fun s : support n k => mono s.val)
  rw [Fintype.card_coe,support_size] at he
  exact hu.trans he

end PartitionPath

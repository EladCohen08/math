import Parity.PathExact

namespace PartitionPath
open Finset

theorem count_upper {n k t : ℕ} (h : Prescribed n k t) : t ≤ n.choose k := by
  obtain ⟨E,A,C,inj,he,_⟩ := h
  let e : Fin t → ↥(powersetCard k (range n)) :=
    fun i => ⟨E i,mem_powersetCard.mpr ⟨(he i).1,(he i).2.1⟩⟩
  have hu := Fintype.card_le_of_injective e
    (show Function.Injective e from fun _ _ eq => inj (congrArg Subtype.val eq))
  simpa [card_powersetCard] using hu

namespace Check
abbrev Code := ℕ × ℕ

def decode (n : ℕ) (r : Code) : Row :=
  ⟨((List.range n).filter r.1.testBit).toFinset,r.2.testBit,r.2.testBit 0,r.2.testBit (n-1)⟩

def apart (r t : Code) : Bool :=
  let z := r.1 &&& (r.2 ^^^ t.2)
  r.1 != t.1 && z != 0 && z != r.1

def verify (n k : ℕ) : List Code → Bool
  | [] => true
  | r :: T => decide (r.1 < 2^n) && (((List.range n).filter r.1.testBit).length == k)
      && T.all (apart r) && verify n k T

variable {n : ℕ} {r t : Code} {T : List Code}

lemma mask (h : r.1 < 2^n) (i : ℕ) :
    i ∈ (decode n r).set ↔ r.1.testBit i = true := by
  simp only [decode,List.mem_toFinset,List.mem_filter,List.mem_range]
  exact and_iff_right_of_imp fun he => by
    by_contra! hi
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hi))] at he
    contradiction

lemma correct (hr : r.1 < 2^n) (ht : t.1 < 2^n) (h : apart r t = true) :
    Before (decode n r) (decode n t) := by
  simp only [apart,Bool.and_eq_true,bne_iff_ne] at h
  constructor
  · intro eq
    apply h.1.1
    apply Nat.eq_of_testBit_eq
    intro i
    have a := (mask hr i).symm.trans (by rw [eq,mask ht])
    simpa using a
  rintro ⟨b,hb⟩
  have test (i) : (r.1 &&& (r.2 ^^^ t.2)).testBit i = (r.1.testBit i && b) := by
    rw [Nat.testBit_and,Nat.testBit_xor]
    cases e : r.1.testBit i
    · rfl
    have H : t.2.testBit i = (r.2.testBit i ^^ b) := hb i ((mask hr i).mpr e)
    rw [H]
    cases r.2.testBit i <;> cases b <;> rfl
  cases b
  · exact h.1.2 (Nat.eq_of_testBit_eq fun i => by simp [test])
  · exact h.2 (Nat.eq_of_testBit_eq fun i => by simp [test])

lemma sound {k : ℕ} (h : verify n k T = true) :
    Critical n k (T.map (decode n)) ∧ ∀ r ∈ T, r.1 < 2^n := by
  induction T with
  | nil => simp [Critical]
  | cons r T ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨⟨hg,hp⟩,ht⟩ := ih h.2
    obtain ⟨⟨hr,hc⟩,ha⟩ := h.1
    rw [List.map_cons]
    refine ⟨⟨List.forall_mem_cons.mpr ⟨⟨?_,?_⟩,hg⟩,List.pairwise_cons.mpr ⟨?_,hp⟩⟩,
      List.forall_mem_cons.mpr ⟨hr,ht⟩⟩
    · intro i hi
      simp [decode] at hi
      exact mem_range.mpr hi.1
    · exact (List.toFinset_card_of_nodup (List.nodup_range.filter _)).trans hc
    · exact List.forall_mem_map.mpr fun t he => correct hr (ht t he) (ha t he)

theorem witness (n : ℕ) (T : List Code) (ok : verify n 4 T = true)
    (count : T.length = min (n.choose 4) (bound n 4)) :
    Prescribed n 4 (min (n.choose 4) (bound n 4)) := by
  simpa only [List.length_map,count] using to_sets (sound ok).1

end Check
end PartitionPath

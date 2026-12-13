import Parity.PathVerify

namespace PartitionPath
open Finset

variable {n k : ℕ}

lemma Full.rev {L : List ℕ} (h : Full L k 1) : Full L.reverse k 1 := by
  obtain ⟨C,hc⟩ := h
  exact ⟨C,fun i d hd => (hc i d hd).reverse⟩

theorem extend_full {L : List ℕ} (h : Full L (k+1) 1) (g : Full L k 1)
    (hv : v ∉ L) (hne : L ≠ []) : Full (v::L) (k+1) 1 := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := g
  let C (s : Edge) := if v ∈ s then ((0 : Fin 1),(B (s.erase v)).2+1) else A s
  have old (d) (hd : d < k+1) : Has L (k+1) d (fun s => C s = (0,d)) := by
    apply (ha 0 d hd).mono
    intro s hs _ e
    have nv : v ∉ s := fun h => hv (List.mem_toFinset.mp (hs h))
    simp [C,nv,e]
  refine ⟨C,fun i d hd => ?_⟩
  have : i = 0 := Subsingleton.elim _ _
  subst i
  cases d with
  | zero => exact stay hv (old _ hd)
  | succ d =>
    refine step hne hv (old _ hd) ((hb 0 d (by omega)).mono ?_)
    intro s hs _ e
    have nv : v ∉ s := fun h => hv (List.mem_toFinset.mp (hs h))
    simp [C,liftP,nv,e]

theorem propagation (h : Full (List.range n) (k+1) 1)
    (hk : 1 ≤ k) (hn : 2^(k-1) + (k-1) ≤ n) (N : ℕ) (hN : n ≤ N) :
    Full (List.range N) (k+1) 1 := by
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ N hnN ih =>
    have small : Full (List.range N) k 1 := by
      simpa using full_power (L := List.range N) k 0 hk List.nodup_range (by simpa using hn.trans hnN)
    have pos : 0 < N := lt_of_lt_of_le (by positivity) (hn.trans hnN)
    have ne : (List.range N).reverse ≠ [] := List.length_pos_iff.mp (by simpa)
    have hh := (extend_full ih.rev small.rev (v := N) (by simp) ne).rev
    simpa [List.range_succ] using hh

lemma short_cost (f : Paint) (x y z : Bool) (L : List ℕ) :
    cost x f L z ≤ delta x y + cost y f L z := by
  cases L with
  | nil => exact triD _ _ _
  | cons v L =>
    simp only [cost]
    have := triD x y (f v)
    omega

lemma restricted_cost (p : ℕ → Bool) (f : Paint) (x y) (L : List ℕ) :
    cost x f (L.filter p) y ≤ cost x f L y := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons v L ih =>
    rw [List.filter_cons,cost]
    split
    · rw [cost]
      exact Nat.add_le_add_left (ih _) _
    · exact (ih x).trans (short_cost f x (f v) y L)

namespace Check

def layerCheck (d : ℕ) (D : ℕ → ℕ) (r : Code) : Bool :=
  let a := r.2.testBit 0
  let b := r.2.testBit 10
  let L := List.range 11
  (D r.1 == d) && (cost a r.2.testBit L b == d) &&
    [false,true].all fun z => [false,true].all fun x => [false,true].all fun y =>
      decide (d + delta x (a ^^ z) + delta (b ^^ z) y ≤
        cost x (fun i => r.2.testBit i ^^ z) (L.filter r.1.testBit) y)

def masks (u : Fin (2^11)) := (decode 11 (u.val,0)).set

lemma masks_inj : Function.Injective masks := by
  intro i j eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro x
  have a := (mask (r := (i.val,0)) (n := 11) i.isLt x).symm
  have b := mask (r := (j.val,0)) (n := 11) j.isLt x
  change _ ↔ x ∈ masks i at a
  rw [eq] at a
  simpa using a.trans b

noncomputable def bucket (D : ℕ → ℕ) (s : Edge) := D (Function.invFun masks s).val

lemma layer_sound (d : ℕ) (D : ℕ → ℕ) (T : List Code)
    (hv : verify 11 5 T = true) (hl : T.length = Nat.choose 10 d)
    (hc : T.all (layerCheck d D) = true) :
    Has (List.range 11) 5 d (fun s => ((0 : Fin 1),bucket D s) = (0,d)) := by
  obtain ⟨⟨hg,hp⟩,hm⟩ := sound hv
  refine ⟨T.map (decode 11),by simpa using hl,?_,hp⟩
  rw [List.forall_mem_map]
  intro r hr
  obtain ⟨hs,hk⟩ := hg _ (List.mem_map_of_mem hr)
  have ha := List.all_eq_true.mp hc r hr
  simp only [layerCheck,Bool.and_eq_true,beq_iff_eq] at ha
  refine ⟨by simpa [List.toFinset_range] using hs,hk,?_,ha.1.2,?_⟩
  · have eq : (decode 11 r).set = masks ⟨r.1,hm r hr⟩ := rfl
    rw [eq]
    simp [bucket,Function.leftInverse_invFun masks_inj _,ha.1.1]
  intro f z he x y
  have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ha.2 z
    (by cases z <;> simp)) x (by cases x <;> simp)) y (by cases y <;> simp)
  apply le_trans _ (restricted_cost r.1.testBit f x y (List.range 11))
  have eq := cost_congr (L := (List.range 11).filter r.1.testBit) (f := f)
    (g := fun i => r.2.testBit i ^^ z) (fun i hi => he i (List.mem_toFinset.mpr hi)) x y
  rw [eq]
  exact of_decide_eq_true hx

end Check
end PartitionPath

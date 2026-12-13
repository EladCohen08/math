import Parity.PathCore

namespace PartitionPath
open Finset

variable {L X : List ℕ} {k m : ℕ} {P : Allow}

lemma singleton_top (v : ℕ) (p : P {v}) : Top [v] 1 P := by
  refine ⟨[⟨{v},fun _ => false,false,false⟩], rfl, ?_, by simp⟩
  simp only [List.mem_singleton,forall_eq]
  refine ⟨by simp,by simp,p,rfl,?_⟩
  intro f z h x y
  have e := h v (by simp)
  simp [cost,e]

lemma top_any (hl : L.Nodup) (hne : L ≠ []) (hk : 1 ≤ k) :
    Top L k (fun _ => True) := by
  induction L generalizing k with
  | nil => contradiction
  | cons v L ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp hl
    cases k with
    | zero => omega
    | succ k =>
      by_cases e : L = []
      · subst L
        cases k with
        | zero => exact singleton_top v trivial
        | succ k =>
          exact ⟨[], by simp [Nat.choose_eq_zero_of_lt],by simp, by simp⟩
      cases k with
      | zero => exact stay hv (ih hn e (k := 1) le_rfl)
      | succ k =>
        exact step e hv (ih hn e (k := k+2) (by omega)) (ih hn e (k := k+1) (by omega))

lemma grow (hn : (X ++ L).Nodup) (hne : L ≠ []) (hk : 1 ≤ k)
    (h : ∀ (S : Edge), S ⊆ X.toFinset → ∀ j, 1 ≤ j → j + S.card = k →
      Top L j (fun e => P (e ∪ S))) : Top (X ++ L) k P := by
  induction X generalizing k P with
  | nil => simpa using h ∅ (by simp) k hk (by simp)
  | cons v X ih =>
    rw [List.cons_append,List.nodup_cons] at hn
    have old := ih (P := P) hn.2 hk (fun S hs => h S (hs.trans (by simp)))
    rw [List.cons_append]
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact stay hn.1 old
      | succ k =>
        refine step (by simp [hne]) hn.1 old (ih hn.2 (by omega) ?_)
        intro S hs j hj eq
        have nv : v ∉ S := fun hv => hn.1 (List.mem_append_left L (List.mem_toFinset.mp (hs hv)))
        have hh := h (insert v S) (by simpa using insert_subset_insert v hs) j hj
          (by rw [card_insert_of_notMem nv]; omega)
        simpa [liftP,Finset.union_insert] using hh

lemma grow_right (hn : (L ++ X).Nodup) (hne : L ≠ []) (hk : 1 ≤ k)
    (h : ∀ (S : Edge), S ⊆ X.toFinset → ∀ j, 1 ≤ j → j + S.card = k →
      Top L j (fun e => P (e ∪ S))) : Top (L ++ X) k P := by
  have rev : Top (X.reverse ++ L.reverse) k P :=
    grow (by rw [← List.reverse_append,List.nodup_reverse]; exact hn) (by simpa) hk
      (fun S hs j hj he => (h S (by simpa using hs) j hj he).reverse)
  simpa using (show Top (X.reverse ++ L.reverse).reverse k P from Has.reverse rev)

def Packed (L : List ℕ) (k m : ℕ) : Prop :=
  ∃ C : Edge → Fin m, ∀ i : Fin m, Top L k (fun s => C s = i)

lemma one_packed (hl : L.Nodup) (hm : m ≤ L.length) (hp : 0 < m) : Packed L 1 m := by
  classical
  let : NeZero m := ⟨hp.ne'⟩
  let u : Fin m → ℕ := fun i => L.get (Fin.castLE hm i)
  have hu : Function.Injective u :=
    fun _ _ h => Fin.castLE_injective hm (hl.get_inj_iff.mp h)
  let a : Fin m → Edge := fun i => {u i}
  have ha : Function.Injective a := by
    intro i j h
    exact hu (by simpa [a] using h)
  refine ⟨Function.invFun a,fun i => ?_⟩
  have hv : u i ∈ L := List.get_mem _ _
  obtain ⟨A,B,eq⟩ := List.append_of_mem hv
  rw [eq] at hl ⊢
  have hb := (List.nodup_append.mp hl).2.1
  refine grow hl (by simp) (by omega) ?_
  intro S hs j hj he
  have sj : j = 1 := by omega
  have se : S = ∅ := card_eq_zero.mp (by omega)
  subst j S
  simp only [Finset.union_empty]
  change Top ([u i] ++ B) 1 _
  refine grow_right hb (by simp) le_rfl ?_
  intro T ht j hj he
  have sj : j = 1 := by omega
  have se : T = ∅ := card_eq_zero.mp (by omega)
  subst j T
  simp only [Finset.union_empty]
  exact singleton_top _ (Function.leftInverse_invFun ha i)


def Palette (L : List ℕ) (k m : ℕ) :=
  ∃ C : Edge → Fin m, ∀ j, 1 ≤ j → j < k → ∀ i : Fin m, Top L j (fun s => C s = i)

lemma palette [NeZero m] (h : ∀ j, 1 ≤ j → j < k → Packed L j m) : Palette L k m := by
  classical
  have all : ∀ j, ∃ C : Edge → Fin m, 1 ≤ j → j < k → ∀ i, Top L j (fun s => C s = i) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j < k
    · obtain ⟨C,hC⟩ := h j hj.1 hj.2
      exact ⟨C, fun _ _ => hC⟩
    exact ⟨fun _ => 0,by grind⟩
  choose C hc using all
  exact ⟨fun e => C e.card e, fun j hj lt i =>
    Has.mono (hc j hj lt i) (by intro e _ he; simpa only [he] using (id : C j e = i → C j e = i))⟩

lemma slices {s t : Edge} (hn : (L ++ X).Nodup)
    (hs : s ⊆ L.toFinset) (ht : t ⊆ X.toFinset) :
    (s ∪ t) ∩ L.toFinset = s ∧ (s ∪ t) ∩ X.toFinset = t := by
  have D := (List.nodup_append.mp hn).2.2
  have a : Disjoint s X.toFinset := disjoint_left.mpr fun i hi hj =>
    D i (List.mem_toFinset.mp (hs hi)) i (List.mem_toFinset.mp hj) rfl
  have b : Disjoint t L.toFinset := disjoint_left.mpr fun i hi hj =>
    D i (List.mem_toFinset.mp hj) i (List.mem_toFinset.mp (ht hi)) rfl
  simp [union_inter_distrib_right,inter_eq_left.mpr hs,inter_eq_left.mpr ht,
    disjoint_iff_inter_eq_empty.mp a,disjoint_iff_inter_eq_empty.mp b]

/-- Cross edges are colored by addition. After fixing the part on either
side, every color still has a complete lower-dimensional family. -/
lemma pack_split [NeZero m] (hn : (L ++ X).Nodup) (hl : L ≠ []) (hx : X ≠ []) (hk : 1 ≤ k)
    (old : Packed L k m) (right : Packed X k m)
    (lh : Palette L k (m+m)) (rh : Palette X k (m+m)) :
    Packed (L ++ X) k (m+m) := by
  let : NeZero (m+m) := ⟨by have := NeZero.ne m; omega⟩
  obtain ⟨A,ha⟩ := old
  obtain ⟨F,hf⟩ := right
  let join : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  obtain ⟨B,hb⟩ := lh
  obtain ⟨C,hc⟩ := rh
  let col : Edge → Edge → Fin (m+m) := fun s t =>
    if s = ∅ then join (.inr (F t)) else if t = ∅ then join (.inl (A s)) else B s + C t
  let D (e : Edge) := col (e ∩ L.toFinset) (e ∩ X.toFinset)
  have dc (s t) (hs : s ⊆ L.toFinset) (ht : t ⊆ X.toFinset) :
      D (s ∪ t) = col s t := by
    obtain ⟨a,b⟩ := slices hn hs ht
    unfold D
    rw [a,b]
  refine ⟨D,fun i => ?_⟩
  obtain ⟨i,rfl⟩ := join.surjective i
  cases i with
  | inr i =>
    refine grow hn hx hk ?_
    intro S hs j hj eq
    by_cases he : S = ∅
    · have e : j = k := by simpa [he] using eq
      subst j
      refine Has.mono (hf i) ?_
      intro s hsub _ hp
      rw [union_comm,dc S s hs hsub]
      simp [col,he,hp]
    have lt : j < k := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega
    refine Has.mono (hc j hj lt (join (.inr i) - B S)) ?_
    intro s hsub hcard hp
    have ns : s ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    rw [union_comm,dc S s hs hsub]
    simp [col,he,ns,hp]
  | inl i =>
    refine grow_right hn hl hk ?_
    intro S hs j hj eq
    by_cases he : S = ∅
    · have e : j = k := by simp [he] at eq; exact eq
      subst j
      refine Has.mono (ha i) ?_
      intro s hsub hcard hp
      have ns : s ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
      rw [dc s S hsub hs]
      simp [col,he,ns,hp]
    have lt : j < k := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr he); omega
    refine Has.mono (hb j hj lt (join (.inl i) - C S)) ?_
    intro s hsub hcard hp
    have ns : s ≠ ∅ := nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
    rw [dc s S hsub hs]
    simp [col,he,ns,hp]


/-- A power-of-two number of disjoint top layers on any sufficiently long line. -/
theorem top_power (k a : ℕ) (hk : 1 ≤ k) (hl : L.Nodup)
    (h : 2^(a + (k-1)) ≤ L.length) : Packed L k (2^a) := by
  induction k using Nat.strong_induction_on generalizing L a with
  | ind k ik =>
    by_cases e : k = 1
    · subst k
      exact one_packed hl (by simpa using h) (by positivity)
    induction a generalizing L with
    | zero =>
      have hne : L ≠ [] := List.length_pos_iff.mp (lt_of_lt_of_le (by positivity) h)
      rw [pow_zero]
      exact ⟨fun _ => 0,fun i => Has.mono (top_any hl hne hk)
        (by intro s _ _ _; exact Subsingleton.elim _ _)⟩
    | succ a ih =>
      let t := 2^(a+(k-1))
      have tp : 0 < t := by unfold t; positivity
      have size : t + t ≤ L.length := by
        rw [show a + 1 + (k-1) = a + (k-1) + 1 by omega,pow_succ,mul_two] at h
        exact h
      let A := L.take t
      let B := L.drop t
      have ea : t ≤ A.length := by simp [A]; omega
      have eb : t ≤ B.length := by simp [B]; omega
      have eq : A ++ B = L := List.take_append_drop _ _
      have hn : (A ++ B).Nodup := by rwa [eq]
      have aux {X : List ℕ} (hx : X.Nodup) (hs : t ≤ X.length) : Palette X k (2^a+2^a) := by
        rw [← mul_two,← pow_succ]
        apply palette
        intro j hj hjk
        apply ik j hjk (a+1) hj hx
        apply le_trans _ hs
        unfold t
        exact Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨na,nb,_⟩ := List.nodup_append.mp hn
      have pa := ih na ea
      have pb := ih nb eb
      rw [pow_succ,mul_two,← eq]
      exact pack_split hn (List.length_pos_iff.mp (by omega))
        (List.length_pos_iff.mp (by omega)) hk pa pb (aux na ea) (aux nb eb)

end PartitionPath

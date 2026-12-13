import Parity.PathPack

namespace PartitionPath
open Finset

variable {L : List ℕ} {k m v : ℕ}

def Full (L : List ℕ) (k m : ℕ) : Prop :=
  ∃ C : Edge → Fin m × ℕ, ∀ (i : Fin m) (d : ℕ), d < k →
    Has L k d (fun s => C s = (i,d))

lemma full_step (hne : L ≠ []) (hv : v ∉ L) (hk : 1 ≤ k)
    (hi : Packed L (k+1) m) (lo : Full L k (m+m)) : Full (v::L) (k+1) m := by
  obtain ⟨H,ht⟩ := hi
  obtain ⟨C,hc⟩ := lo
  let join : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  let red : Fin m × ℕ → Sum (Fin m) (Fin m) → Fin m × ℕ :=
    fun p => Sum.elim (fun i => (i,p.2)) (fun i => (i,p.2+1))
  let D (s : Edge) : Fin m × ℕ :=
    if v ∈ s then
      let t := C (s.erase v)
      red (H s,t.2) (join.symm t.1)
    else (H s,k)
  have left (i : Fin m) d (s : Edge) (h : v ∉ s ∧ C s = (join (.inl i),d)) :
      D (insert v s) = (i,d) := by simp [D,h.1,h.2,red]
  have right (i : Fin m) d (s : Edge) (h : v ∉ s ∧ C s = (join (.inr i),d)) :
      D (insert v s) = (i,d+1) := by simp [D,h.1,h.2,red]
  have lower (i : Fin m ⊕ Fin m) d (hd : d < k) :
      Has L k d (fun s => v ∉ s ∧ C s = (join i,d)) :=
    (hc (join i) d hd).mono fun _ hs _ he =>
      ⟨fun h => hv (List.mem_toFinset.mp (hs h)),he⟩
  refine ⟨D,fun i d hd => ?_⟩
  by_cases e : d = k
  · subst d
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    refine step hne hv (Has.mono (ht i) ?_) ((lower (.inr i) t (by omega)).mono ?_)
    · intro s hs _ he
      have n : v ∉ s := fun h => hv (List.mem_toFinset.mp (hs h))
      simp [D,n,he]
    · exact fun s _ _ => right i t s
  cases d with
  | zero =>
    exact zero_step hne hv ((lower (.inl i) 0 hk).mono (fun s _ _ => left i 0 s))
  | succ d =>
    refine pairstep hne hv (lower (.inl i) (d+1) (by omega))
      (lower (.inr i) d (by omega)) ?_ (left i _) (right i _)
    intro s h1 h2
    have eq := congrArg Prod.snd (h1.2.symm.trans h2.2)
    simp at eq

theorem full_power (k a : ℕ) (hk : 1 ≤ k) (hl : L.Nodup)
    (h : 2^(a+(k-1)) + (k-1) ≤ L.length) : Full L k (2^a) := by
  induction k generalizing L a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨C,hc⟩ := top_power 1 a hk hl (by simpa using h)
      refine ⟨fun e => (C e,0),fun i d hd => ?_⟩
      have : d = 0 := by omega
      subst d
      exact Has.mono (hc i) (by intro s _ _ he; simp [he])
    | succ k =>
      cases L with
      | nil => simp at h
      | cons v L =>
        obtain ⟨hv,hn⟩ := List.nodup_cons.mp hl
        rw [List.length_cons] at h
        change 2^(a+(k+2-1))+(k+2-1) ≤ L.length + 1 at h
        have hpow : 0 < 2^(a+(k+2-1)) := by positivity
        have lo := ih (L := L) (a+1) (by omega) hn (by
          rw [show a+1+(k+1-1) = a+(k+2-1) by omega]
          omega)
        rw [pow_succ,mul_two] at lo
        exact full_step (List.length_pos_iff.mp (by omega)) hv (by omega)
          (top_power (k+2) a hk hn (by omega)) lo

/-- One prescribed (unordered) bipartition on each distinct k-set.
The witness gives the prescription by restriction to its own set. -/
def Critical (n k : ℕ) (R : List Row) : Prop :=
  (∀ r ∈ R, r.set ⊆ range n ∧ r.set.card = k) ∧ R.Pairwise Before

def bound (n k : ℕ) := ∑ d ∈ range k, (n-1).choose d

lemma assemble {n : ℕ} (h : Full (List.range n) k 1) :
    ∃ R, Critical n k R ∧ R.length = bound n k := by
  obtain ⟨C,hc⟩ := h
  have H : ∀ d : ℕ, ∃ R : List Row, d < k →
      R.length = (n-1).choose d ∧
      (∀ r ∈ R, Good (List.range n) k d (fun e => C e = (0,d)) r) ∧ R.Pairwise Before := by
    intro d
    by_cases hd : d < k
    · obtain ⟨R,l,g,p⟩ := hc 0 d hd
      exact ⟨R,fun _ => ⟨by simpa using l,g,p⟩⟩
    exact ⟨[],fun h => (hd h).elim⟩
  choose T ht using H
  let U := (List.range k).reverse
  have hu (i) : i ∈ U ↔ i < k := by simp [U]
  refine ⟨(U.map T).flatten,⟨?_,List.pairwise_flatten.mpr ⟨?_,?_⟩⟩,?_⟩
  · intro r hr
    obtain ⟨Z,hz,he⟩ := List.mem_flatten.mp hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    obtain ⟨s,c,_⟩ := (ht d ((hu d).mp hd)).2.1 r he
    exact ⟨by simpa [List.toFinset_range] using s,c⟩
  · simp only [List.forall_mem_map]
    exact fun i hi => (ht i ((hu i).mp hi)).2.2
  · apply List.pairwise_map.mpr
    have hh : U.Pairwise (fun a b => b < a) := List.pairwise_lt_range.reverse
    apply hh.imp_of_mem
    intro i j hi hj lt r hr s hs
    obtain ⟨_,_,ci,_,mi⟩ := (ht i ((hu i).mp hi)).2.1 r hr
    obtain ⟨_,_,cj,ws,_⟩ := (ht j ((hu j).mp hj)).2.1 s hs
    refine ⟨fun eq => ?_,?_⟩
    · rw [eq,cj] at ci
      simp at ci
      omega
    rintro ⟨z,hz⟩
    have := mi s.paint z hz s.a s.b
    omega
  · rw [List.length_flatten,List.map_map]
    have eq : U.map (List.length ∘ T) = U.map ((n-1).choose) :=
      List.map_congr_left (fun i hi => (ht i ((hu i).mp hi)).1)
    rw [eq,← List.sum_toFinset _ (show U.Nodup by simp [U,List.nodup_range])]
    simp [U,bound,List.toFinset_range]

theorem attain (n k : ℕ) (hk : 1 ≤ k) (hn : 2^(k-1) + (k-1) ≤ n) :
    ∃ R, Critical n k R ∧ R.length = bound n k := by
  apply assemble
  simpa using full_power (L := List.range n) k 0 hk List.nodup_range (by simpa using hn)

end PartitionPath

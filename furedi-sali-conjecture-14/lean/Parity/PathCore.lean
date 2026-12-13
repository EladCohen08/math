import Mathlib

/-! Ordered, prescribed bipartitions on distinct uniform supports. -/
namespace PartitionPath

abbrev Edge := Finset ℕ
abbrev Paint := ℕ → Bool
abbrev Allow := Edge → Prop

/-- A restriction may also be read with the two colors exchanged. -/
def Matches (s : Edge) (f g : Paint) : Prop :=
  ∃ b : Bool, ∀ x ∈ s, f x = (g x ^^ b)

structure Row where
  set : Edge
  paint : Paint
  a : Bool
  b : Bool

def Before (r t : Row) : Prop :=
  r.set ≠ t.set ∧ ¬ Matches r.set t.paint r.paint

def delta (a b : Bool) : ℕ := if a = b then 0 else 1

def cost (x : Bool) (f : Paint) : List ℕ → Bool → ℕ
  | [], y => delta x y
  | v :: L, y => delta x (f v) + cost (f v) f L y

lemma same (x) : delta x x = 0 := by simp [delta]
lemma symmD (x y) : delta x y = delta y x := by simp [delta, eq_comm]
lemma triD (x y z) : delta x z ≤ delta x y + delta y z := by
  unfold delta
  split_ifs <;> grind
lemma xorD (x y z : Bool) : delta (x ^^ z) (y ^^ z) = delta x y := by
  cases x <;> cases y <;> cases z <;> decide

lemma cost_congr {f g : Paint} {L : List ℕ} (h : ∀ x ∈ L, f x = g x) (a b) :
    cost a f L b = cost a g L b := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih =>
    simp only [cost, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

lemma cost_end (x y v L f) :
    cost x f (L ++ [v]) y = cost x f L (f v) + delta (f v) y := by
  induction L generalizing x with
  | nil => rfl
  | cons w L ih => simp only [List.cons_append, cost, ih, add_assoc]

lemma cost_rev (x y L f) : cost x f L.reverse y = cost y f L x := by
  induction L generalizing x y with
  | nil => exact symmD _ _
  | cons w L ih =>
    rw [List.reverse_cons,cost_end,ih,cost,symmD (f w) y,add_comm]

/-- The outside colors make the lower bound stable under concatenation. -/
def Good (L : List ℕ) (k d : ℕ) (P : Allow) (r : Row) : Prop :=
  r.set ⊆ L.toFinset ∧ r.set.card = k ∧ P r.set ∧
  cost r.a r.paint L r.b = d ∧
  ∀ (f : Paint) (z : Bool), (∀ x ∈ r.set, f x = (r.paint x ^^ z)) →
    ∀ x y, d + delta x (r.a ^^ z) + delta (r.b ^^ z) y ≤ cost x f L y

def Has (L : List ℕ) (k d : ℕ) (P : Allow) : Prop :=
  ∃ R : List Row, R.length = (L.length - 1).choose d ∧
    (∀ r ∈ R, Good L k d P r) ∧ R.Pairwise Before

def Top (L : List ℕ) (k : ℕ) (P : Allow) := Has L k (k-1) P

variable {L : List ℕ} {k d : ℕ} {P Q : Allow} {v : ℕ}

lemma Has.mono (h : Has L k d P) (hp : ∀ s, s ⊆ L.toFinset → s.card = k → P s → Q s) :
    Has L k d Q := by
  obtain ⟨R,hl,hg,hr⟩ := h
  refine ⟨R,hl,fun r he => ?_,hr⟩
  obtain ⟨hs,hk,ht,hw,hm⟩ := hg r he
  exact ⟨hs,hk,hp _ hs hk ht,hw,hm⟩

def Row.rev (r : Row) : Row := ⟨r.set,r.paint,r.b,r.a⟩

lemma Has.reverse (h : Has L k d P) : Has L.reverse k d P := by
  obtain ⟨R,hl,hg,hr⟩ := h
  refine ⟨R.map Row.rev, by simpa using hl, ?_, List.pairwise_map.mpr hr⟩
  intro t ht
  obtain ⟨r,he,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hs,hk,ht,hw,hm⟩ := hg r he
  refine ⟨by simpa [Row.rev] using hs,hk,ht,by simpa [Row.rev,cost_rev] using hw,?_⟩
  intro f z hf x y
  have H := hm f z hf y x
  simp only [Row.rev,cost_rev]
  rw [symmD x, symmD _ y]
  omega

/-- Put one new vertex at the front, optionally testing it and changing color. -/
def add (v : ℕ) (test change : Bool) (r : Row) : Row :=
  ⟨if test then insert v r.set else r.set, Function.update r.paint v (r.a ^^ change),
    r.a ^^ change, r.b⟩

lemma upd (hv : v ∉ L) (r : Row) (t c : Bool) (x y) :
    cost x (add v t c r).paint L y = cost x r.paint L y :=
  cost_congr (fun i hi => Function.update_of_ne (by grind : i ≠ v) _ _) x y

lemma old_good {r : Row} (hv : v ∉ L) (h : Good L k d P r) :
    Good (v::L) k d P (add v false false r) := by
  obtain ⟨hs,hk,hp,hw,hm⟩ := h
  refine ⟨hs.trans (by simp), hk,hp,?_,?_⟩
  · rw [cost,upd hv]
    simpa [add,same] using hw
  intro f z hf x y
  have H := hm f z (by
    intro i hi
    have hi' : i ≠ v := by have := List.mem_toFinset.mp (hs hi); grind
    simpa [add,hi'] using hf i hi) (f v) y
  rw [cost]
  simp only [add,Bool.xor_false]
  have := triD x (f v) (r.a ^^ z)
  omega

def liftP (v : ℕ) (P : Allow) : Allow := fun s => P (insert v s)

lemma start_cost {r : Row} (hne : L ≠ []) (hw : cost r.a r.paint L r.b = d)
    (hm : ∀ (f : Paint) (z : Bool), (∀ x ∈ r.set, f x = (r.paint x ^^ z)) →
      ∀ x y, d + delta x (r.a ^^ z) + delta (r.b ^^ z) y ≤ cost x f L y)
    (b : Bool) : cost b r.paint L r.b = delta b r.a + d := by
  cases L with
  | nil => contradiction
  | cons v L =>
    have h := hm r.paint false (by simp) (r.paint v) r.b
    simp only [cost,Bool.xor_false,same,add_zero,zero_add] at h
    rw [cost, symmD] at hw
    have eq : r.paint v = r.a := by
      by_contra ne
      simp only [delta, ite_eq_right ne] at h hw
      omega
    rw [cost, eq]
    rw [eq, same, zero_add] at hw
    rw [hw]

lemma new_good {r : Row} (hne : L ≠ []) (hv : v ∉ L) (c : Bool) (h : Good L k d (liftP v P) r) :
    Good (v::L) (k+1) (d+c.toNat) P (add v true c r) := by
  obtain ⟨hs,hk,hp,hw,hm⟩ := h
  have hvr : v ∉ r.set := fun h => hv (List.mem_toFinset.mp (hs h))
  have he : delta (r.a ^^ c) r.a = c.toNat := by cases r.a <;> cases c <;> decide
  refine ⟨by simpa [add] using Finset.insert_subset_insert v hs,by simp [add,hvr,hk],hp,?_,?_⟩
  · rw [cost,upd hv]
    simp [add,same,start_cost hne hw hm,he,add_comm]
  intro f z hf x y
  have H := hm f z (by
    intro i hi
    have hi' : i ≠ v := by grind
    simpa [add,hi'] using hf i (by simp [add,hi])) (f v) y
  have hf' : f v = ((r.a ^^ c) ^^ z) := by simpa [add] using hf v (by simp [add])
  rw [hf',xorD,he] at H
  rw [cost,hf']
  simp only [add]
  omega

lemma add_pair {R : List Row} (hv : v ∉ L) (g : ∀ r ∈ R, Good L k d P r)
    (h : R.Pairwise Before) (t c : Bool) : (R.map (add v t c)).Pairwise Before := by
  apply List.pairwise_map.mpr
  apply h.imp_of_mem
  intro r s hr hs H
  have miss (u) (hu : u ∈ R) : v ∉ u.set :=
    fun a => hv (List.mem_toFinset.mp ((g u hu).1 a))
  refine ⟨fun eq => H.1 ?_,?_⟩
  · cases t
    · exact eq
    · simpa [add,miss r hr,miss s hs] using congrArg (fun e : Edge => e.erase v) eq
  rintro ⟨z,hz⟩
  refine H.2 ⟨z,fun i hi => ?_⟩
  have hi' : i ≠ v := by have := miss r hr; grind
  simpa [add,hi'] using hz i (by cases t <;> simp [add,hi])


lemma blocked {r s : Row} (h : Good L k (d+1) P r) (hs : Good L k' d Q s)
    (hv : v ∉ L) (t : Bool) :
    ¬ Matches (add v t false r).set (add v true true s).paint (add v t false r).paint := by
  rintro ⟨z,hz⟩
  have H := h.2.2.2.2 s.paint z (by
    intro i hi
    have hi' : i ≠ v := by have := List.mem_toFinset.mp (h.1 hi); grind
    simpa [add,hi'] using hz i (by cases t <;> simp [add,hi])) s.a s.b
  rw [hs.2.2.2.1] at H
  omega

lemma glue {A B : List Row} (ha : ∀ r ∈ A, Good L k d P r) (hb : ∀ r ∈ B, Good L k d P r)
    (pa : A.Pairwise Before) (pb : B.Pairwise Before) (cross : ∀ r ∈ A, ∀ s ∈ B, Before r s)
    (len : A.length + B.length = (L.length - 1).choose d) : Has L k d P :=
  ⟨A ++ B, by simpa using len, by simpa [or_imp,forall_and] using And.intro ha hb,
    List.pairwise_append.mpr ⟨pa,pb,cross⟩⟩

lemma step (hne : L ≠ []) (hv : v ∉ L)
    (h : Has L (k+1) (d+1) P) (g : Has L k d (liftP v P)) :
    Has (v::L) (k+1) (d+1) P := by
  obtain ⟨A,la,ga,pa⟩ := h
  obtain ⟨B,lb,gb,pb⟩ := g
  refine glue (A := A.map (add v false false)) (B := B.map (add v true true))
    ?_ ?_ (add_pair hv ga pa _ _) (add_pair hv gb pb _ _) ?_ ?_
  · simp only [List.forall_mem_map]
    exact fun a ha => old_good hv (ga a ha)
  · simp only [List.forall_mem_map]
    exact fun b hb => new_good hne hv true (gb b hb)
  · simp only [List.forall_mem_map]
    intro a ha b hb
    refine ⟨fun eq => hv (List.mem_toFinset.mp ((ga a ha).1 ?_)), blocked (ga a ha) (gb b hb) hv _⟩
    change a.set = insert v b.set at eq
    simp [eq]
  · simp only [List.length_map,la,lb,List.length_cons,Nat.add_sub_cancel]
    have pos := List.length_pos_iff.mpr hne
    exact (add_comm _ _).trans ((Nat.choose_succ_succ _ _).symm.trans
      (by rw [show (L.length - 1).succ = L.length by omega]))

lemma stay (hv : v ∉ L) (h : Has L k 0 P) : Has (v::L) k 0 P := by
  obtain ⟨A,la,ga,pa⟩ := h
  exact ⟨A.map (add v false false),by simpa using la,
    List.forall_mem_map.mpr fun a ha => old_good hv (ga a ha), add_pair hv ga pa _ _⟩


lemma pairstep {W : Allow} (hne : L ≠ []) (hv : v ∉ L)
    (h : Has L k (d+1) P) (g : Has L k d Q) (dis : ∀ s, P s → Q s → False)
    (p : ∀ s, P s → W (insert v s)) (q : ∀ s, Q s → W (insert v s)) :
    Has (v::L) (k+1) (d+1) W := by
  obtain ⟨A,la,ga,pa⟩ := h
  obtain ⟨B,lb,gb,pb⟩ := g
  refine glue (A := A.map (add v true false)) (B := B.map (add v true true))
    ?_ ?_ (add_pair hv ga pa _ _) (add_pair hv gb pb _ _) ?_ ?_
  · simp only [List.forall_mem_map]
    intro a ha
    obtain ⟨hs,hk,hp,hw,hm⟩ := ga a ha
    exact new_good (P := W) hne hv false (d := d+1) ⟨hs,hk,p _ hp,hw,hm⟩
  · simp only [List.forall_mem_map]
    intro b hb
    obtain ⟨hs,hk,hp,hw,hm⟩ := gb b hb
    exact new_good (P := W) hne hv true (d := d) ⟨hs,hk,q _ hp,hw,hm⟩
  · simp only [List.forall_mem_map]
    intro a ha b hb
    refine ⟨fun eq => ?_, blocked (ga a ha) (gb b hb) hv _⟩
    have na : v ∉ a.set := fun h => hv (List.mem_toFinset.mp ((ga a ha).1 h))
    have nb : v ∉ b.set := fun h => hv (List.mem_toFinset.mp ((gb b hb).1 h))
    have e : a.set = b.set := by
      simpa [add,na,nb] using congrArg (fun e : Edge => e.erase v) eq
    exact dis _ (ga a ha).2.2.1 (e.symm ▸ (gb b hb).2.2.1)
  · simp only [List.length_map,la,lb,List.length_cons,Nat.add_sub_cancel]
    have pos := List.length_pos_iff.mpr hne
    exact (add_comm _ _).trans ((Nat.choose_succ_succ _ _).symm.trans
      (by rw [show (L.length - 1).succ = L.length by omega]))

lemma zero_step (hne : L ≠ []) (hv : v ∉ L)
    (h : Has L k 0 (liftP v P)) : Has (v::L) (k+1) 0 P := by
  obtain ⟨A,la,ga,pa⟩ := h
  exact ⟨A.map (add v true false),by simpa using la,
    List.forall_mem_map.mpr fun a ha => new_good (d := 0) hne hv false (ga a ha),
    add_pair hv ga pa _ _⟩

end PartitionPath

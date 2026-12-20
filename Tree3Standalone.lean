import Std

-- Tree3/Wqo.lean
section

/-! Minimal bad sequences and finite lists. No order on the child slots is required. -/
namespace Tree3

theorem least_witness (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, p i → n ≤ i := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i < n ∧ p i
    · obtain ⟨i,hi,hpi⟩ := e
      exact ih i hi hpi
    · exact ⟨n,hn,fun i hpi => Nat.le_of_not_gt fun hi => e ⟨i,hi,hpi⟩⟩

variable {α β : Type}

def Agree (n : Nat) (x y : Nat → α) := ∀ i, i < n → x i = y i

/-- Nested choices of finite prefixes give one compatible infinite sequence. -/
theorem branches (P : Nat → (Nat → α) → Prop) (a : ∃ x, P 0 x)
    (step : ∀ n x, P n x → ∃ y, P (n+1) y ∧ Agree n x y) :
    ∃ f, ∀ n, ∃ x, P n x ∧ Agree n x f := by
  obtain ⟨x,hx⟩ := a
  let next (n : Nat) (z : {z // P n z}) := step n z.val z.property
  let seq : ∀ n, {z // P n z} := Nat.rec ⟨x,hx⟩
    (fun n z => ⟨(next n z).choose, (next n z).choose_spec.1⟩)
  have agree (n : Nat) : Agree n (seq n).val (seq (n+1)).val :=
    (next n (seq n)).choose_spec.2
  refine ⟨fun i => (seq (i+1)).val i, fun n => ⟨_, (seq n).property, ?_⟩⟩
  intro i hi
  change (seq n).val i = (seq (i+1)).val i
  induction hi with
  | refl => rfl
  | step h ih => exact (agree _ i h).symm.trans ih

def InfBad (D : α → Prop) (r : α → α → Prop) (x : Nat → α) :=
  (∀ i, D (x i)) ∧ ∀ i j, i < j → ¬ r (x i) (x j)

def Wqo (D : α → Prop) (r : α → α → Prop) := ∀ x, ¬ InfBad D r x

theorem minimal_bad {D : α → Prop} {r : α → α → Prop} (w : α → Nat)
    (h : ∃ x, InfBad D r x) :
    ∃ x, InfBad D r x ∧ ∀ i y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i) := by
  let P (n : Nat) (x : Nat → α) := InfBad D r x ∧
    ∀ i, i < n → ∀ y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i)
  have start : ∃ x, P 0 x := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,by intro i hi; omega⟩
  have step (n : Nat) (x : Nat → α) (hx : P n x) : ∃ y, P (n+1) y ∧ Agree n x y := by
    let good (b : Nat) := ∃ y, InfBad D r y ∧ Agree n x y ∧ w (y n) = b
    obtain ⟨_,⟨y,hy,hxy,rfl⟩,small⟩ :=
      least_witness good ⟨_,x,hx.1,fun _ _ => rfl,rfl⟩
    refine ⟨y,⟨hy,?_⟩,hxy⟩
    intro i hi z hz hyz
    by_cases e : i = n
    · subst i
      exact small _ ⟨z,hz,fun j hj => (hxy j hj).trans (hyz j hj),rfl⟩
    · rw [← hxy i (by omega)]
      exact hx.2 i (by omega) z hz fun j hj => (hxy j (by omega)).trans (hyz j hj)
  obtain ⟨f,hf⟩ := branches P start step
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,hx,ha⟩ := hf (i+1)
    rw [← ha i (by omega)]
    exact hx.1.1 i
  · intro i j hij
    obtain ⟨x,hx,ha⟩ := hf (j+1)
    rw [← ha i (by omega), ← ha j (by omega)]
    exact hx.1.2 i j hij
  · intro i y hy hay
    obtain ⟨x,hx,ha⟩ := hf (i+1)
    rw [← ha i (by omega)]
    exact hx.2 i (by omega) y hy fun j hj => (ha j (by omega)).trans (hay j hj)

/-- Immediate parts of a minimal bad sequence form a WQO. Start the splice
at the least parent index hit by the proposed bad sequence of parts. -/
theorem parts_wqo {D : α → Prop} {r : α → α → Prop} {x : Nat → α} {w : α → Nat}
    (hx : InfBad D r x)
    (mn : ∀ i y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i))
    (part : α → α → Prop)
    (sm : ∀ a b, D b → part a b → D a ∧ w a < w b ∧ ∀ z, r z a → r z b) :
    Wqo (fun a => ∃ i, part a (x i)) r := by
  intro f hf
  let Q (i : Nat) := ∃ j, part (f j) (x i)
  obtain ⟨i,hi⟩ := hf.1 0
  obtain ⟨k,⟨s,hs⟩,hmin⟩ := least_witness Q ⟨i,0,hi⟩
  let y (i : Nat) := if i < k then x i else f (s+(i-k))
  have hy : InfBad D r y := by
    constructor
    · intro j
      unfold y
      split
      · exact hx.1 _
      · obtain ⟨l,hl⟩ := hf.1 (s+(j-k))
        exact (sm _ _ (hx.1 l) hl).1
    · intro a b hab
      unfold y
      split <;> split
      · exact hx.2 _ _ hab
      · obtain ⟨l,hl⟩ := hf.1 (s+(b-k))
        have kl := hmin l ⟨_,hl⟩
        exact fun h => hx.2 a l (by omega) ((sm _ _ (hx.1 l) hl).2.2 _ h)
      · omega
      · exact hf.2 _ _ (by omega)
  have lo := mn k y hy (by intro j hj; simp [y,hj])
  simp [y] at lo
  exact Nat.not_lt_of_ge lo (sm _ _ (hx.1 k) hs).2.1

/-- Any serial relation has an infinite chain from a given starting point. -/
private theorem walk {D : α → Prop} {r : α → α → Prop}
    (a : ∃ x, D x) (step : ∀ x, D x → ∃ y, D y ∧ r x y)
    (tr : ∀ i j k, r i j → r j k → r i k) :
    ∃ f : Nat → α, (∀ i, D (f i)) ∧ ∀ i j, i < j → r (f i) (f j) := by
  obtain ⟨x,hx⟩ := a
  let seq : Nat → {y // D y} := Nat.rec ⟨x,hx⟩ fun _ z =>
    ⟨(step _ z.property).choose, (step _ z.property).choose_spec.1⟩
  have loop (i) : r (seq i).val (seq (i+1)).val := (step _ (seq i).property).choose_spec.2
  refine ⟨fun n => (seq n).val,fun n => (seq n).property,?_⟩
  intro i j h
  induction h with
  | refl => exact loop _
  | step _ ih => exact tr _ _ _ ih (loop _)

theorem subsequence {D : α → Prop} {r : α → α → Prop}
    (hw : Wqo D r) (tr : ∀ a b c, r a b → r b c → r a c)
    (f : Nat → α) (hf : ∀ i, D (f i)) :
    ∃ g : Nat → Nat, ∀ i j, i < j → g i < g j ∧ r (f (g i)) (f (g j)) := by
  classical
  let poor (i : Nat) := ∃ b, ∀ j, b ≤ j → ¬ r (f i) (f j)
  have bound : ∃ N, ∀ i, N ≤ i → ¬ poor i := by
    apply Classical.byContradiction
    intro hh
    have ub (N) : ∃ i, N ≤ i ∧ poor i := by
      apply Classical.byContradiction
      exact fun no => hh ⟨N,fun i hi hp => no ⟨i,hi,hp⟩⟩
    let cut (i : {i // poor i}) := max i.val i.property.choose
    let link (i j : {i // poor i}) := cut i ≤ j.val ∧ cut i ≤ cut j
    obtain ⟨z,_,hz⟩ := ub 0
    have step (i : {i // poor i}) (_ : True) : ∃ j, True ∧ link i j := by
      obtain ⟨j,hj,hp⟩ := ub (cut i)
      -- Increase the cutoff as needed by using the running maximum.
      exact ⟨⟨j,hp⟩,trivial,hj,Nat.le_trans hj (Nat.le_max_left _ _)⟩
    obtain ⟨g,_,hg⟩ := walk ⟨⟨z,hz⟩,trivial⟩ step (by
      intro i j k a b; exact ⟨Nat.le_trans a.2 b.1,Nat.le_trans a.2 b.2⟩)
    exact hw (fun n => f (g n).val) ⟨fun _ => hf _, fun i j hij =>
      (g i).property.choose_spec _ (Nat.le_trans (Nat.le_max_right _ _) (hg i j hij).1)⟩
  obtain ⟨N,hN⟩ := bound
  let link (i j : Nat) := i < j ∧ r (f i) (f j)
  have step (i : Nat) (hi : N ≤ i) : ∃ j, N ≤ j ∧ link i j := by
    apply Classical.byContradiction
    exact fun no => hN i hi ⟨i+1, fun j hj h => no ⟨j,by omega,hj,h⟩⟩
  obtain ⟨g,_,hg⟩ := walk ⟨N,Nat.le_refl N⟩ step (by
    intro i j k a b; exact ⟨Nat.lt_trans a.1 b.1,tr _ _ _ a.2 b.2⟩)
  exact ⟨g,hg⟩

end Tree3
end

-- Tree3/Matches.lean
section

namespace Tree3
variable {α : Type} {r : α → α → Prop}

/-- Inject child slots without ordering them. Distinct equal entries still
have distinct slots. -/
def Matches (r : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ f : Fin xs.length → Fin ys.length, Function.Injective f ∧
    ∀ i, r (xs.get i) (ys.get (f i))

theorem Matches.refl (hr : ∀ a, r a a) (xs : List α) : Matches r xs xs :=
  ⟨id,fun _ _ h => h,fun _ => hr _⟩

theorem Matches.trans (hr : ∀ a b c, r a b → r b c → r a c)
    {xs ys zs : List α} (h : Matches r xs ys) (k : Matches r ys zs) :
    Matches r xs zs := by
  obtain ⟨f,hf,rf⟩ := h
  obtain ⟨g,hg,rg⟩ := k
  exact ⟨fun i => g (f i),fun _ _ e => hf (hg e),fun i => hr _ _ _ (rf i) (rg _)⟩

theorem Matches.nil (ys : List α) : Matches r [] ys :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Matches.skip {xs ys : List α} (b : α) (h : Matches r xs ys) :
    Matches r xs (b::ys) := by
  obtain ⟨f,hf,rf⟩ := h
  exact ⟨fun i => (f i).succ,fun _ _ e => hf (Fin.succ_inj.mp e),rf⟩

theorem Matches.cons {xs ys : List α} {a b : α} (hab : r a b)
    (h : Matches r xs ys) : Matches r (a::xs) (b::ys) := by
  obtain ⟨f,hf,rf⟩ := h
  let g : Fin (xs.length+1) → Fin (ys.length+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · intro; rfl
    · exact fun e => absurd e.symm (Fin.succ_ne_zero _)
    · exact fun e => absurd e (Fin.succ_ne_zero _)
    · exact fun e => congrArg Fin.succ (hf (Fin.succ_inj.mp e))
  · intro i
    induction i using Fin.cases with
    | zero => exact hab
    | succ i => exact rf i

theorem list_wqo {D : α → Prop} (hr : Wqo D r)
    (tr : ∀ a b c, r a b → r b c → r a c) :
    Wqo (fun xs : List α => ∀ x ∈ xs, D x) (Matches r) := by
  intro seq h
  let valid (xs : List α) := ∀ x ∈ xs, D x
  obtain ⟨x,hx,mn⟩ := minimal_bad (D := valid) (r := Matches r) List.length ⟨seq,h⟩
  let part (as bs : List α) := ∃ b, bs = b::as
  have hp : Wqo (fun xs => ∃ i, part xs (x i)) (Matches r) := by
    apply parts_wqo hx mn part
    rintro as _ hv ⟨b,rfl⟩
    exact ⟨fun a ha => hv a (List.mem_cons_of_mem b ha),by simp,fun _ => Matches.skip b⟩
  have splitseq (i) : ∃ z : α × List α, x i = z.1::z.2 := by
    cases e : x i with
    | nil =>
      have no := hx.2 i (i+1) (Nat.lt_succ_self _)
      rw [e] at no
      exact False.elim (no (Matches.nil _))
    | cons a as => exact ⟨(a,as),rfl⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp splitseq
  obtain ⟨g,hg⟩ := subsequence hr tr (fun i => (f i).1)
    (fun i => hx.1 i _ (by rw [hf i]; simp))
  apply hp (fun i => (f (g i)).2)
  refine ⟨fun i => ⟨g i,_,hf _⟩,?_⟩
  intro i j hij htail
  have no := hx.2 _ _ (hg i j hij).1
  rw [hf, hf (g j)] at no
  exact no (Matches.cons (hg i j hij).2 htail)

theorem uniform_bound (l : List α) (P : α → Nat → Prop)
    (hb : ∀ x ∈ l, ∃ b, ∀ n, P x n → n ≤ b) :
    ∃ b, ∀ x ∈ l, ∀ n, P x n → n ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb'⟩ := hb x (by simp)
    obtain ⟨c,hc⟩ := ih fun y hy => hb y (List.mem_cons_of_mem x hy)
    refine ⟨max b c,?_⟩
    intro y hy n hn
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (hb' n hn) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hc y hy n hn) (Nat.le_max_right _ _)

theorem finite_wqo (l : List α) (ht : ∀ x, x ∈ l) : Wqo (fun _ => True) (@Eq α) := by
  intro f hf
  have bound (x : α) (_ : x ∈ l) : ∃ b, ∀ n, f n = x → n ≤ b := by
    by_cases e : ∃ n, f n = x
    · obtain ⟨n,rfl⟩ := e
      exact ⟨n,fun j hj => Nat.le_of_not_gt fun h => hf.2 _ _ h hj.symm⟩
    · exact ⟨0,fun j hj => False.elim (e ⟨j,hj⟩)⟩
  obtain ⟨b,hb⟩ := uniform_bound l (fun x n => f n = x) bound
  exact Nat.not_succ_le_self _ (hb _ (ht _) (b+1) rfl)
end Tree3
end

-- Tree3/Tree.lean
section

namespace Tree3

abbrev Color := Fin 3
inductive RT where
  | node (label : Color) (children : List RT)

open RT

def color : RT → Color | node c _ => c
def kids : RT → List RT | node _ l => l

mutual
def sz : RT → Nat | node _ cs => forestSize cs + 1
def forestSize : List RT → Nat
  | [] => 0
  | t::ts => sz t + forestSize ts
end

theorem sz_pos (t : RT) : 0 < sz t := by cases t; simp [sz]

theorem length_le_size (l : List RT) : l.length ≤ forestSize l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := sz_pos x
    rw [List.length_cons,forestSize]; omega

theorem child_lt {x y : RT} (h : x ∈ kids y) : sz x < sz y := by
  cases y with
  | node c l =>
    change x ∈ l at h
    rw [sz]
    induction l with
    | nil => simp at h
    | cons t ts ih =>
      rw [forestSize]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega

/-- Topological embedding. The root may descend. When roots coincide,
each child has its own target direction and can descend further there. -/
inductive Emb : RT → RT → Prop where
  | down {x y z} (hy : y ∈ kids z) (h : Emb x y) : Emb x z
  | root {c : Color} {l m : List RT} (f : Fin l.length → Fin m.length)
      (inj : Function.Injective f) (sub : ∀ i, Emb (l.get i) (m.get (f i))) :
      Emb (node c l) (node c m)

theorem Emb.refl (x : RT) : Emb x x := by
  cases x with
  | node c l =>
    refine .root id (fun _ _ h => h) (fun i => Emb.refl (l.get i))
termination_by sz x
decreasing_by exact child_lt (List.get_mem _ _)

theorem Emb.trans {x y z : RT} (h : Emb x y) (k : Emb y z) : Emb x z := by
  induction k generalizing x with
  | down hy _ ih => exact .down hy (ih h)
  | @root c l m f hf _ ih =>
    cases h with
    | down hy sub =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show _ ∈ l from hy)
      exact .down (show _ ∈ m from List.get_mem _ (f i)) (ih i sub)
    | root g hg sub =>
      exact .root (fun i => f (g i)) (fun _ _ e => hg (hf e)) (fun i => ih (g i) (sub i))

theorem Emb.node_iff {a b : Color} {l m : List RT} :
    Emb (node a l) (node b m) ↔
      (∃ t ∈ m, Emb (node a l) t) ∨ (a = b ∧ Matches Emb l m) := by
  constructor
  · intro h
    cases h with
    | down hm he => exact .inl ⟨_,hm,he⟩
    | root f inj h => exact .inr ⟨rfl,f,inj,h⟩
  · rintro (⟨t,ht,h⟩ | ⟨rfl,f,inj,h⟩)
    · exact .down ht h
    · exact .root f inj h

def colors : List Color := [0,1,2]
theorem mem_colors : ∀ c, c ∈ colors := by decide

/-- Kruskal's theorem for the three labels, specialized to this embedding. -/
theorem kruskal : Wqo (fun _ => True) Emb := by
  intro seq h
  obtain ⟨x,hx,mn⟩ := minimal_bad (D := fun _ => True) (r := Emb) sz ⟨seq,h⟩
  have sub := parts_wqo hx mn (fun a b => a ∈ kids b)
    (fun _ _ _ ha => ⟨trivial,child_lt ha,fun _ => Emb.down ha⟩)
  obtain ⟨g,hg⟩ := subsequence (finite_wqo colors mem_colors) (fun _ _ _ => Eq.trans)
    (fun i => color (x i)) (fun _ => trivial)
  apply list_wqo sub (fun _ _ _ => Emb.trans) (fun i => kids (x (g i)))
  refine ⟨fun i _ ha => ⟨g i,ha⟩,?_⟩
  intro i j hij hlist
  obtain ⟨lt,he⟩ := hg i j hij
  apply hx.2 _ _ lt
  change Matches Emb (kids (x (g i))) (kids (x (g j))) at hlist
  generalize x (g i) = a, x (g j) = b at he hlist ⊢
  cases a; cases b
  exact Emb.node_iff.mpr (.inr ⟨he,hlist⟩)

/-- All words over an explicit finite alphabet, up to the given length. -/
def words {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap (fun a => (words l n).map (a :: ·))

theorem mem_words {α : Type} {xs l : List α} {n : Nat}
    (h : xs.length ≤ n) (hc : ∀ x ∈ xs, x ∈ l) : xs ∈ words l n := by
  induction n generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0),words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,hc x (by simp),List.mem_map.mpr ⟨xs,ih (by simpa using h)
          (fun y hy => hc y (List.mem_cons_of_mem _ hy)),rfl⟩⟩)

def pool : Nat → List RT
  | 0 => []
  | n+1 => colors.flatMap fun c => (words (pool n) n).map (node c)

theorem mem_pool {t : RT} {n : Nat} (h : sz t ≤ n) : t ∈ pool n := by
  induction n generalizing t with
  | zero => have := sz_pos t; omega
  | succ n ih =>
    cases t with
    | node c cs =>
      rw [pool]
      refine List.mem_flatMap.mpr ⟨c,mem_colors _,List.mem_map.mpr ⟨cs,mem_words ?_ ?_,rfl⟩⟩
      · rw [sz] at h; have := length_le_size cs; omega
      · intro a ha
        have := child_lt (x := a) (y := node c cs) ha
        exact ih (by omega)

end Tree3
end

-- Tree3/Existence.lean
section

namespace Tree3

/-- Only indices 0 through n-1 are constrained. The first tree costs at most p. -/
def BadAt (p n : Nat) (x : Nat → RT) : Prop :=
  (∀ i, i < n → sz (x i) ≤ p+i) ∧
  (∀ i j, i < j → j < n → ¬ Emb (x i) (x j))

def Reach (n : Nat) := ∃ x, BadAt 1 n x

def IsTREE3 (N : Nat) := Reach N ∧ ∀ n, Reach n → n ≤ N

theorem reach_zero : Reach 0 :=
  ⟨fun _ => .node 0 [],fun _ h => by omega,fun _ _ _ h => by omega⟩

private def OpenAt (k : Nat) (x : Nat → RT) :=
  ∀ b, ∃ n, b < n ∧ ∃ y, BadAt 1 n y ∧ Agree k x y

/-- Finite branching makes some child of every unbounded prefix unbounded. -/
private theorem extend_open (k : Nat) (x : Nat → RT) (hx : OpenAt k x) :
    ∃ z, OpenAt (k+1) z ∧ Agree k x z := by
  classical
  apply Classical.byContradiction
  intro fail
  let P (t : RT) (n : Nat) := ∃ y, BadAt 1 n y ∧ Agree k x y ∧ y k = t
  have bounded (t : RT) (_ : t ∈ pool (1+k)) : ∃ b, ∀ n, P t n → n ≤ b := by
    let z (i : Nat) := if i = k then t else x i
    have hz : Agree k x z := by intro i hi; simp [z,Nat.ne_of_lt hi]
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨z,?_,hz⟩
    intro b
    have ex : ∃ n, b < n ∧ P t n := by
      apply Classical.byContradiction
      exact fun e => no ⟨b,fun n hn => Nat.le_of_not_gt fun h => e ⟨n,h,hn⟩⟩
    obtain ⟨n,hn,y,hy,ha,ht⟩ := ex
    refine ⟨n,hn,y,hy,?_⟩
    intro i hi
    by_cases e : i = k
    · simp [z,e,ht]
    · simp [z,e,ha i (by omega)]
  obtain ⟨b,hb⟩ := uniform_bound _ P bounded
  obtain ⟨n,hn,y,hy,ha⟩ := hx (b+k)
  have := hb _ (mem_pool (hy.1 k (by omega))) n ⟨y,hy,ha,rfl⟩
  omega

theorem lengths_bounded : ∃ b, ∀ n, Reach n → n ≤ b := by
  classical
  apply Classical.byContradiction
  intro h
  have start : ∃ x, OpenAt 0 x := by
    refine ⟨fun _ => .node 0 [],?_⟩
    intro b
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨b,?_⟩
    rintro n ⟨y,hy⟩
    exact Nat.le_of_not_gt fun hn => no ⟨n,hn,y,hy,by intro i hi; omega⟩
  obtain ⟨x,hx⟩ := branches OpenAt start extend_open
  apply kruskal x
  refine ⟨fun _ => trivial,?_⟩
  intro i j hij
  obtain ⟨z,hz,ha⟩ := hx (j+1)
  obtain ⟨n,hn,y,hy,he⟩ := hz j
  rw [← ha i (by omega),← ha j (by omega),he i (by omega),he j (by omega)]
  exact hy.2 _ _ hij hn

theorem exists_tree3 : ∃ N, IsTREE3 N := by
  obtain ⟨b,hb,hmin⟩ := least_witness (fun b => ∀ n, Reach n → n ≤ b) lengths_bounded
  refine ⟨b,?_,hb⟩
  cases b with
  | zero => exact reach_zero
  | succ b =>
    apply Classical.byContradiction
    intro h
    apply Nat.not_succ_le_self b
    apply hmin b
    intro n hn
    have hne : n ≠ b+1 := by intro e; exact h (e ▸ hn)
    have := hb n hn
    omega

noncomputable def TREE3 := exists_tree3.choose

theorem tree3_spec : IsTREE3 TREE3 := exists_tree3.choose_spec

theorem IsTREE3.unique {n m : Nat} (hn : IsTREE3 n) (hm : IsTREE3 m) : n = m :=
  Nat.le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1)

end Tree3
end

-- Tree3/Tower.lean
section

namespace Tree3

def tower : Nat → Nat
  | 0 => 1
  | n+1 => 2 ^ tower n

theorem tower_gt (n : Nat) : n < tower n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [tower]
    exact Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem tower_strict {i j : Nat} (h : i < j) : tower i < tower j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : tower j < tower (j+1) := by rw [tower]; exact Nat.lt_two_pow_self
    by_cases hij : i = j
    · exact hij ▸ e
    · exact Nat.lt_trans (ih (by omega)) e

theorem tower_mono {i j : Nat} (h : i ≤ j) : tower i ≤ tower j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strict h)

end Tree3
end

-- Tree3/Potential.lean
section

namespace Tree3.Grid

def iter : Nat → Nat → Nat
  | 0, v => v
  | w+1, v => iter w (2^v)

theorem iter_add (w q v : Nat) : iter (w+q) v = iter w (iter q v) := by
  induction q generalizing v with
  | zero => rfl
  | succ q ih => exact ih _

theorem iter_tower (w n : Nat) : iter w (tower n) = tower (w+n) := by
  induction w generalizing n with
  | zero => simp [iter]
  | succ w ih =>
    rw [iter, show 2^tower n = tower (n+1) by rfl, ih, Nat.succ_add, Nat.add_succ]

theorem iter_lower (w v : Nat) : v+w ≤ iter w v := by
  induction w generalizing v with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [iter]
    have := ih (2^v)
    have : v < 2^v := Nat.lt_two_pow_self
    omega

theorem exp_mono {u v : Nat} (h : u ≤ v) : 2^u ≤ 2^v :=
  Nat.pow_le_pow_right (by decide) h

theorem iter_mono (w : Nat) {u v : Nat} (h : u ≤ v) : iter w u ≤ iter w v := by
  induction w generalizing u v with
  | zero => exact h
  | succ w ih => exact ih (exp_mono h)

theorem iter_exp (q v : Nat) : iter (q+1) v = 2^iter q v := by
  rw [Nat.add_comm,iter_add]
  rfl

theorem twice_le_exp (n : Nat) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega

theorem slack (d a : Nat) (ha : 1 ≤ a) : d+a ≤ 2^d * a := by
  have h := Nat.mul_le_mul_right a (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have h' := Nat.mul_le_mul_left d ha
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.mul_one] at h'
  omega

private theorem square (q : Nat) (hq : 1 ≤ q) : (q+1)*(q+1)+4 ≤ 2^q * 4 := by
  induction hq with
  | refl => decide
  | @step q h ih =>
    have he : q < 2^q := Nat.lt_two_pow_self
    rw [Nat.pow_succ]
    rw [show (q.succ+1)*(q.succ+1) = (q+1)*(q+1)+2*q+3 by grind]
    omega

theorem fine_charge (q z e : Nat) (hq : 1 ≤ q) (hz : 1 ≤ z) :
    z+1+q+(e+q*(z+q))+3 ≤ 2^q * (z+e+3) := by
  have a := square q hq
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hz
  have b := Nat.mul_le_mul_right v (show q+1 ≤ 2^q from Nat.lt_two_pow_self)
  have c := Nat.mul_le_mul_right e (show 1 ≤ 2^q from Nat.two_pow_pos _)
  subst z
  rw [show 1+v+1+q+(e+q*(1+v+q))+3 =
          (q+1)*(q+1)+4+(q+1)*v+1*e by grind,
      show 2^q*(1+v+e+3) = 2^q*4+2^q*v+2^q*e by grind]
  omega

def fine (m n e : Nat) := 2^m * (n-m+e+3)
def rough (m n e : Nat) := 2^m * (n+e+3)

theorem fine_step {m m' n e e' q : Nat} (hm : m = m'+q) (hn : m < n)
    (hq : 0 < q) (he : e' ≤ e+q*(n-m+q)) :
    fine m' (n+1) e' ≤ fine m n e := by
  unfold fine
  rw [show 2^m = 2^m' * 2^q by rw [hm,Nat.pow_add],Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (by omega) (fine_charge q (n-m) e hq (by omega))

theorem fine_start {m n e : Nat} (h : m ≤ n) :
    fine m (n+1) e ≤ 2^n*(4+e) := by
  unfold fine
  rw [show 2^n = 2^m * 2^(n-m) by rw [← Nat.pow_add, Nat.add_sub_of_le h],
      Nat.mul_assoc, show n+1-m+e+3 = n-m+(4+e) by omega]
  exact Nat.mul_le_mul_left _ (slack _ _ (by omega))

private theorem extra (m : Nat) (hm : 0 < m) : 3*m+5 ≤ 2^m * 4 := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

def Lower (m n e P : Nat) : Prop :=
  m+4 ≤ P ∧ n+e+3 ≤ P ∧ (0 < m → m+2*(n+e)+3 ≤ P)

theorem fine_lower {m n e : Nat} (hn : m < n) : Lower m n e (fine m n e) := by
  have aux := slack m (n-m+e+3) (by omega)
  unfold Lower fine
  refine ⟨by omega,by omega,?_⟩
  intro hm
  have a := extra m hm
  have b := Nat.mul_le_mul_right (n-m+e-1) (exp_mono hm)
  rw [show n-m+e+3 = 4+(n-m+e-1) by omega, Nat.mul_add (2^m) 4]
  omega

theorem rough_lower {m n e : Nat} (hn : 0 < n) : Lower m n e (rough m n e) := by
  have aux := slack m (n+e+3) (by omega)
  unfold Lower rough
  refine ⟨by omega,by omega,?_⟩
  intro hm
  have a := extra m hm
  have b := Nat.mul_le_mul_right (n+e-1) (exp_mono hm)
  rw [show n+e+3 = 4+(n+e-1) by omega, Nat.mul_add (2^m) 4]
  omega

theorem single_fine {n m e P : Nat} (h : m ≤ n+1) (hp : n+e+3 ≤ P) :
    fine m (n+2) e ≤ 2^P := by
  apply Nat.le_trans (fine_start (e := e) h)
  have a : 4+e ≤ 2^(e+2) := by
    rw [Nat.pow_add]; have : e < 2^e := Nat.lt_two_pow_self; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.pow_add]
  exact exp_mono (by omega)

theorem single_rough {m n e P : Nat} (h : Lower m n e P) (hn : 0 < n) (hm : 0 < m) :
    rough (m+1*(n+1)) (n+1+1) e ≤ 2^P := by
  have a : n+1+1+e+3 ≤ 2^(n+e+2) := by
    rw [Nat.pow_add]; have : n+e < 2^(n+e) := Nat.lt_two_pow_self; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.pow_add]
  have := h.2.2 hm
  exact exp_mono (by omega)

/-- B(q,4+v) in natural-number coordinates. -/
private def B (q v : Nat) := 2*v+5+q*(v+2+q)

private theorem B_bound (k v : Nat) : B (k+2) v ≤ iter (k+1) (4+v) := by
  induction k with
  | zero =>
    change 2*v+5+2*(v+2+2) ≤ 2^(4+v)
    rw [Nat.pow_add]
    have : v < 2^v := Nat.lt_two_pow_self
    omega
  | succ k ih =>
    rw [iter_exp]
    apply Nat.le_trans _ (exp_mono ih)
    apply Nat.le_trans _ (twice_le_exp _)
    unfold B
    rw [show (k.succ+2)*(v+2+(k.succ+2)) =
      (k+2)*(v+2+(k+2))+v+2*k+7 by grind]
    have a := Nat.mul_le_mul_left (k+2) (show 2 ≤ v+2+(k+2) by omega)
    omega

theorem multi_rough {m n e P q : Nat} (h : Lower m n e P) (hq : 2 ≤ q) :
    rough (m+q*(n+q)) (n+q+1) e ≤ iter q P := by
  obtain ⟨a,b,_⟩ := h
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 4 ≤ P by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm] at hk
  subst P q
  rw [iter_exp]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
  rw [← Nat.pow_add]
  apply exp_mono
  apply Nat.le_trans _ (B_bound k v)
  have h := Nat.mul_le_mul_left (k+2) (show n ≤ v+1 by omega)
  unfold B
  rw [Nat.mul_add (k+2) n,Nat.mul_add (k+2) (v+2)]
  rw [Nat.mul_add (k+2) v]
  rw [Nat.mul_add] at h
  omega

end Tree3.Grid
end

-- Tree3/Segment.lean
section
namespace Tree3
variable {α β : Type}

/-- Budget p at the head, then p+1, p+2, ... . -/
inductive Run (w : α → Nat) (r : α → α → Prop) : Nat → List α → Prop
  | nil {p} : Run w r p []
  | cons {p a l} (cost : w a ≤ p) (avoid : ∀ b ∈ l, ¬r a b)
      (tail : Run w r (p+1) l) : Run w r p (a::l)

variable {w : α → Nat} {r : α → α → Prop} {v : β → Nat}
    {s : β → β → Prop} {p : Nat} {l t : List α} {a : α}

theorem Run.uncons (h : Run w r p (a::l)) :
    w a ≤ p ∧ (∀ b ∈ l, ¬r a b) ∧ Run w r (p+1) l := by
  cases h with | cons c b h => exact ⟨c,b,h⟩

theorem Run.pairwise (h : Run w r p l) : l.Pairwise (fun a b => ¬r a b) := by
  induction h with
  | nil => exact .nil
  | cons _ b _ ih => exact .cons b ih

theorem Run.weaken (h : Run w r p l) {q} (hp : p ≤ q) : Run w r q l := by
  induction h generalizing q with
  | nil => exact .nil
  | cons c b _ ih => exact .cons (Nat.le_trans c hp) b (ih (by omega))

theorem Run.append (h : Run w r p l) (k : Run w r (p+l.length) t)
    (cross : ∀ a ∈ l, ∀ b ∈ t, ¬r a b) : Run w r p (l++t) := by
  induction h with
  | nil => exact k
  | @cons p a l c b _ ih =>
    refine .cons c ?_ (ih (by rw [List.length_cons,show p+(l.length+1) = p+1+l.length by omega] at k; exact k)
      (fun _ ha => cross _ (List.mem_cons_of_mem _ ha)))
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact b y hy
    · exact cross a (by simp) y hy

theorem Run.split (h : Run w r p (l++t)) :
    Run w r p l ∧ Run w r (p+l.length) t ∧ ∀ a ∈ l, ∀ b ∈ t, ¬r a b := by
  refine ⟨?_,?_,(List.pairwise_append.mp h.pairwise).2.2⟩
  · induction l generalizing p with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨c,b,k⟩ := h.uncons
      exact .cons c (fun y hy => b y (List.mem_append_left _ hy)) (ih k)
  · induction l generalizing p with
    | nil => exact h
    | cons a l ih =>
      rw [List.length_cons,show p+(l.length+1) = (p+1)+l.length by omega]
      exact ih h.uncons.2.2

theorem Run.map (h : Run w r p l) (f : α → β)
    (hc : ∀ a ∈ l, v (f a) ≤ w a)
    (hr : ∀ a ∈ l, ∀ b ∈ l, s (f a) (f b) → r a b) :
    Run v s p (l.map f) := by
  induction h with
  | nil => exact .nil
  | @cons p x xs c b _ ih =>
    have ht := List.mem_cons_self (a := x) (l := xs)
    refine .cons (Nat.le_trans (hc _ ht) c) ?_ (ih
      (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun a ha y hy => hr _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hy)))
    intro t ht'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht'
    exact fun he => b y hy (hr _ ht _ (List.mem_cons_of_mem _ hy) he)

theorem Run.iff_indices : Run w r p l ↔
    (∀ i (hi : i < l.length), w l[i] ≤ p+i) ∧ l.Pairwise (fun a b => ¬ r a b) := by
  induction l generalizing p with
  | nil => simp [Run.nil]
  | cons x xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro h
      obtain ⟨c,b,k⟩ := h.uncons
      refine ⟨?_,b, k.pairwise⟩
      intro i hi
      cases i with
      | zero => exact c
      | succ i =>
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          (ih.mp k).1 i (by simpa using hi)
    · rintro ⟨c,b,k⟩
      refine .cons (c 0 (by simp)) b (ih.mpr ⟨?_,k⟩)
      intro i hi
      rw [show p+1+i = p+(i+1) by omega]
      exact c (i+1) (by simpa using hi)

end Tree3
end

-- Tree3/Geometry.lean
section

namespace Tree3.Grid

abbrev Axis := Fin 3
abbrev Pt := Axis → Nat
abbrev Cut := Axis × Nat
abbrev Ray := Cut × Cut

def vol (a : Pt) := a 0 + a 1 + a 2
def Dom (a b : Pt) := ∀ i, a i ≤ b i
def meet (a b : Pt) : Pt := fun i => min (a i) (b i)
def cost (G : Nat) (a : Pt) := G + vol a

variable {a b x y : Pt}

theorem Dom.refl (a : Pt) : Dom a a := fun _ => Nat.le_refl _
theorem Dom.trans (h : Dom a b) (k : Dom b x) : Dom a x := fun i => Nat.le_trans (h i) (k i)
theorem Dom.vol_le (h : Dom a b) : vol a ≤ vol b :=
  Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)
theorem meet_left (a x : Pt) : Dom (meet a x) a := fun _ => Nat.min_le_left _ _
theorem meet_right (a x : Pt) : Dom (meet a x) x := fun _ => Nat.min_le_right _ _
theorem dom_meet (h : Dom a b) (k : Dom a x) : Dom a (meet b x) :=
  fun i => Nat.le_min.mpr ⟨h i,k i⟩

theorem axes : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem Dom.delta (h : Dom a x) (i : Axis) : x i + vol a ≤ a i + vol x := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold vol
  rcases axes i with rfl|rfl|rfl <;> omega

theorem meet_lt (h : ¬Dom a x) : vol (meet a x) < vol a := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  have h' := (meet_left a x).delta i
  have h'' := meet_right a x i
  omega

def partCuts (i : Axis) (a b : Pt) : List Cut :=
  (List.range (b i - a i)).map fun t => (i,a i+t)

def cuts (a b : Pt) := partCuts 0 a b ++ partCuts 1 a b ++ partCuts 2 a b

theorem cut_length (h : Dom a b) : (cuts a b).length = vol b - vol a := by
  simp [cuts,partCuts,vol]
  have := h 0; have := h 1; have := h 2
  omega

theorem cut_mem (i : Axis) (v : Nat) (lo : a i ≤ v) (hi : v < b i) :
    (i,v) ∈ cuts a b := by
  have h : (i,v) ∈ partCuts i a b :=
    List.mem_map.mpr ⟨v-a i,List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le lo]⟩
  rcases axes i with rfl|rfl|rfl <;> simp [cuts,h]

def pairs {α β : Type} (l : List α) (r : List β) := l.flatMap fun x => r.map (x,·)
theorem pairs_len {α β : Type} (l : List α) (r : List β) :
    (pairs l r).length = l.length*r.length := by
  induction l with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem pairs_mem {α β : Type} {l : List α} {r : List β} {a : α} {b : β}
    (ha : a ∈ l) (hb : b ∈ r) : (a,b) ∈ pairs l r :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def hit (r : Ray) (y : Pt) :=
  r.1.1 ≠ r.2.1 ∧ y r.1.1 = r.1.2 ∧ y r.2.1 = r.2.2
def onRay (rs : List Ray) (y : Pt) := ∃ r ∈ rs, hit r y

def face (f : Axis) (b y : Pt) := y f = b f ∧ ¬ Dom b y
def faceRays (a b : Pt) (f : Axis) : List Ray :=
  (cuts a b).map fun u => ((f,b f),u)

theorem face_hits {f : Axis} (ha : Dom a y) (hf : face f b y) : onRay (faceRays a b f) y := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hf.2
  refine ⟨((f,b f),(i,y i)),List.mem_map.mpr ⟨_,cut_mem i _ (ha i) (by omega),rfl⟩,
    ?_,hf.1,rfl⟩
  intro e
  change f = i at e
  subst i
  exact hi (Nat.le_of_eq hf.1.symm)

/-- Each point newly outside the main region determines two distinct cuts.
They correspond to a lowered coordinate and a coordinate blocking x ≤ y. -/
theorem crossing (old : ¬ Dom a y) (new : Dom (meet a x) y) (free : ¬ Dom x y) :
    ∃ i j : Axis, (i,y i) ∈ cuts (meet a x) a ∧ (j,y j) ∈ cuts (meet a x) x ∧
      i ≠ j ∧ x i < a i ∧ y i < a i ∧ y j < x j := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp old
  obtain ⟨j,hj⟩ := Classical.not_forall.mp free
  have ll := new i
  change min (a i) (x i) ≤ y i at ll
  refine ⟨i,j,cut_mem _ _ (new i) (by omega),cut_mem _ _ (new j) (by omega),
    ?_,by omega,by omega,by omega⟩
  rintro rfl
  omega

def newRays (a x : Pt) := pairs (cuts (meet a x) a) (cuts (meet a x) x)

theorem crossing_ray (old : ¬ Dom a y) (new : Dom (meet a x) y) (free : ¬ Dom x y) :
    onRay (newRays a x) y := by
  obtain ⟨i,j,hi,hj,ne,_⟩ := crossing old new free
  exact ⟨_,pairs_mem hi hj,ne,rfl,rfl⟩

theorem newRays_length (a x : Pt) : (newRays a x).length =
    (vol a - vol (meet a x)) * (vol x - vol (meet a x)) := by
  rw [newRays,pairs_len,cut_length (meet_left _ _),cut_length (meet_right _ _)]

/-- With just one lost cut all newly uncovered points lie in one face. -/
theorem single_face (h : vol a - vol (meet a x) = 1) :
    ∃ f, x f = meet a x f ∧ ∀ y, ¬ Dom a y → Dom (meet a x) y → ¬ Dom x y → face f x y := by
  have no : ¬ Dom a x := by
    intro e
    have h' : meet a x = a := funext fun i => Nat.min_eq_left (e i)
    rw [h'] at h; omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp no
  have lo : meet a x i = x i := Nat.min_eq_right (by omega)
  have hc := cut_mem (a := meet a x) (b := a) i (x i) (by omega) (by omega)
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp
    ((cut_length (meet_left a x)).trans h)
  refine ⟨i,lo.symm,?_⟩
  intro y ho hn hy
  obtain ⟨j,_,hj,_⟩ := crossing ho hn hy
  rw [hu,List.mem_singleton] at hc hj
  have he := hj.trans hc.symm
  obtain ⟨rfl,hv⟩ := Prod.mk.inj he
  exact ⟨hv,hy⟩

def fill (a : Pt) (r : Ray) (t : Nat) : Pt := fun i =>
  if i = r.1.1 then r.1.2 else if i = r.2.1 then r.2.2 else a i + t

private theorem three_axes : ∀ i j k l : Axis,
    i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l = k := by decide

theorem fill_eq {r : Ray} {k : Axis} (hr : hit r y)
    (hi : k ≠ r.1.1) (hj : k ≠ r.2.1) (hk : a k ≤ y k) :
    fill a r (y k - a k) = y := by
  funext l
  unfold fill
  split
  · rename_i e; exact e.symm ▸ hr.2.1.symm
  · split
    · rename_i e; exact e.symm ▸ hr.2.2.symm
    · rename_i h1 h2
      rw [three_axes _ _ _ _ hr.1 hi hj h1 h2,Nat.add_sub_of_le hk]

theorem ray_remainder {r : Ray} {n : Nat} (ha : Dom a x) (hx : vol x ≤ vol a + n)
    (hr : hit r x) (hb : Dom a y) (hy : hit r y) (free : ¬ Dom x y) :
    y ∈ (List.range n).map (fill a r) := by
  obtain ⟨k,hk⟩ := Classical.not_forall.mp free
  have := ha.delta k
  have := hb k
  refine List.mem_map.mpr ⟨y k-a k,List.mem_range.mpr (by omega),fill_eq hy ?_ ?_ (hb k)⟩
  · intro e; rw [e,hr.2.1,hy.2.1] at hk; omega
  · intro e; rw [e,hr.2.2,hy.2.2] at hk; omega

theorem face_remainder {f : Axis} (hf : face f b x) (hy : face f b y)
    (hn : Dom (meet b x) y) (free : ¬ Dom x y) :
    y ∈ (newRays b x).map (fun r => fill b r 0) := by
  obtain ⟨i,j,hi,hj,ne,_,a,c⟩ := crossing hy.2 hn free
  have if' : f ≠ i := by intro e; subst i; rw [hy.1] at a; omega
  have jf' : f ≠ j := by intro e; subst j; rw [hy.1,hf.1] at c; omega
  have eq := fill_eq (a := b) (y := y) (r := ((i,y i),(j,y j))) ⟨ne,rfl,rfl⟩
    if' jf' (Nat.le_of_eq hy.1.symm)
  rw [hy.1,Nat.sub_self] at eq
  exact List.mem_map.mpr ⟨_,pairs_mem hi hj,eq⟩
end Tree3.Grid
end

-- Tree3/Cover.lean
section

namespace Tree3.Grid

/-- Bill a n l p witnesses a cover for the points of l above threshold a.
The potential p accounts for those points only. Overlaps are allowed. -/
inductive Bill (a : Pt) (n : Nat) (l : List Pt) : Nat → Prop where
  | coarse (rs : List Ray) (es : List Pt)
      (hc : ∀ y ∈ l, Dom a y → onRay rs y ∨ y ∈ es) :
      Bill a n l (rough rs.length n es.length)
  | precise (f : Axis) (b : Pt) (es : List Pt) (ab : Dom a b)
      (hb : b f = a f) (hm : vol b - vol a < n)
      (hc : ∀ y ∈ l, Dom a y → face f b y ∨ y ∈ es) :
      Bill a n l (fine (vol b - vol a) n es.length)

variable {a x : Pt} {l : List Pt} {n P : Nat}

theorem Bill.pack (h : Bill a n l P) (hn : 0 < n) :
    ∃ (rs : List Ray) (es : List Pt), Lower rs.length n es.length P ∧
      ∀ y ∈ l, Dom a y → onRay rs y ∨ y ∈ es := by
  cases h with
  | coarse rs es hc => exact ⟨rs,es,rough_lower hn,hc⟩
  | precise f b es ab _ hm hc =>
    refine ⟨faceRays a b f,es,?_,fun y hy ha => (hc y hy ha).imp_left (face_hits ha)⟩
    rw [faceRays,List.length_map,cut_length ab]
    exact fine_lower hm

private theorem erase_one {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ l' : List α, l.length = l'.length+1 ∧ ∀ y ∈ l, y = x ∨ y ∈ l' := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  refine ⟨s++t,by simp [Nat.add_assoc],?_⟩
  intro y hy
  simp only [List.mem_append,List.mem_cons] at *
  exact hy.elim (fun h => .inr (.inl h)) (fun h => h.imp_right Or.inr)

private theorem spend {x : Pt} {l es : List Pt} {B : Pt → Prop}
    (hc : ∀ y ∈ x::l, Dom a y → B y ∨ y ∈ es)
    (hf : ∀ y ∈ l, ¬ Dom x y) (he : x ∈ es) :
    ∃ es' : List Pt, es.length = es'.length+1 ∧ ∀ y ∈ l, Dom a y → B y ∨ y ∈ es' := by
  obtain ⟨t,ht,sub⟩ := erase_one he
  refine ⟨t,ht,?_⟩
  intro y hy ha
  apply (hc y (List.mem_cons_of_mem x hy) ha).imp_right
  intro e
  rcases sub y e with rfl|mem
  · exact False.elim (hf y hy (.refl y))
  · exact mem

theorem Bill.outside (h : Bill a n (x::l) P) (ha : Dom a x) (hx : vol x ≤ vol a+n)
    (hf : ∀ y ∈ l, ¬ Dom x y) : ∃ P', Bill a (n+1) l P' ∧ P' ≤ P := by
  cases h with
  | coarse rs es hc =>
    rcases hc x (by simp) ha with ⟨r,hr,hitx⟩|he
    · obtain ⟨rs',len,sub⟩ := erase_one hr
      refine ⟨_,.coarse rs' (es++(List.range n).map (fill a r)) ?_,?_⟩
      · intro y hy hb
        rcases hc y (List.mem_cons_of_mem x hy) hb with ⟨s,hs,hity⟩|ey
        · rcases sub s hs with rfl|hs'
          · exact .inr (List.mem_append_right _ (ray_remainder ha hx hitx hb hity (hf y hy)))
          · exact .inl ⟨_,hs',hity⟩
        · exact .inr (List.mem_append_left _ ey)
      · rw [rough,rough,List.length_append,List.length_map,List.length_range,len,
          Nat.pow_succ,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
    · obtain ⟨t,ht,sub⟩ := spend hc hf he
      exact ⟨_,.coarse rs t sub,by unfold rough; rw [ht,show n+1+t.length = n+(t.length+1) by omega]; exact Nat.le_refl _⟩
  | precise f b es ab hb hm hc =>
    rcases hc x (by simp) ha with hfx|he
    · let b' := meet b x
      let q := vol b - vol b'
      have he := meet_lt hfx.2
      have ab' : Dom a b' := dom_meet ab ha
      have hb' : b' f = a f := by simp [b',meet,hfx.1,hb]
      have hvol := ab.vol_le
      have hvol' := ab'.vol_le
      change vol b' < vol b at he
      refine ⟨_,.precise f b' (es ++ (newRays b x).map (fun r => fill b r 0))
        ab' hb' (by omega) ?_,?_⟩
      · intro y hy hay
        rcases hc y (List.mem_cons_of_mem x hy) hay with hfy|ey
        · by_cases hby : Dom b' y
          · exact .inr (List.mem_append_right _ (face_remainder hfx hfy hby (hf y hy)))
          · exact .inl ⟨hfy.1.trans (hb.trans hb'.symm),hby⟩
        · exact .inr (List.mem_append_left _ ey)
      · apply fine_step (q := q) (by unfold q; omega) hm (by unfold q; omega)
        rw [List.length_append,List.length_map,newRays_length]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by unfold q b'; omega)) _
    · obtain ⟨t,ht,sub⟩ := spend hc hf he
      refine ⟨_,.precise f b t ab hb (by omega) sub,?_⟩
      unfold fine
      rw [ht,show n+1-(vol b-vol a)+t.length = n-(vol b-vol a)+(t.length+1) by omega]
      exact Nat.le_refl _

theorem Bill.inside (h : Bill a n (x::l) P) (hn : 0 < n) (ha : ¬ Dom a x)
    (hx : vol x ≤ vol a+n) (hf : ∀ y ∈ l, ¬ Dom x y) :
    let q := vol a - vol (meet a x)
    ∃ P', Bill (meet a x) (n+q+1) l P' ∧ P' ≤ iter q P := by
  let q := vol a - vol (meet a x)
  have hlt := meet_lt ha
  have hq : 0 < q := by unfold q; omega
  obtain ⟨rs,es,lo,hc⟩ := h.pack hn
  by_cases small : q = 1 ∧ rs.length = 0
  · obtain ⟨hq1,hr⟩ := small
    obtain ⟨f,hf',face'⟩ := single_face (a := a) (x := x) hq1
    have hv : vol x - vol (meet a x) ≤ n+1 := by unfold q at hq1; omega
    refine ⟨_,.precise f x es (meet_right _ _) hf' (by omega) ?_,?_⟩
    · intro y hy hy'
      by_cases old : Dom a y
      · rcases hc y (List.mem_cons_of_mem x hy) old with ⟨r,hr',_⟩|ey
        · rw [List.eq_nil_of_length_eq_zero hr] at hr'; simp at hr'
        · exact .inr ey
      · exact .inl (face' y old hy' (hf y hy))
    · change fine _ (n+q+1) _ ≤ iter q P
      rw [hq1]
      exact single_fine hv lo.2.1
  · refine ⟨_,.coarse (rs++newRays a x) es ?_,?_⟩
    · intro y hy hy'
      by_cases old : Dom a y
      · rcases hc y (List.mem_cons_of_mem x hy) old with ⟨r,hr,hit'⟩|ey
        · exact .inl ⟨_,List.mem_append_left _ hr,hit'⟩
        · exact .inr ey
      · obtain ⟨_,hr,hit'⟩ := crossing_ray old hy' (hf y hy)
        exact .inl ⟨_,List.mem_append_right _ hr,hit'⟩
    · have len : (rs++newRays a x).length ≤ rs.length+q*(n+q) := by
        rw [List.length_append,newRays_length]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by unfold q; omega)) _
      apply Nat.le_trans (Nat.mul_le_mul_right _ (exp_mono len))
      change rough (rs.length+q*(n+q)) (n+q+1) es.length ≤ iter q P
      by_cases one : q = 1
      · have hr : 0 < rs.length := by omega
        rw [one]
        exact single_rough lo hn hr
      · exact multi_rough lo (by omega)

/-- The potential bounds the final time of any finite run. -/
theorem finish {G j : Nat} (run : Run (cost G) Dom j l) (h : Bill a n l P)
    (hn : 0 < n) (hj : j = G + vol a + n) :
    j+l.length+3 ≤ G+iter (vol a) P := by
  induction l generalizing a n P j with
  | nil =>
    obtain ⟨rs,es,lo,_⟩ := h.pack hn
    have := lo.2.1
    have := iter_lower (vol a) P
    simp only [List.length_nil]; omega
  | cons x l ih =>
    obtain ⟨hx,hf,k⟩ := run.uncons
    unfold cost at hx
    rw [List.length_cons]
    by_cases ha : Dom a x
    · obtain ⟨P',h',le⟩ := h.outside ha (by omega) hf
      have b := ih k h' (by omega) (by omega)
      have := iter_mono (vol a) le
      omega
    · obtain ⟨P',h',le⟩ := h.inside hn ha (by omega) hf
      have := meet_lt ha
      have b := ih k h' (by omega) (by omega)
      have z := iter_mono (vol (meet a x)) le
      rw [← iter_add,Nat.add_sub_of_le (Nat.le_of_lt this)] at z
      omega

end Tree3.Grid
end

-- Tree3/Grid.lean
section

namespace Tree3.Grid

abbrev Pair := Nat × Nat
def cost1 (G x : Nat) := G+x
def cost2 (G : Nat) (x : Pair) := G+x.1+x.2
def dom2 (x y : Pair) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def pt (i : Nat) (x : Pair) : Pt := fun k => if k = 0 then i else if k = 1 then x.1 else x.2

theorem pt_vol (i : Nat) (x : Pair) : vol (pt i x) = i+x.1+x.2 := rfl
theorem pt_dom {i j : Nat} {x y : Pair} : Dom (pt i x) (pt j y) ↔ i ≤ j ∧ dom2 x y := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · intro h k
    rcases axes k with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

variable {p G : Nat}

theorem upper3 {l : List Pt} (hp : G ≤ p) (h : Run (cost G) Dom p l) :
    p+l.length+3 ≤ G+tower (p-G+2) := by
  cases l with
  | nil =>
    have := iter_lower (p-G) 4
    rw [show 4 = tower 2 from rfl,iter_tower] at this
    have : tower 2 = 4 := rfl
    simp only [List.length_nil]; omega
  | cons x l =>
    obtain ⟨hx,hf,k⟩ := h.uncons
    unfold cost at hx
    let d := p-G-vol x
    have hd : p = G+vol x+d := by unfold d; omega
    have bill : Bill x (d+1) l (rough 0 (d+1) 0) :=
      .coarse [] [] (fun y hy ha => False.elim (hf y hy ha))
    have fin := finish k bill (by omega) (by omega)
    have init : rough 0 (d+1) 0 ≤ iter d (tower 2) := by
      have := iter_lower d 4
      rw [show tower 2 = 4 from rfl]
      simp [rough]; omega
    have lb := iter_mono (vol x) init
    rw [← iter_add,iter_tower,show vol x+d+2 = p-G+2 by omega] at lb
    rw [List.length_cons]; omega

theorem upper2 {l : List Pair} (hp : G ≤ p) (h : Run (cost2 G) dom2 p l) :
    p+l.length+3 ≤ G+2^(p-G+2) := by
  cases l with
  | nil =>
    rw [Nat.pow_add,List.length_nil]
    have : p-G < 2^(p-G) := Nat.lt_two_pow_self
    omega
  | cons x l =>
    obtain ⟨hx,hf,k⟩ := h.uncons
    let a : Pt := fun _ => 0
    have ha : vol a = 0 := rfl
    have h' : Run (cost G) Dom (p+1) (l.map (pt 0)) :=
      k.map _ (by intro y _; simp [cost,cost2,pt_vol,Nat.add_assoc])
        (fun _ _ _ _ h => (pt_dom.mp h).2)
    have he : vol (pt 0 x)-vol a ≤ p-G := by
      rw [ha,pt_vol]; unfold cost2 at hx; omega
    have b : Bill a (p-G+1) (l.map (pt 0)) (fine (vol (pt 0 x)-vol a) (p-G+1) 0) := by
      refine .precise 0 (pt 0 x) [] (fun _ => Nat.zero_le _) rfl (by omega) ?_
      intro y hy _
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact .inl ⟨rfl,fun e => hf _ ht (pt_dom.mp e).2⟩
    have fin := finish h' b (by omega) (by omega)
    rw [List.length_map,ha,iter] at fin
    rw [ha] at he
    have lb := fine_start (e := 0) he
    rw [List.length_cons,Nat.pow_add]
    omega

theorem upper1 {l : List Nat} (hp : G ≤ p) (h : Run (cost1 G) (· ≤ ·) p l) :
    p+l.length+G ≤ 2*p+1 := by
  have bounded {b : Nat} {l : List Nat} (h : l.Pairwise (fun a b => ¬a ≤ b))
      (hb : ∀ x ∈ l, x < b) : l.length ≤ b := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,t⟩ := List.pairwise_cons.mp h
      have := ih (b := x) t (fun y hy => Nat.lt_of_not_ge (a y hy))
      have := hb x (by simp)
      rw [List.length_cons]; omega
  cases l with
  | nil => simp; omega
  | cons x l =>
    obtain ⟨c,f,k⟩ := h.uncons
    have := bounded (b := x) k.pairwise (fun y hy => Nat.lt_of_not_ge (f y hy))
    unfold cost1 at c; rw [List.length_cons]; omega

theorem descent {α : Type} {r : α → α → Prop} {w : α → Nat}
    (n : Nat) (f : Nat → α) (h : ∀ i, i ≤ n → w (f i) ≤ p)
    (d : ∀ i j, j < i → i ≤ n → ¬ r (f i) (f j)) :
    ∃ l, Run w r p l ∧ l.length = n+1 ∧ ∀ y ∈ l, ∃ i, i ≤ n ∧ y = f i := by
  induction n with
  | zero =>
    refine ⟨[f 0],.cons (h 0 (by omega)) (by simp) .nil,rfl,?_⟩
    intro y hy; exact ⟨0,Nat.le_refl _,List.mem_singleton.mp hy⟩
  | succ n ih =>
    obtain ⟨l,hl,he,hm⟩ := ih (fun i hi => h i (by omega)) (fun i j hij hi => d i j hij (by omega))
    refine ⟨f (n+1)::l,.cons (h _ (Nat.le_refl _)) ?_ (hl.weaken (by omega)),by simp [he],?_⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := hm _ hy
      exact d _ _ (by omega) (by omega)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_,Nat.le_refl _,rfl⟩
      · obtain ⟨i,hi,rfl⟩ := hm _ hy
        exact ⟨i,by omega,rfl⟩

theorem lower1 (hp : G ≤ p) :
    ∃ l, Run (cost1 G) (· ≤ ·) p l ∧ p+l.length+G = 2*p+1 := by
  obtain ⟨l,hl,he,_⟩ := descent (w := cost1 G) (r := (· ≤ ·)) (p := p) (p-G) id
    (by simp [cost1]; omega) (by simp; omega)
  exact ⟨l,hl,by omega⟩

/-- Stack d+1 decreasing layers. The next starting slack depends only on the
slack of the previous layer, so the same induction covers both dimensions. -/
private theorem stack {α : Type} {r : α → α → Prop} {w : α → Nat}
    (level : α → Nat) (ordered : ∀ x y, r x y → level x ≤ level y)
    (F : Nat → Nat → Nat) (step : ∀ d z, F (d+1) z = F d (F 1 z))
    (row : ∀ i j, G+i ≤ j → ∃ l, Run w r j l ∧
      j+l.length+3 = G+i+F 1 (j-G-i+2) ∧ ∀ x ∈ l, level x = i)
    (d : Nat) (hp : G+d ≤ p) :
    ∃ l, Run w r p l ∧ p+l.length+3 = G+F (d+1) (p-G-d+2) ∧ ∀ x ∈ l, level x ≤ d := by
  induction d generalizing p with
  | zero =>
    obtain ⟨l,hl,he,hm⟩ := row 0 p hp
    exact ⟨l,hl,he,fun x hx => Nat.le_of_eq (hm x hx)⟩
  | succ d ih =>
    obtain ⟨l,hl,he,hm⟩ := row (d+1) p hp
    obtain ⟨t,ht,et,mt⟩ := ih (p := p+l.length) (by omega)
    refine ⟨l++t,hl.append ht ?_,?_,?_⟩
    · intro x hx y hy hr
      have := ordered x y hr; have := hm x hx; have := mt y hy; omega
    · rw [List.length_append,← Nat.add_assoc,et,step (d+1)]
      rw [show p+l.length-G-d+2 = F 1 (p-G-(d+1)+2) by omega]
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact Nat.le_of_eq (hm _ h)
      · exact Nat.le_trans (mt _ h) (by omega)

theorem lower2 (hp : G ≤ p) :
    ∃ l, Run (cost2 G) dom2 p l ∧ p+l.length+3 = G+2^(p-G+2) := by
  have row (i j : Nat) (h : G+i ≤ j) : ∃ l, Run (cost2 G) dom2 j l ∧
      j+l.length+3 = G+i+2^1*(j-G-i+2) ∧ ∀ x ∈ l, x.1 = i := by
    obtain ⟨l,hl,he⟩ := lower1 h
    refine ⟨l.map (i,·),hl.map _ (fun _ _ => Nat.le_refl _) (fun _ _ _ _ h => h.2),
      by rw [List.length_map]; omega,?_⟩
    intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨l,hl,he,_⟩ := stack (r := dom2) Prod.fst (fun _ _ h => h.1)
    (fun d z => 2^d*z) (by intro d z; rw [Nat.pow_succ,Nat.mul_assoc])
    row (p-G) (p := p) (by omega)
  refine ⟨l,hl,?_⟩
  rw [he,Nat.sub_self,Nat.pow_succ 2 (p-G+1)]

theorem lower3 (hp : G ≤ p) :
    ∃ l, Run (cost G) Dom p l ∧ p+l.length+3 = G+tower (p-G+2) := by
  have row (i j : Nat) (h : G+i ≤ j) : ∃ l, Run (cost G) Dom j l ∧
      j+l.length+3 = G+i+iter 1 (j-G-i+2) ∧ ∀ x ∈ l, x 0 = i := by
    obtain ⟨l,hl,he⟩ := lower2 h
    refine ⟨l.map (pt i),hl.map _ (by intro y _; simp [cost,pt_vol,cost2,Nat.add_assoc])
      (fun _ _ _ _ h => (pt_dom.mp h).2),?_,?_⟩
    · rw [List.length_map,he,Nat.sub_add_eq]; rfl
    · intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨l,hl,he,_⟩ := stack (r := Dom) (fun x => x 0) (fun _ _ h => h 0)
    iter (fun _ _ => rfl) row (p-G) (p := p) (by omega)
  refine ⟨l,hl,?_⟩
  rw [he,Nat.sub_self,show 0+2 = tower 1 by rfl,iter_tower]

end Tree3.Grid
end

-- Tree3/Comb.lean
section

namespace Tree3.Comb
open Grid RT

def leaf (c : Color) := node c []
def up (c : Color) (t : RT) := node c [t]
def fork (c : Color) (t : RT) := node c [leaf c,t]
def wrap (c : Color) : Nat → RT → RT
  | 0,t => t
  | n+1,t => up c (wrap c n t)

def line (c : Color) (n : Nat) := wrap c n (leaf c)
def one (c : Color) (p : Pair) := wrap c p.1 (fork c (line c p.2))
def two (c : Color) (p : Pt) := wrap c (p 0) (fork c (one c (p 1,p 2)))

def Line (c : Color) (t : RT) := ∃ i, t = line c i
def One (c : Color) (t : RT) := ∃ i, t = one c i
def Two (c : Color) (t : RT) := ∃ i, t = two c i
def Q (c : Color) (t : RT) := One c t ∨ Line c t
def K (c : Color) (t : RT) := Two c t ∨ Q c t

variable {c : Color} {a b : RT} {i j : Nat} {p q : Pair} {x y : Pt}

theorem size_wrap (c : Color) (i : Nat) (a : RT) : sz (wrap c i a) = i + sz a := by
  induction i with
  | zero => simp [wrap]
  | succ i ih => rw [wrap,up,sz,forestSize,forestSize,ih]; omega

theorem size_line (c : Color) (i : Nat) : sz (line c i) = 1+i := by
  rw [line,size_wrap,show sz (leaf c) = 1 by rfl,Nat.add_comm]

theorem size_fork (c : Color) (t : RT) : sz (fork c t) = 2+sz t := by
  rw [fork,sz,forestSize,forestSize,forestSize,show sz (leaf c) = 1 by rfl]; omega

theorem size_one (c : Color) (p : Pair) : sz (one c p) = 3+p.1+p.2 := by
  rw [one,size_wrap,size_fork,size_line]; omega

theorem size_two (c : Color) (x : Pt) : sz (two c x) = 5+vol x := by
  rw [two,size_wrap,size_fork,size_one,vol]; omega

theorem sub_up (c : Color) (t : RT) : Emb t (up c t) :=
  .down (show t ∈ [t] by simp) (.refl _)
theorem sub_fork (c : Color) (t : RT) : Emb t (fork c t) :=
  .down (show t ∈ [leaf c,t] by simp) (.refl _)

theorem sub_wrap (c : Color) (n : Nat) (t : RT) : Emb t (wrap c n t) := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ih.trans (sub_up _ _)

theorem leaf_node (c : Color) (l : List RT) : Emb (leaf c) (node c l) :=
  Emb.node_iff.mpr (.inr ⟨rfl,Matches.nil _⟩)

theorem up_iff : Emb (up c a) (up c b) ↔ Emb a b := by
  constructor
  · intro h
    rcases Emb.node_iff.mp h with ⟨t,ht,he⟩|⟨_,f,_,he⟩
    · rw [List.mem_singleton] at ht; subst t
      exact (sub_up _ _).trans he
    · have e : f 0 = 0 := (show ∀ i : Fin 1, i = 0 by decide) _
      have hh := he 0; rw [e] at hh; exact hh
  · intro h
    exact Emb.node_iff.mpr (.inr ⟨rfl,Matches.cons h (Matches.nil _)⟩)

theorem fork_mono (h : Emb a b) : Emb (fork c a) (fork c b) :=
  Emb.node_iff.mpr (.inr ⟨rfl,Matches.cons (.refl _) (Matches.cons h (Matches.nil _))⟩)

theorem wrap_mono (h : i ≤ j) (he : Emb a b) : Emb (wrap c i a) (wrap c j b) := by
  induction i generalizing j with
  | zero => exact he.trans (sub_wrap _ _ _)
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact up_iff.mpr (ih (by omega))

theorem fork_leaf : ¬ Emb (fork c a) (leaf c) := by
  intro h
  rcases Emb.node_iff.mp h with ⟨t,ht,_⟩|⟨_,f,_⟩
  · simp at ht
  · exact Fin.elim0 (f 0)

theorem fork_up (h : Emb (fork c a) (up c b)) : Emb (fork c a) b := by
  rcases Emb.node_iff.mp h with ⟨t,ht,he⟩|⟨_,f,inj,_⟩
  · rw [List.mem_singleton] at ht; exact ht ▸ he
  · have eq : (0 : Fin 2) = 1 := inj ((show ∀ i j : Fin 1, i = j by decide) _ _)
    contradiction

theorem fork_wrap (h : Emb (fork c a) (wrap c i b)) : Emb (fork c a) b := by
  induction i with
  | zero => exact h
  | succ i ih => exact ih (fork_up h)

theorem fork_line : ¬ Emb (fork c a) (line c i) := fun h => fork_leaf (fork_wrap (i := i) h)

theorem fork_cancel (hb : Emb (leaf c) b) (h : Emb (fork c a) (fork c b)) : Emb a b := by
  rcases Emb.node_iff.mp h with ⟨t,ht,he⟩|⟨_,f,_,he⟩
  · simp at ht
    rcases ht with rfl|rfl
    · exact False.elim (fork_leaf he)
    · exact (sub_fork _ _).trans he
  · have hh := he 1
    have e : f 1 = 0 ∨ f 1 = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
    rcases e with e|e <;> rw [e] at hh
    · exact Emb.trans (x := a) hh hb
    · exact hh

theorem line_iff : Emb (line c i) (line c j) ↔ i ≤ j := by
  refine ⟨?_,fun h => wrap_mono h (.refl _)⟩
  induction i generalizing j with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    cases j with
    | zero =>
      intro h
      rcases Emb.node_iff.mp (show Emb (up c (line c i)) (leaf c) from h) with
        ⟨_,ht,_⟩|⟨_,f,_⟩
      · simp at ht
      · exact Fin.elim0 (f 0)
    | succ j => exact fun h => Nat.succ_le_succ (ih (up_iff.mp h))

theorem one_line : ¬ Emb (one c p) (line c i) :=
  fun h => fork_line ((sub_wrap _ _ _).trans h)

theorem two_one : ¬ Emb (two c x) (one c p) := by
  intro h
  have h' := (sub_wrap c (x 0) _).trans h
  have h'' := fork_wrap (i := p.1) h'
  exact one_line (fork_cancel (sub_wrap c p.2 _) h'')

theorem one_leaf (c : Color) (p : Pair) : Emb (leaf c) (one c p) :=
  (leaf_node _ _).trans (sub_wrap c p.1 (fork c (line c p.2)))

theorem two_line : ¬ Emb (two c x) (line c i) :=
  fun h => fork_line ((sub_wrap _ _ _).trans h)

theorem two_not_Q (hx : Two c a) (hy : Q c b) : ¬ Emb a b := by
  obtain ⟨x,rfl⟩ := hx
  rcases hy with ⟨p,rfl⟩|⟨i,rfl⟩
  · exact two_one
  · exact two_line

/-- A first fork which cannot fit below the target fork forces the two
initial gaps to compare. -/
theorem cancel_gap (hb : Emb (leaf c) b) (ha : ¬ Emb (fork c a) b) :
    Emb (wrap c i (fork c a)) (wrap c j (fork c b)) ↔ i ≤ j ∧ Emb a b := by
  refine ⟨?_,fun h => wrap_mono h.1 (fork_mono h.2)⟩
  induction i generalizing j with
  | zero => exact fun h => ⟨Nat.zero_le _,fork_cancel hb (fork_wrap (i := j) h)⟩
  | succ i ih =>
    cases j with
    | succ j =>
      intro h
      have := ih (j := j) (up_iff.mp h)
      exact ⟨Nat.succ_le_succ this.1,this.2⟩
    | zero =>
      intro h
      have no : ¬ Emb (wrap c i (fork c a)) b :=
        fun k => ha ((sub_wrap _ _ _).trans k)
      have no' : ¬ Emb (wrap c i (fork c a)) (leaf c) :=
        fun k => fork_leaf ((sub_wrap _ _ _).trans k)
      rcases Emb.node_iff.mp (show Emb (up c (wrap c i (fork c a))) (fork c b) from h)
        with ⟨t,ht,he⟩|⟨_,f,_,he⟩
      · simp at ht
        rcases ht with rfl|rfl
        · exact False.elim (no' ((sub_up _ _).trans he))
        · exact False.elim (no ((sub_up _ _).trans he))
      · have hh := he 0
        have e : f 0 = 0 ∨ f 0 = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) _
        rcases e with e|e <;> rw [e] at hh
        · exact False.elim (no' hh)
        · exact False.elim (no hh)

theorem one_iff : Emb (one c p) (one c q) ↔ dom2 p q := by
  unfold one dom2
  rw [cancel_gap (b := line c q.2) (sub_wrap c q.2 _) fork_line,line_iff]

theorem two_iff : Emb (two c x) (two c y) ↔ Dom x y := by
  have no : ¬ Emb (fork c (one c (x 1,x 2))) (one c (y 1,y 2)) :=
    fun h => one_line (fork_cancel (sub_wrap c (y 2) _) (fork_wrap (i := y 1) h))
  rw [two,two,cancel_gap (one_leaf c _) no,one_iff]
  exact ⟨fun h i => by rcases axes i with rfl|rfl|rfl; exact h.1; exact h.2.1; exact h.2.2,
    fun h => ⟨h 0,h 1,h 2⟩⟩

theorem line_one (h : i ≤ p.1+p.2+1) : Emb (line c i) (one c p) := by
  have inner : Emb (line c (p.2+1)) (fork c (line c p.2)) :=
    Emb.node_iff.mpr (.inr ⟨rfl,Matches.skip _ (Matches.refl (fun _ => Emb.refl _) _)⟩)
  have add (m n : Nat) : line c (m+n) = wrap c m (line c n) := by
    induction m with
    | zero => rw [Nat.zero_add]; rfl
    | succ m ih => rw [Nat.succ_add]; exact congrArg (up c) ih
  apply Emb.trans (line_iff.mpr h)
  rw [Nat.add_assoc,add]
  exact wrap_mono (Nat.le_refl _) inner

theorem Q_extend (ha : Q c a) : ∃ p, Emb a (one c p) ∧ p.1+p.2 ≤ sz a := by
  rcases ha with ⟨p,rfl⟩|⟨i,rfl⟩
  · exact ⟨p,.refl _,by rw [size_one]; omega⟩
  · exact ⟨(i,0),line_one (by simp),by rw [size_line]; simp⟩

theorem one_two (h : (p.1 ≤ x 0 ∧ p.2 ≤ x 1) ∨
    (p.1 ≤ x 0 ∧ p.2 ≤ x 2) ∨ (p.1 ≤ x 1 ∧ p.2 ≤ x 2)) :
    Emb (one c p) (two c x) := by
  rcases h with h|h|h
  · exact wrap_mono h.1 (fork_mono (line_one (p := (x 1,x 2)) (by simp; omega)))
  · exact wrap_mono h.1 (fork_mono (line_one (p := (x 1,x 2)) (by simp; omega)))
  · exact ((one_iff (q := (x 1,x 2)) (p := p) (c := c)).mpr h).trans
      ((sub_fork _ _).trans (sub_wrap _ _ _))

end Tree3.Comb
end

-- Tree3/Reorder.lean
section

namespace Tree3
variable {α β : Type} {w : α → Nat} {r : α → α → Prop} {p : Nat} {l : List α}
    {P Q : α → Prop}

/-- Recover a coordinate sequence by choosing a representation for each item. -/
theorem Run.pull {s : β → β → Prop} {v : β → Nat} (h : Run w r p l)
    (f : β → α) (repr : ∀ a ∈ l, ∃ z, a = f z)
    (hv : ∀ z, v z ≤ w (f z)) (hs : ∀ y z, s y z → r (f y) (f z)) :
    ∃ t, Run v s p t ∧ t.map f = l := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons p a l hc hb _ ih =>
    obtain ⟨x,rfl⟩ := repr a (by simp)
    obtain ⟨t,ht,rfl⟩ := ih (fun _ h => repr _ (List.mem_cons_of_mem _ h))
    exact ⟨x::t,.cons (Nat.le_trans (hv x) hc)
      (fun y hy h => hb _ (List.mem_map.mpr ⟨y,hy,rfl⟩) (hs _ _ h)) ht,rfl⟩

theorem first_other (cover : ∀ a ∈ l, P a ∨ Q a) (has : ¬ ∀ a ∈ l, P a) :
    ∃ u x t, l = u++x::t ∧ (∀ a ∈ u, P a) ∧ Q x := by
  induction l with
  | nil => simp at has
  | cons a l ih =>
    by_cases pa : P a
    · obtain ⟨u,x,t,e,hp,hq⟩ := ih (fun _ ha => cover _ (List.mem_cons_of_mem _ ha))
        (by intro h; exact has (by simpa [pa] using h))
      exact ⟨a::u,x,t,by rw [e]; rfl,by simpa [pa] using hp,hq⟩
    · exact ⟨[],a,l,rfl,by simp,(cover a (by simp)).resolve_left pa⟩

/-- Stable partition at a fixed budget. Early items fit even at p.
Every late item can only move to the right. -/
theorem Run.partition (h : Run w r p l) (cover : ∀ a ∈ l, P a ∨ Q a)
    (small : ∀ a ∈ l, P a → w a ≤ p) :
    ∃ u t : List α, u.length + t.length = l.length ∧ Run w r p u ∧
      Run w r (p+u.length) t ∧ (∀ a ∈ u, P a) ∧ (∀ a ∈ t, Q a) := by
  suffices aux : ∀ j, Run w r j l →
      ∃ u t : List α, u.length + t.length = l.length ∧ u.Pairwise (fun a b => ¬r a b) ∧
        Run w r (j+u.length) t ∧ (∀ a ∈ u, P a ∧ w a ≤ p) ∧
        (∀ a ∈ t, Q a) ∧ (∀ a ∈ u, a ∈ l) ∧ (∀ a ∈ t, a ∈ l) by
    obtain ⟨u,t,eq,hu,ht,up,tq,_⟩ := aux p h
    exact ⟨u,t,eq,Run.iff_indices.mpr ⟨fun i _ =>
      Nat.le_trans (up _ (List.getElem_mem _)).2 (by omega),hu⟩,ht,fun _ ha => (up _ ha).1,tq⟩
  clear h
  induction l with
  | nil => exact fun j _ => ⟨[],[],rfl,.nil,.nil,by simp⟩
  | cons x l ih =>
    intro j hj
    obtain ⟨cx,bx,k⟩ := hj.uncons
    obtain ⟨u,t,eq,hu,ht,up,tq,us,ts⟩ := ih
      (fun y hy => cover y (List.mem_cons_of_mem _ hy))
      (fun y hy => small y (List.mem_cons_of_mem _ hy)) _ k
    rcases cover x (by simp) with px|qx
    · refine ⟨x::u,t,by simp only [List.length_cons]; omega,
        .cons (fun y hy => bx _ (us _ hy)) hu,?_,?_,tq,?_,?_⟩
      · rw [List.length_cons,show j+(u.length+1) = j+1+u.length by omega]; exact ht
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨px,small _ (by simp) px⟩
        · exact up _ hy
      · exact fun _ hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (us _))
      · exact fun _ hy => List.mem_cons_of_mem _ (ts _ hy)
    · refine ⟨u,x::t,by simp only [List.length_cons]; omega,hu,
        .cons (by omega) (fun _ hy => bx _ (ts _ hy)) ?_,up,?_,?_,?_⟩
      · rw [show j+u.length+1 = j+1+u.length by omega]; exact ht
      · simpa [qx] using tq
      · exact fun _ hy => List.mem_cons_of_mem _ (us _ hy)
      · exact fun _ hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (ts _))

/-- A chain ordered by size. -/
def Chain (S : RT → Prop) := ∀ a, S a → ∀ b, S b → sz a ≤ sz b → Emb a b

private theorem chain_len {S : RT → Prop} {l : List RT} {b : Nat}
    (hc : Chain S) (h : l.Pairwise (fun a b => ¬ Emb a b))
    (hs : ∀ a ∈ l, S a ∧ sz a < b) : l.length < b ∨ b = 0 := by
  induction l generalizing b with
  | nil => simp; omega
  | cons x l ih =>
    obtain ⟨f,t⟩ := List.pairwise_cons.mp h
    obtain ⟨px,lt⟩ := hs x (by simp)
    have u := ih (b := sz x) t (by
      intro a ha
      have pa := (hs _ (List.mem_cons_of_mem _ ha)).1
      exact ⟨pa,Nat.lt_of_not_ge (fun le => f a ha (hc _ px _ pa le))⟩)
    have := sz_pos x
    rw [List.length_cons]; omega

theorem chains_bound {l : List RT} (h : Run sz Emb p l) (cs : List (RT → Prop))
    (hc : ∀ S ∈ cs, Chain S) (es : List RT)
    (covered : ∀ a ∈ l, a ∈ es ∨ ∃ S ∈ cs, S a) :
    p+l.length ≤ 2^cs.length*(p+es.length) := by
  classical
  induction h generalizing cs es with
  | @nil p =>
    have := Nat.mul_le_mul_right (p+es.length) (show 1 ≤ 2^cs.length from Nat.two_pow_pos _)
    rw [Nat.one_mul] at this
    rw [List.length_nil]; omega
  | @cons p x l cx bx k ih =>
    rw [List.length_cons,show p+(l.length+1) = p+1+l.length by omega]
    rcases covered x (by simp) with he|⟨S,hs,px⟩
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem he
      have e : p+(a++x::b).length = p+1+(a++b).length := by simp; omega
      rw [e]
      apply ih cs hc (a++b)
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact bx _ hy (.refl _)
      simpa [ne] using covered y (List.mem_cons_of_mem x hy)
    · have chain := hc S hs
      obtain ⟨a,b,rfl⟩ := List.append_of_mem hs
      let sub := l.filter (fun y => decide (S y))
      have sub_mem (y) : y ∈ sub ↔ y ∈ l ∧ S y := by simp [sub]
      have small : sub.length < p := by
        have hh := chain_len (l := sub) (b := sz x) chain (k.pairwise.filter _) (by
          intro y hy
          obtain ⟨hy,py⟩ := (sub_mem y).mp hy
          exact ⟨py,Nat.lt_of_not_ge (fun le => bx _ hy (chain _ px _ py le))⟩)
        have := sz_pos x; omega
      have cover (y) (hy : y ∈ l) : y ∈ es++sub ∨ ∃ T ∈ a++b, T y := by
        rcases covered _ (List.mem_cons_of_mem x hy) with ey|⟨T,hT,py⟩
        · exact .inl (List.mem_append_left _ ey)
        · simp only [List.mem_append,List.mem_cons] at hT
          rcases hT with ha|rfl|hb
          · exact .inr ⟨_,List.mem_append_left _ ha,py⟩
          · exact .inl (List.mem_append_right _ ((sub_mem _).mpr ⟨hy,py⟩))
          · exact .inr ⟨_,List.mem_append_right _ hb,py⟩
      have valid : ∀ T ∈ a++b, Chain T := by
        intro T ht
        apply hc
        rcases List.mem_append.mp ht with ha|hb
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      apply Nat.le_trans (ih _ valid _ cover)
      rw [show (a++S::b).length = (a++b).length+1 by simp [Nat.add_assoc],Nat.pow_succ,
        Nat.mul_assoc,show (es++sub).length = es.length+sub.length from List.length_append]
      exact Nat.mul_le_mul_left _ (by omega)

end Tree3
end

-- Tree3/Layers.lean
section
namespace Tree3.Comb

open Grid
variable {c : Color} {p : Nat} {l : List RT}

def All (P : RT → Prop) (l : List RT) := ∀ x ∈ l, P x

theorem line_upper (hp : 1 ≤ p) (h : Run sz Emb p l) (hl : All (Line c) l) :
    p+l.length ≤ 2*p := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost1 1) (s := (· ≤ ·)) (line c) hl
    (by intro i; rw [size_line]; exact Nat.le_refl _) (fun _ _ => line_iff.mpr)
  have := upper1 hp ht
  rw [List.length_map]; omega

theorem one_upper (hp : 3 ≤ p) (h : Run sz Emb p l) (hl : All (One c) l) :
    p+l.length ≤ 2^(p-1) := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost2 3) (s := dom2) (one c) hl
    (by intro i; rw [size_one]; exact Nat.le_refl _) (fun _ _ => one_iff.mpr)
  have b := upper2 hp ht
  rw [show p-3+2 = p-1 by omega] at b
  rw [List.length_map]; omega

theorem two_upper (hp : 5 ≤ p) (h : Run sz Emb p l) (hl : All (Two c) l) :
    p+l.length ≤ tower (p-3)+2 := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost 5) (s := Dom) (two c) hl
    (by intro i; rw [size_two]; exact Nat.le_refl _) (fun _ _ => two_iff.mpr)
  have b := upper3 hp ht
  rw [show p-5+2 = p-3 by omega] at b
  rw [List.length_map]; omega

theorem line_lower (c : Color) (hp : 1 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Line c) l ∧ p+l.length = 2*p := by
  obtain ⟨l,hl,eq⟩ := lower1 hp
  refine ⟨l.map (line c),hl.map _ (by intro i _; rw [size_line]; exact Nat.le_refl _)
    (fun _ _ _ _ => line_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem one_lower (c : Color) (hp : 3 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (One c) l ∧ p+l.length = 2^(p-1) := by
  obtain ⟨l,hl,eq⟩ := lower2 hp
  rw [show p-3+2 = p-1 by omega] at eq
  refine ⟨l.map (one c),hl.map _ (by intro i _; rw [size_one]; exact Nat.le_refl _)
    (fun _ _ _ _ => one_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem two_lower (c : Color) (hp : 5 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Two c) l ∧ p+l.length = tower (p-3)+2 := by
  obtain ⟨l,hl,eq⟩ := lower3 hp
  rw [show p-5+2 = p-3 by omega] at eq
  refine ⟨l.map (two c),hl.map _ (by intro i _; rw [size_two]; exact Nat.le_refl _)
    (fun _ _ _ _ => two_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem Q_lower (c : Color) (hp : 3 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Q c) l ∧ p+l.length = 2^p := by
  obtain ⟨l,hl,ol,el⟩ := one_lower c hp
  obtain ⟨t,ht,lt,et⟩ := line_lower c (show 1 ≤ p+l.length by omega)
  refine ⟨l++t,hl.append ht ?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,rfl⟩ := ol _ hx
    obtain ⟨_,rfl⟩ := lt _ hy
    exact one_line
  · intro x hx
    exact (List.mem_append.mp hx).imp (ol x) (lt x)
  · rw [List.length_append,← Nat.add_assoc,et,el,← Nat.pow_succ',
        show (p-1).succ = p by omega]

/-- Move the one-fork combs occurring after the first chain in front of
that chain. Their longest paths witness the required budget. -/
theorem Q_upper (hp : 3 ≤ p) (h : Run sz Emb p l) (hl : All (Q c) l) :
    p+l.length ≤ 2^p := by
  by_cases ho : All (One c) l
  · exact Nat.le_trans (one_upper hp h ho) (exp_mono (by omega))
  obtain ⟨u,x,t,rfl,ou,i,rfl⟩ := first_other (P := One c) (Q := Line c) hl ho
  obtain ⟨hu,ht,cross⟩ := h.split
  obtain ⟨hi,avoid,_⟩ := ht.uncons
  have small : ∀ a ∈ line c i::t, One c a → sz a ≤ p+u.length := by
    intro a ha oa
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hi
    obtain ⟨q,rfl⟩ := oa
    have lt : ¬i ≤ q.1+q.2+1 := fun he => avoid _ ha (line_one he)
    rw [size_one]; rw [size_line] at hi; omega
  let A := fun y => One c y ∧ y ∈ line c i::t
  have cover (y) (hy : y ∈ line c i::t) : A y ∨ Line c y :=
    (show One c y ∨ Line c y from hl _ (List.mem_append_right u hy)).imp_left (fun h => ⟨h,hy⟩)
  obtain ⟨a,b,e,ha,hb,oa,lb⟩ := ht.partition cover (fun y hy h => small y hy h.1)
  have h' := hu.append ha (fun x hx y hy => cross x hx y (oa y hy).2)
  have b1 := one_upper hp h' (c := c)
    (fun x hx => (List.mem_append.mp hx).elim (ou x) (fun hy => (oa _ hy).1))
  have b2 := line_upper (by omega) hb lb
  rw [List.length_append] at b1
  rw [List.length_append,show p = (p-1).succ by omega,Nat.pow_succ]
  omega

theorem K_lower (c : Color) (hp : 5 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (K c) l ∧ p+l.length = 2^(tower (p-3)+2) := by
  obtain ⟨l,hl,ol,el⟩ := two_lower c hp
  obtain ⟨t,ht,lt,et⟩ := Q_lower c (show 3 ≤ p+l.length by omega)
  refine ⟨l++t,hl.append ht (fun _ hx _ hy => two_not_Q (ol _ hx) (lt _ hy)),?_,?_⟩
  · intro x hx; exact (List.mem_append.mp hx).imp (ol x) (lt x)
  · rw [List.length_append,← Nat.add_assoc,et,el]

end Tree3.Comb
end

-- Tree3/TailCount.lean
section
namespace Tree3.Comb
open Grid

variable {c : Color} {a : RT} {r v : Nat} {x y : Pt}

/-- Two long gaps anywhere on the spine. -/
def Long (r : Nat) (x : Pt) :=
  (r ≤ x 0 ∧ r ≤ x 1) ∨ (r ≤ x 0 ∧ r ≤ x 2) ∨ (r ≤ x 1 ∧ r ≤ x 2)

theorem fit (ha : Q c a) (hv : sz a ≤ v) (h : Long v x) : Emb a (two c x) := by
  obtain ⟨p,he,hs⟩ := Q_extend ha
  apply he.trans
  apply one_two
  unfold Long at h
  omega

def slot (c : Color) (r : Ray) (t : RT) := ∃ x, t = two c x ∧ hit r x

private theorem hit_order {l : Ray} (hx : hit l x) (hy : hit l y)
    (le : vol x ≤ vol y) : Dom x y := by
  obtain ⟨ne,h1,h2⟩ := hx
  have h := h1.trans hy.2.1.symm
  have k := h2.trans hy.2.2.symm
  unfold vol at le
  intro i
  by_cases hi : i = l.1.1
  · simp [hi,h]
  by_cases hj : i = l.2.1
  · simp [hj,k]
  have all : ∀ m, m = l.1.1 ∨ m = l.2.1 ∨ m = i := by
    exact fun m => (show ∀ a b c m : Axis, a ≠ b → c ≠ a → c ≠ b →
      m = a ∨ m = b ∨ m = c by decide) _ _ _ m ne hi hj
  have e (m : Axis) : m = i ∨ x m = y m := by
    rcases all m with eq|eq|eq
    · rw [eq]; exact .inr h
    · rw [eq]; exact .inr k
    · exact .inl eq
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rcases axes i with rfl|rfl|rfl <;> simp at e0 e1 e2 <;> omega

theorem slot_chain (c : Color) (l : Ray) : Chain (slot c l) := by
  rintro _ ⟨x,rfl,hx⟩ _ ⟨y,rfl,hy⟩ le
  rw [size_two,size_two] at le
  exact two_iff.mpr (hit_order hx hy (by omega))

def slots (c : Color) (r : Nat) :=
  let l := cuts (fun _ => 0) (fun _ => r)
  (pairs l l).map (slot c)

private theorem slots_len (c : Color) (r : Nat) :
    (slots c r).length = 9*r*r := by
  unfold slots
  simp only [List.length_map,pairs_len,cut_length (show Dom (fun _ => 0) (fun _ => r)
    from fun _ => Nat.zero_le _),vol]
  grind

private theorem short_slot (c : Color) (h : ¬ Long r x) :
    ∃ S ∈ slots c r, S (two c x) := by
  have pair : ∃ i j : Axis, i ≠ j ∧ x i < r ∧ x j < r := by
    unfold Long at h
    by_cases hx : x 0 < r
    · by_cases hy : x 1 < r
      · exact ⟨0,1,by decide,hx,hy⟩
      · exact ⟨0,2,by decide,hx,by omega⟩
    · exact ⟨1,2,by decide,by omega,by omega⟩
  obtain ⟨i,j,ne,hi,hj⟩ := pair
  have mem (k) (hk : x k < r) : (k,x k) ∈ cuts (fun _ => 0) (fun _ => r) :=
    cut_mem _ _ (Nat.zero_le _) hk
  exact ⟨_,List.mem_map.mpr ⟨_,pairs_mem (mem i hi) (mem j hj),rfl⟩,x,rfl,ne,rfl,rfl⟩

private def row (c : Color) (i : Nat) (t : RT) := ∃ j, t = one c (i,j)
private def col (c : Color) (j : Nat) (t : RT) := ∃ i, t = one c (i,j)
def lines (c : Color) (p : Pair) :=
  Line c :: ((List.range p.1).map (row c) ++ (List.range p.2).map (col c))

theorem lines_chain (c : Color) (p : Pair) : ∀ S ∈ lines c p, Chain S := by
  intro S hs
  simp only [lines,List.mem_cons,List.mem_append,List.mem_map] at hs
  rcases hs with rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    rw [size_line,size_line] at le
    exact line_iff.mpr (by omega)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    simp only [size_one] at le
    exact one_iff.mpr ⟨Nat.le_refl _,by dsimp; omega⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    simp only [size_one] at le
    exact one_iff.mpr ⟨by dsimp; omega,Nat.le_refl _⟩

theorem lines_cover {p : Pair} (h : Q c a) (no : ¬ Emb (one c p) a) :
    ∃ S ∈ lines c p, S a := by
  rcases h with ⟨q,rfl⟩|ha
  · have b : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := fun e => no (one_iff.mpr e)
    by_cases e : q.1 < p.1
    · exact ⟨row c q.1,List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,List.mem_range.mpr e,rfl⟩)),q.2,rfl⟩
    · exact ⟨col c q.2,List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩)),q.1,rfl⟩
  · exact ⟨Line c,List.mem_cons_self,ha⟩

theorem tail_count {l : List RT} (ha : Q c a) (h : Run sz Emb v (a::l))
    (hl : All (K c) l) (hs : ∀ x, two c x ∈ l → ¬ Long r x) :
    v+1+l.length ≤ (v+1)*2^(9*r*r+v+1) := by
  obtain ⟨ca,avoid,k⟩ := h.uncons
  obtain ⟨p,hp,bp⟩ := Q_extend ha
  let cs := slots c r ++ lines c p
  have valid (S) (hS : S ∈ cs) : Chain S := by
    rcases List.mem_append.mp hS with hS|hS
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hS; exact slot_chain _ _
    · exact lines_chain _ _ _ hS
  have covered (b) (hb : b ∈ l) : b ∈ ([] : List RT) ∨ ∃ S ∈ cs, S b := by
    right
    rcases hl _ hb with ⟨x,rfl⟩|hq
    · obtain ⟨S,hS,he⟩ := short_slot c (hs _ hb)
      exact ⟨_,List.mem_append_left _ hS,he⟩
    · obtain ⟨S,hS,he⟩ := lines_cover (p := p) hq (fun h => avoid _ hb (hp.trans h))
      exact ⟨_,List.mem_append_right _ hS,he⟩
  have len : cs.length ≤ 9*r*r+v+1 := by
    simp only [cs,List.length_append,slots_len,lines,List.length_cons,List.length_map,
      List.length_range]; omega
  have bound := chains_bound k cs valid [] covered
  rw [List.length_nil,Nat.add_zero,Nat.mul_comm] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (exp_mono len))

end Tree3.Comb
end

-- Tree3/Scale.lean
section

namespace Tree3.Comb
open Grid

theorem coarse_scale {v : Nat} (hv : 1 ≤ v) :
    (v+1)*2^(9*v*v+v+1) ≤ 2^(12*v*v) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show v+1 ≤ 2^v from Nat.lt_two_pow_self))
  rw [← Nat.pow_add]
  apply exp_mono
  have h : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

set_option maxRecDepth 4096 in
private theorem room {n : Nat} (hn : 32 ≤ n) : n+6+9*(2*n+10)*(2*n+10) < 2^n := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    rw [Nat.pow_succ,show 9*(2*n.succ+10)*(2*n.succ+10) =
      36*(n*n)+432*n+1296 by grind]
    rw [show 9*(2*n+10)*(2*n+10) = 36*(n*n)+360*n+900 by grind] at ih
    omega

theorem cutoff {v : Nat} (hv : 2^32 ≤ v) :
    ∃ r, 5 ≤ r ∧ r < v ∧ 12*v*v < 2^(r-3) ∧
      (v+1)*2^(9*r*r+v+1) < 2^(2*v-4) := by
  obtain ⟨n,hn,hmin⟩ := least_witness (fun n => v < 2^n) ⟨v,Nat.lt_two_pow_self⟩
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    have h32 : 32 ≤ n := by
      apply Nat.le_of_not_gt
      intro lt
      have := exp_mono lt
      omega
    have lo : 2^n ≤ v := Nat.le_of_not_gt fun h => Nat.not_succ_le_self n (hmin n h)
    let r := 2*n+10
    have hroom : n+6+9*r*r < 2^n := room h32
    have hr : 5 ≤ r := by unfold r; omega
    have hr' : r < v := by
      have hh : r ≤ 9*r*r := by
        have := Nat.mul_le_mul_right r (show 1 ≤ 9*r by omega)
        simpa using this
      omega
    refine ⟨r,hr,hr',?_,?_⟩
    · have h := Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.le_of_lt hn)
      rw [← Nat.pow_add] at h
      rw [show r-3 = (n+1+(n+1))+5 by unfold r; omega,
          Nat.pow_add _ _ 5,Nat.mul_assoc]
      have : 0 < 2^(n+1+(n+1)) := Nat.two_pow_pos _
      omega
    · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show v+1 ≤ 2^n.succ from hn))
      rw [← Nat.pow_add]
      apply Nat.lt_of_not_ge
      intro he
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
      omega

end Tree3.Comb
end

-- Tree3/Compete.lean
section

namespace Tree3.Comb
open Grid
variable {c : Color} {k J v r : Nat} {u : List RT} {y : Pt}

/-- The optimum dominates every competitor using only K from slot k. -/
def Dominates (c : Color) (k J : Nat) :=
  ∀ l, Run sz Emb k l → All (K c) l → k+l.length ≤ J

theorem gain (best : Dominates c k J) (hk : 3 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) : 2^(k+u.length) ≤ J := by
  obtain ⟨t,ht,qt,eq⟩ := Q_lower c (show 3 ≤ k+u.length by omega)
  have b := best (u++t) (h.append ht (fun _ hx _ hy => two_not_Q (hu _ hx) (qt _ hy)))
    (fun x hx => (List.mem_append.mp hx).imp (hu _) (qt _))
  rw [List.length_append,← Nat.add_assoc,eq] at b
  exact b

private theorem rectangle (h : Long r y) :
    ∃ f : Pair → Pt, (∀ p, vol (f p) = p.1+p.2) ∧
      (∀ p q, Dom (f p) (f q) → dom2 p q) ∧
      (∀ p x, vol x ≤ r → Dom x (f p) → Dom x y) := by
  have below {p : Pair} {x : Pt} (h : vol x ≤ r) (d : Dom x (pt p.1 (p.2,0)))
      (h0 : r ≤ y 0) (h1 : r ≤ y 1) : Dom x y := by
    have h2 : x 2 ≤ 0 := d 2
    unfold vol at h
    intro i; rcases axes i with rfl|rfl|rfl <;> omega
  rcases h with ⟨h0,h1⟩|⟨h0,h2⟩|⟨h1,h2⟩
  · exact ⟨fun p => pt p.1 (p.2,0),fun _ => rfl,fun _ _ d => ⟨d 0,d 1⟩,
      fun p _ hx d => below (p := p) hx d h0 h1⟩
  · refine ⟨fun p => pt p.1 (0,p.2),fun _ => rfl,fun _ _ d => ⟨d 0,d 2⟩,?_⟩
    intro p x hx d
    have h1 : x 1 ≤ 0 := d 1
    unfold vol at hx
    intro i; rcases axes i with rfl|rfl|rfl <;> omega
  · refine ⟨fun p => pt 0 p,by intro p; simp [pt_vol],fun _ _ d => ⟨d 1,d 2⟩,?_⟩
    intro p x hx d
    have h0 : x 0 ≤ 0 := d 0
    unfold vol at hx
    intro i; rcases axes i with rfl|rfl|rfl <;> omega

theorem rectangle_gain (best : Dominates c k J) (hk : 5 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) (hr : r ≤ k+u.length)
    (no : ∀ t ∈ u, ¬ Emb t (two c y)) (hy : Long r y) :
    2^(2^(r-3)) ≤ J := by
  let b := u.take (r-k)
  have hb : Run sz Emb k b := by
    have e : Run sz Emb k (b++u.drop (r-k)) := by rw [List.take_append_drop]; exact h
    exact e.split.1
  have bs : b ⊆ u := List.take_subset _ _
  have len : b.length = r-k := by
    unfold b; rw [List.length_take,Nat.min_eq_left (by omega)]
  have size (t) (ht : t ∈ b) : sz t ≤ r := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    have := (Run.iff_indices.mp hb).1 i hi
    omega
  obtain ⟨f,cost',ord,back⟩ := rectangle hy
  obtain ⟨l,hl,eq⟩ := lower2 (show 5 ≤ k+b.length by omega)
  let g := fun p => two c (f p)
  have hg : Run sz Emb (k+b.length) (l.map g) := hl.map g
    (by intro p _; unfold g; rw [size_two,cost',cost2]; omega)
    (fun _ _ _ _ he => ord _ _ (two_iff.mp he))
  have cross (t) (ht : t ∈ b) (s) (hs : s ∈ l.map g) : ¬ Emb t s := by
    obtain ⟨x,rfl⟩ := hu _ (bs ht)
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    have st := size _ ht
    rw [size_two] at st
    exact fun e => no _ (bs ht) (two_iff.mpr (back p x (by omega) (two_iff.mp e)))
  have all : All (Two c) (b++l.map g) := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hu _ (bs ht)
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht; exact ⟨_,rfl⟩
  apply Nat.le_trans _ (gain best (by omega) (hb.append hg cross) all)
  apply exp_mono
  have := exp_mono (show r-3 ≤ k+b.length-5+2 by omega)
  rw [List.length_append,List.length_map]; omega

/-- Trim a two-fork comb to any requested number of unary vertices. -/
private def shrink (y : Pt) (i : Nat) : Pt :=
  pt (min (y 0) i) (min (y 1) (i-y 0),i-y 0-y 1)

private theorem shrink_spec (y : Pt) (i : Nat) (h : i ≤ vol y) :
    Dom (shrink y i) y ∧ vol (shrink y i) = i := by
  unfold vol at h
  constructor
  · intro a
    rcases axes a with rfl|rfl|rfl
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _
    · change i-y 0-y 1 ≤ y 2; omega
  · simp only [shrink,pt_vol]; omega

theorem shrink_gain (best : Dominates c k J) (hk : 5 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) (hv : v = k+u.length)
    (no : ∀ t ∈ u, ¬ Emb t (two c y)) (hy : v < sz (two c y)) :
    2^(2*v-4) ≤ J := by
  rw [size_two] at hy
  let f := fun i => two c (shrink y i)
  have spec (i : Nat) (hi : i ≤ v-5) : sz (f i) = 5+i ∧ Emb (f i) (two c y) := by
    obtain ⟨hd,he⟩ := shrink_spec y i (by omega)
    exact ⟨by rw [show f i = two c (shrink y i) by rfl,size_two,he],two_iff.mpr hd⟩
  have bad (i j) (lt : j < i) (hi : i ≤ v-5) (e : Emb (f i) (f j)) : False := by
    have h' := (two_iff.mp e).vol_le
    rw [(shrink_spec y i (by omega)).2,(shrink_spec y j (by omega)).2] at h'
    omega
  obtain ⟨l,hl,eq,m⟩ := descent (w := sz) (r := Emb) (p := k+u.length) (v-5) f
    (fun i hi => by rw [(spec i hi).1]; omega) bad
  have cross (t) (ht : t ∈ u) (s) (hs : s ∈ l) : ¬ Emb t s := by
    obtain ⟨i,hi,rfl⟩ := m _ hs
    exact fun e => no t ht (e.trans (spec i hi).2)
  have all : All (Two c) (u++l) := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hu _ ht
    · obtain ⟨i,_,rfl⟩ := m _ ht; exact ⟨_,rfl⟩
  apply Nat.le_trans _ (gain best (by omega) (h.append hl cross) all)
  apply exp_mono
  rw [List.length_append]; omega

end Tree3.Comb
end

-- Tree3/Tail.lean
section
namespace Tree3.Comb
open Grid

variable {c : Color} {k J v : Nat} {u l : List RT} {a : RT}

theorem late_two_small (best : Dominates c k J) (hk : 2^32 ≤ k)
    (h : Run sz Emb k u) (hu : All (Two c) u) (hv : v = k+u.length)
    (ha : Q c a) (tail : Run sz Emb v (a::l)) (all : All (K c) l)
    (cross : ∀ x ∈ u, ∀ y ∈ l, ¬ Emb x y) (hj : J = v+1+l.length) :
    ∀ t ∈ a::l, Two c t → sz t ≤ v := by
  obtain ⟨r,hr,rv,high,low⟩ := cutoff (v := v) (by omega)
  have not_long (x : Pt) (hx : two c x ∈ l) : ¬ Long v x :=
    fun hl => tail.uncons.2.1 _ hx (fit ha tail.uncons.1 hl)
  have bound : J ≤ 2^(12*v*v) := by
    rw [hj]
    exact Nat.le_trans (tail_count ha tail all not_long) (coarse_scale (by omega))
  have sharp (x : Pt) (hx : two c x ∈ l) : ¬ Long r x := by
    intro hl
    have ge := rectangle_gain best (by omega) h hu (by omega : r ≤ k+u.length)
      (fun t ht => cross t ht _ hx) hl
    have bad := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans ge bound)
    omega
  have fin : J < 2^(2*v-4) := by
    rw [hj]; exact Nat.lt_of_le_of_lt (tail_count ha tail all sharp) low
  intro t ht ht'
  rcases List.mem_cons.mp ht with rfl|ht
  · exact tail.uncons.1
  obtain ⟨y,rfl⟩ := ht'
  exact Nat.le_of_not_gt fun hy => Nat.not_le_of_gt fin
    (shrink_gain best (by omega) h hu hv (fun t ht' => cross t ht' _ ht) hy)

/-- Exact optimum of the entire down-set of monochromatic combs with at
most two forks, allowing arbitrary interleaving of the three layers. -/
theorem K_exact (hk : 2^32 ≤ k) (h : Run sz Emb k l) (hl : All (K c) l)
    (best : Dominates c k (k+l.length)) :
    k+l.length = 2^(tower (k-3)+2) := by
  obtain ⟨s,hs,ks,eq⟩ := K_lower c (show 5 ≤ k by omega)
  have lower := best s hs ks
  rw [eq] at lower
  apply Nat.le_antisymm _ lower
  by_cases tw : All (Two c) l
  · exact Nat.le_trans (two_upper (by omega) h tw) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨u,a,t,rfl,hu,ha⟩ := first_other (P := Two c) (Q := Q c) hl tw
  obtain ⟨run,tail,cross⟩ := h.split
  let v := k+u.length
  have small := late_two_small best hk run hu (v := v) rfl ha tail
    (fun _ hy => hl _ (List.mem_append_right u (List.mem_cons_of_mem a hy)))
    (fun x hx y hy => cross x hx y (List.mem_cons_of_mem a hy))
    (by unfold v; rw [List.length_append,List.length_cons]; omega)
  let A := fun y => Two c y ∧ y ∈ a::t
  have cover (y) (hy : y ∈ a::t) : A y ∨ Q c y :=
    (show Two c y ∨ Q c y from hl _ (List.mem_append_right _ hy)).imp_left (fun h => ⟨h,hy⟩)
  obtain ⟨b,d,e,hb,hd,ob,qd⟩ := tail.partition cover (fun y hy h => small y hy h.1)
  have b1 := two_upper (show 5 ≤ k by omega)
    (run.append hb (fun x hx y hy => cross x hx y (ob _ hy).2))
    (c := c) (fun x hx => (List.mem_append.mp hx).elim (hu x) (fun hy => (ob _ hy).1))
  rw [List.length_append] at b1
  have b2 := Q_upper (by omega) hd qd
  rw [List.length_append,← e,show k+(u.length+(b.length+d.length)) =
    k+u.length+b.length+d.length by omega]
  exact Nat.le_trans b2 (exp_mono (by omega))

theorem K_shape (hk : 2^32 ≤ k) (h : Run sz Emb k l) (hl : All (K c) l)
    (best : Dominates c k (k+l.length)) :
    ∃ m, 110 ≤ m ∧ k+l.length = 4*tower m := by
  refine ⟨k-3+1,by omega,?_⟩
  rw [K_exact hk h hl best,tower,Nat.pow_add,Nat.mul_comm]

end Tree3.Comb
end

-- Tree3/Decimal.lean
section

namespace Tree3

def M : Nat := 10 ^ 100
def C : Nat :=
  7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943
def R : Nat :=
  4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948736

/-- Binary exponentiation. The fuel is an upper bound on the bit length. -/
def powRem : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k+1, a, e, m =>
    let b := powRem k (a*a % m) (e/2) m
    if e % 2 = 0 then b else (a*b) % m

theorem powRem_spec (k a e m : Nat) (h : e < 2^k) : powRem k a e m = a^e % m := by
  induction k generalizing a e with
  | zero =>
    rw [Nat.pow_zero] at h
    simp [show e = 0 by omega, powRem]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [powRem, ih _ _ (by omega), ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
    split
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mul_mod_mod, ← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : powRem 332 2 R M = R := by decide +kernel

set_option exponentiation.threshold 400 in
theorem fixed : 2^R % M = R := (powRem_spec 332 2 R M (by decide)).symm.trans certificate

theorem certificate_bounds : 100 ≤ R ∧ R < M ∧ 2^100 ∣ R ∧
    4*R = M+C+1 ∧ C < M := by decide +kernel

private theorem lift5 (p k c : Nat) (h : p = k*5) :
    (1+p*c)^5 = 1 + (p*5)*(c + 2*p*c^2 + 2*p^2*c^3 + p^3*c^4 + k*p^3*c^5) := by
  subst p
  grind

theorem period (j : Nat) : ∃ c, 2^(4*5^j) = 1 + 5^(j+1) * c := by
  induction j with
  | zero => exact ⟨3, rfl⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    rw [Nat.pow_succ 5 j, ← Nat.mul_assoc, Nat.pow_mul, hc, Nat.pow_succ 5 (j+1)]
    exact ⟨_, lift5 _ (5^j) c (Nat.pow_succ _ _)⟩

private theorem add_period (j d k x : Nat) (hx : d ∣ 2^x) :
    2^(x + k*(4*5^j)) % (d*5^(j+1)) = 2^x % (d*5^(j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := period j
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.pow_add, hc, Nat.mul_add, Nat.mul_one]
    have hh : d ∣ 2^(x+k*(4*5^j)) := by
      rw [Nat.pow_add]
      exact Nat.dvd_mul_right_of_dvd hx _
    obtain ⟨b,hb⟩ := hh
    rw [hb, show d*b*(5^(j+1)*c) = d*5^(j+1)*(b*c) by ac_rfl,
        Nat.add_mul_mod_self_left, ← hb]
    exact ih

/-- The prefactor d can be changed at the last step, avoiding a CRT lemma. -/
theorem lift_mod {j d x y : Nat} (h : x % (4*5^j) = y % (4*5^j))
    (hx : d ∣ 2^x) (hy : d ∣ 2^y) :
    2^x % (d*5^(j+1)) = 2^y % (d*5^(j+1)) := by
  obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp h
  rw [← add_period j d a x hx, e, add_period j d b y hy]

private theorem reduce_fixed {m : Nat} (h : m ∣ M) : 2^R % m = R % m := by
  rw [← Nat.mod_mod_of_dvd (2^R) h, fixed]

private theorem four_dvd {n : Nat} (h : 2 ≤ n) : 4 ∣ 2^n := Nat.pow_dvd_pow 2 h

private theorem approx (j : Nat) (hj : j ≤ 100) (l : Nat) (hl : j+4 ≤ l) :
    tower l % (4*5^j) = R % (4*5^j) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | zero => omega
    | succ n =>
      have ht := tower_gt n
      rw [tower, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_zero_of_dvd (four_dvd (by omega))]
      rfl
  | succ j ih =>
    cases l with
    | zero => omega
    | succ n =>
      have ht := tower_gt n
      have hd : 4*5^(j+1) ∣ M := by
        unfold M
        rw [show 10 = 2*5 by decide, Nat.mul_pow]
        exact Nat.mul_dvd_mul (four_dvd (by decide)) (Nat.pow_dvd_pow _ hj)
      rw [tower]
      exact (lift_mod (ih (by omega) n (by omega)) (four_dvd (by omega))
        (four_dvd (by decide))).trans (reduce_fixed hd)

theorem tower_stable (l : Nat) (hl : 110 ≤ l) : tower l % M = R := by
  cases l with
  | zero => omega
  | succ n =>
    have ht := tower_gt n
    have h := lift_mod (approx 99 (by decide) n (by omega))
      (Nat.pow_dvd_pow 2 (show 100 ≤ tower n by omega))
      (Nat.pow_dvd_pow 2 (show 100 ≤ R by decide))
    have hm : 2^100 * 5^(99+1) = M := by decide
    rw [hm] at h
    exact h.trans fixed

theorem decimal {N m : Nat} (hm : 110 ≤ m) (hs : N+1 = 4*tower m) :
    N % (10^100) = C := by
  have h : (N+1) % M = (M+C+1) % M := by
    rw [hs, ← certificate_bounds.2.2.2.1, Nat.mul_mod 4 (tower m),
        tower_stable m hm, Nat.mul_mod 4 R, Nat.mod_eq_of_lt certificate_bounds.2.1]
  obtain ⟨u,v,h'⟩ := Nat.mod_eq_mod_iff.mp h
  change N % M = C
  calc
    _ = C % M := Nat.mod_eq_mod_iff.mpr ⟨u,v+1,by rw [Nat.succ_mul]; omega⟩
    _ = C := Nat.mod_eq_of_lt certificate_bounds.2.2.2.2

end Tree3
end

-- Tree3/Global.lean
section

namespace Tree3
open Comb

theorem reach_iff {n : Nat} : Reach n ↔ ∃ l, Run sz Emb 1 l ∧ l.length = n := by
  constructor
  · rintro ⟨x,c,b⟩
    refine ⟨List.ofFn (fun i : Fin n => x i.val),Run.iff_indices.mpr ⟨?_,?_⟩,List.length_ofFn⟩
    · intro i hi
      rw [List.getElem_ofFn]
      exact c i (by simpa using hi)
    · rw [List.pairwise_iff_getElem]
      intro i j _ hj lt
      rw [List.getElem_ofFn,List.getElem_ofFn]
      exact b i j lt (by simpa using hj)
  · rintro ⟨l,h,rfl⟩
    let x := fun i : Nat => l[i]?.getD (RT.node 0 [])
    have f (i) (hi : i < l.length) : x i = l[i] := by simp [x,hi]
    refine ⟨x,?_,?_⟩
    · intro i hi
      rw [f i hi]; exact (Run.iff_indices.mp h).1 i hi
    · intro i j hij hj
      have hi := Nat.lt_trans hij hj
      rw [f i hi,f j hj]
      exact List.pairwise_iff_getElem.mp h.pairwise i j hi hj hij

/-- An outside tree cannot occur as a subshape of any allowed tail tree.
This formulation is invariant under permutations of child slots. -/
def Outside (c : Color) (x : RT) := ∀ y, K c y → ¬ Emb x y

def ShapeGoal := ∀ N, IsTREE3 N → ∃ m, 110 ≤ m ∧ N+1 = 4*tower m

def FinalGoal := ∃ N, IsTREE3 N ∧ N % (10^100) = C

/-- Structural condition before stable partition, with positions starting at 1.
No optimality, tower identity or arithmetic is built into this condition. -/
def Frontier (N : Nat) : Prop :=
  ∃ (c : Color) (u l : List RT), Run sz Emb 1 (u++l) ∧ (u++l).length = N ∧
    2^32 ≤ 1+u.length ∧ All (Outside c) u ∧
    (∀ y ∈ l, K c y ∨ (Outside c y ∧ sz y ≤ 1+u.length))

def FrontierGoal := ∀ N, IsTREE3 N → Frontier N

theorem IsTREE3.bound {N : Nat} (hn : IsTREE3 N) {l : List RT} (h : Run sz Emb 1 l) :
    l.length ≤ N := hn.2 _ (reach_iff.mpr ⟨_,h,rfl⟩)

theorem IsTREE3.compete {N : Nat} {c : Color} {u : List RT}
    (hn : IsTREE3 N) (h : Run sz Emb 1 u) (ho : All (Outside c) u) :
    Dominates c (1+u.length) (N+1) := by
  intro l hl kl
  have b := hn.bound (h.append hl (fun _ hx _ hy => ho _ hx _ (kl _ hy)))
  rw [List.length_append] at b
  omega

theorem shape_of_frontier {N : Nat} (hn : IsTREE3 N) (h : Frontier N) :
    ∃ m, 110 ≤ m ∧ N+1 = 4*tower m := by
  obtain ⟨c,u,l,run,eq,hk,hu,cases'⟩ := h
  obtain ⟨ru,rl,cross⟩ := run.split
  let P := fun t => Outside c t ∧ sz t ≤ 1+u.length ∧ t ∈ l
  have cov (y) (hy : y ∈ l) : P y ∨ K c y := by
    rcases cases' _ hy with h | ⟨ho,hb⟩
    · exact .inr h
    · exact .inl ⟨ho,hb,hy⟩
  obtain ⟨v,t,len,rv,rt,pv,kt⟩ := rl.partition cov (fun _ _ e => e.2.1)
  have newrun := ru.append rv (fun x hx y hy => cross x hx y (pv _ hy).2.2)
  have newout : All (Outside c) (u++v) := fun x hx =>
    (List.mem_append.mp hx).elim (hu _) (fun hv => (pv _ hv).1)
  have best := hn.compete newrun newout
  rw [List.length_append] at eq
  rw [List.length_append,← Nat.add_assoc] at best
  have total : 1+u.length+v.length+t.length = N+1 := by omega
  rw [← total] at best ⊢
  exact K_shape (by omega) rt kt best

theorem shape_of_frontierGoal (h : FrontierGoal) : ShapeGoal :=
  fun N hn => shape_of_frontier hn (h N hn)

theorem digits_of_frontier (h : Frontier TREE3) : TREE3 % (10^100) = C := by
  obtain ⟨_,hm,he⟩ := shape_of_frontier tree3_spec h
  exact decimal hm he

theorem final_of_shape (h : ShapeGoal) : FinalGoal := by
  obtain ⟨_,hm,he⟩ := h TREE3 tree3_spec
  exact ⟨TREE3,tree3_spec,decimal hm he⟩

theorem final_of_frontierGoal (h : FrontierGoal) : FinalGoal :=
  final_of_shape (shape_of_frontierGoal h)

end Tree3
end

-- Tree3/Size.lean
section

namespace Tree3

private theorem fin_sum {α : Type} (w : α → Nat) (l : List α) :
    ((List.finRange l.length).map (fun i => w (l.get i))).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show List.finRange (a::l).length = 0 :: (List.finRange l.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,
      List.map_cons,List.sum_cons,List.sum_cons]
    exact congrArg (w a + ·) ih

private theorem injection_sum {α β : Type} {w : β → Nat} {g : α → Nat}
    {l : List β} {t : List α} (f : Fin l.length → α)
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ t)
    (le : ∀ i, w (l.get i) ≤ g (f i)) :
    (l.map w).sum ≤ (t.map g).sum := by
  induction l generalizing t with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem 0)
    have hm (i : Fin l.length) : f i.succ ∈ a++b := by
      have ne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (inj h)
      simpa [ne] using mem i.succ
    have tail := ih (fun i => f i.succ) (fun _ _ h => Fin.succ_inj.mp (inj h)) hm
      (fun i => le i.succ)
    have first : w x ≤ g (f 0) := le 0
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem slot_sum {α β : Type} {w : α → Nat} {v : β → Nat} {l : List α} {t : List β}
    (f : Fin l.length → Fin t.length) (inj : Function.Injective f)
    (le : ∀ i, w (l.get i) ≤ v (t.get (f i))) :
    (l.map w).sum ≤ (t.map v).sum := by
  rw [← fin_sum v t]
  exact injection_sum f inj (fun i => List.mem_finRange _) le

theorem slot_length {α β : Type} {l : List α} {t : List β}
    (f : Fin l.length → Fin t.length) (inj : Function.Injective f) :
    l.length ≤ t.length := by
  have h := slot_sum (l := l) (t := t) (w := fun _ => 1) (v := fun _ => 1)
    f inj (fun _ => Nat.le_refl _)
  have e {γ : Type} (l : List γ) : (l.map (fun _ => 1)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih,Nat.add_comm]
  rw [e,e] at h; exact h

theorem forest_sum (l : List RT) : forestSize l = (l.map sz).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [forestSize,ih,List.map_cons,List.sum_cons]

theorem Emb.size_le {a b : RT} (h : Emb a b) : sz a ≤ sz b := by
  induction h with
  | down hy _ ih => exact Nat.le_trans ih (Nat.le_of_lt (child_lt hy))
  | @root c l m f inj _ ih =>
    rw [sz,sz,forest_sum,forest_sum]
    exact Nat.succ_le_succ (slot_sum f inj ih)

theorem root_emb {c : Color} {l m : List RT} (h : Matches Emb l m) :
    Emb (.node c l) (.node c m) := Emb.node_iff.mpr (.inr ⟨rfl,h⟩)

theorem swap_emb (c : Color) (x y : RT) : Emb (.node c [x,y]) (.node c [y,x]) := by
  let rev : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have inj : Function.Injective rev :=
    by intro i j; exact (show ∀ i j : Fin 2, rev i = rev j → i = j by unfold rev; decide) i j
  refine .root rev inj ?_
  intro i
  have hi : i = 0 ∨ i = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
  rcases hi with rfl|rfl
  · exact Emb.refl x
  · exact Emb.refl y
end Tree3
end

-- Tree3/Closed.lean
section

namespace Tree3.Comb
open RT
/-- A comb in an arbitrary order of child slots. -/
inductive Fig (c : Color) : Nat → RT → Prop where
  | tip {d} : Fig c d (leaf c)
  | stem {d t} (h : Fig c d t) : Fig c d (up c t)
  | left {d t} (h : Fig c d t) : Fig c (d+1) (fork c t)
  | right {d t} (h : Fig c d t) : Fig c (d+1) (node c [t,leaf c])

variable {c : Color} {d : Nat} {a b : RT}

theorem Fig.more (h : Fig c d a) : Fig c (d+1) a := by
  induction h with
  | tip => exact .tip
  | stem _ ih => exact .stem ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Fig.wrapped (i : Nat) (h : Fig c d a) : Fig c d (wrap c i a) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .stem ih

theorem line_fig (c : Color) (i : Nat) (d : Nat) : Fig c d (line c i) :=
  Fig.wrapped _ .tip
theorem one_fig (c : Color) (p : Grid.Pair) (d : Nat) : Fig c (d+1) (one c p) :=
  Fig.wrapped _ (.left (line_fig _ _ _))
theorem K_fig (h : K c a) : Fig c 2 a := by
  rcases h with ⟨x,rfl⟩|⟨p,rfl⟩|⟨i,rfl⟩
  · exact Fig.wrapped _ (.left (one_fig _ _ _))
  · exact one_fig _ _ _
  · exact line_fig _ _ _

theorem emb_leaf (h : Emb a (leaf c)) : a = leaf c := by
  cases a with
  | node e l =>
    rcases Emb.node_iff.mp h with ⟨_,ht,_⟩|⟨rfl,f,inj,_⟩
    · simp at ht
    · have hlen := slot_length f inj
      have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      rw [he]; rfl

private theorem fork_down {t : RT}
    (ih : ∀ {x}, Emb x t → Fig c d x) (h : Emb a (fork c t)) : Fig c (d+1) a := by
  cases a with
  | node e l =>
    rcases Emb.node_iff.mp h with ⟨x,hx,he⟩|⟨rfl,f,inj,sub⟩
    · simp at hx
      rcases hx with rfl|rfl
      · rw [emb_leaf he]; exact .tip
      · exact (ih he).more
    · have len := slot_length f inj
      have cases2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      match l with
      | [] => exact .tip
      | [x] =>
        have he := sub 0
        rcases cases2 (f 0) with h0|h1
        · rw [h0] at he
          have ex : x = leaf _ := emb_leaf he
          rw [ex]; exact .stem .tip
        · rw [h1] at he; exact .stem (ih he).more
      | [x,y] =>
        have hx := sub 0
        have hy := sub 1
        have ne : f 0 ≠ f 1 := fun e => absurd (inj e) (show (0 : Fin 2) ≠ 1 by decide)
        rcases cases2 (f 0) with h0|h0 <;> rcases cases2 (f 1) with h1|h1
        · exact False.elim (ne (h0.trans h1.symm))
        · rw [h0] at hx; rw [h1] at hy
          have ex : x = leaf _ := emb_leaf hx
          rw [ex]; exact .left (ih hy)
        · rw [h0] at hx; rw [h1] at hy
          have ey : y = leaf _ := emb_leaf hy
          rw [ey]; exact .right (ih hx)
        · exact False.elim (ne (h0.trans h1.symm))
      | _::_::_::_ => simp at len

theorem Fig.down (hb : Fig c d b) (h : Emb a b) : Fig c d a := by
  induction hb generalizing a with
  | tip => rw [emb_leaf h]; exact .tip
  | @stem d t _ ih =>
    cases a with
    | node e l =>
      rcases Emb.node_iff.mp h with ⟨x,hx,he⟩|⟨rfl,f,inj,sub⟩
      · rw [List.mem_singleton] at hx; subst x; exact ih he
      · have len := slot_length f inj
        match l with
        | [] => exact .tip
        | [x] =>
          have he := sub 0
          rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at he
          exact .stem (ih he)
        | _::_::_ => simp at len
  | left _ ih => exact fork_down (fun he => ih he) h
  | right _ ih => exact fork_down (fun he => ih he) (h.trans (swap_emb _ _ _))

/-- Return to the chosen orientation without changing size or comparisons. -/
def Canon (c : Color) (d : Nat) (t : RT) :=
  match d with
  | 0 => Line c t
  | 1 => Q c t
  | _+2 => K c t

private theorem tip_canon (c : Color) (d : Nat) : Canon c d (leaf c) := by
  match d with
  | 0 => exact ⟨0,rfl⟩
  | 1 => exact Or.inr ⟨0,rfl⟩
  | _+2 => exact Or.inr (Or.inr ⟨0,rfl⟩)

private theorem up_canon (h : Canon c d a) : Canon c d (up c a) := by
  have l : Line c a → Line c (up c a) := by rintro ⟨i,rfl⟩; exact ⟨i+1,rfl⟩
  have o : One c a → One c (up c a) := by rintro ⟨p,rfl⟩; exact ⟨(p.1+1,p.2),rfl⟩
  have t : Two c a → Two c (up c a) := by
    rintro ⟨x,rfl⟩; exact ⟨Grid.pt (x 0+1) (x 1,x 2),rfl⟩
  match d with
  | 0 => exact l h
  | 1 => exact Or.imp o l h
  | _+2 => exact Or.imp t (Or.imp o l) h

private theorem fork_canon (hd : d < 2) (h : Canon c d a) : Canon c (d+1) (fork c a) := by
  match d with
  | 0 =>
    obtain ⟨i,rfl⟩ := (show Line c a from h)
    exact Or.inl ⟨(0,i),rfl⟩
  | 1 =>
    rcases (show Q c a from h) with ⟨p,rfl⟩|⟨i,rfl⟩
    · exact Or.inl ⟨Grid.pt 0 p,rfl⟩
    · exact Or.inr (Or.inl ⟨(0,i),rfl⟩)
  | _+2 => omega

theorem Fig.normalize (h : Fig c d a) (hd : d ≤ 2) :
    ∃ b, Canon c d b ∧ Emb a b ∧ Emb b a := by
  induction h with
  | tip => exact ⟨_,tip_canon _ _,.refl _,.refl _⟩
  | stem _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih hd
    exact ⟨_,up_canon hb,up_iff.mpr ab,up_iff.mpr ba⟩
  | left _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih (by omega)
    exact ⟨_,fork_canon hd hb,fork_mono ab,fork_mono ba⟩
  | right _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih (by omega)
    exact ⟨_,fork_canon hd hb,(swap_emb _ _ _).trans (fork_mono ab),
      (fork_mono ba).trans (swap_emb _ _ _)⟩

theorem outside_iff : Outside c a ↔ ¬ Fig c 2 a := by
  constructor
  · intro no h
    obtain ⟨_,hb,he,_⟩ := h.normalize (by decide)
    exact no _ hb he
  · exact fun no _ k e => no ((K_fig k).down e)

end Tree3.Comb
end

-- Tree3/Prune.lean
section
namespace Tree3
open RT

theorem drop_one {t : RT} (ht : 1 < sz t) :
    ∃ y, Emb y t ∧ sz y+1 = sz t := by
  cases t with
  | node c l =>
    cases l with
    | nil => simp [sz,forestSize] at ht
    | cons x l =>
      by_cases sm : sz x = 1
      · exact ⟨node c l,root_emb (Matches.skip _ (Matches.refl Emb.refl _)),
          by rw [sz,sz,forestSize,sm]; omega⟩
      · obtain ⟨y,h,e⟩ := drop_one (t := x) (by have := sz_pos x; omega)
        exact ⟨node c (y::l),root_emb (Matches.cons h (Matches.refl Emb.refl _)),
          by rw [sz,sz,forestSize,forestSize]; omega⟩
termination_by sz t
decreasing_by
  subst_vars
  simp only [sz,forestSize]
  omega

private theorem drop_forest {d : Nat} {l : List RT} (hd : d ≤ l.length)
    (h : d < forestSize l) :
    ∃ m, d ≤ m.length ∧ Matches Emb m l ∧ forestSize m+1 = forestSize l := by
  induction l generalizing d with
  | nil => simp [forestSize] at h
  | cons x l ih =>
    rw [List.length_cons] at hd
    rw [forestSize] at h ⊢
    by_cases sm : sz x = 1
    · by_cases le : d ≤ l.length
      · exact ⟨l,le,Matches.skip _ (Matches.refl Emb.refl _),by omega⟩
      · obtain ⟨m,hm,he,eq⟩ := ih (d := d-1) (by omega) (by omega)
        exact ⟨x::m,by rw [List.length_cons]; omega,Matches.cons (.refl _) he,
          by rw [forestSize]; omega⟩
    · obtain ⟨y,hy,eq⟩ := drop_one (t := x) (by have := sz_pos x; omega)
      exact ⟨y::l,hd,Matches.cons hy (Matches.refl Emb.refl _),by rw [forestSize]; omega⟩

namespace Comb
variable {c e : Color} {d : Nat} {a b : RT}

private theorem binary_size (e : Color) (a b : RT) : sz (node e [a,b]) = sz a + sz b + 1 := by
  simp only [sz,forestSize,Nat.add_zero]

private theorem fig_color (h : Fig c d (node e l)) : c = e := by cases h <;> rfl

private theorem fig_degree (h : Fig c d (node e l)) : l.length ≤ 2 := by
  cases h <;> simp

private theorem pair_right (h : Fig c d (node e [a,b])) (ha : 1 < sz a) :
    b = leaf c ∧ 0 < d ∧ Fig c (d-1) a := by
  cases h with
  | left h => simp [leaf,sz,forestSize] at ha
  | right h => exact ⟨rfl,by omega,h⟩

private def AllDrops (c : Color) (d : Nat) (x : RT) :=
  ∀ y, Emb y x → sz y+1 = sz x → Fig c d y

private theorem force_pair
    (ih : ∀ j, j < d → ∀ x, 2*j+3 < sz x → AllDrops c j x → Fig c j x)
    (h : 2*d+3 < sz (node e [a,b])) (le : sz b ≤ sz a)
    (good : AllDrops c d (node e [a,b])) : Fig c d (node e [a,b]) := by
  rw [binary_size] at h
  obtain ⟨t,ht,st⟩ := drop_one (t := a) (by omega)
  have gt := good (node e [t,b]) (root_emb (Matches.cons ht (Matches.refl Emb.refl _)))
    (by rw [binary_size,binary_size]; omega)
  have ec := fig_color gt
  subst e
  cases d with
  | zero => cases gt
  | succ d =>
    have large : 1 < sz t := by omega
    obtain ⟨rfl,_,_⟩ := pair_right gt large
    have sb : sz (leaf c) = 1 := rfl
    refine .right (ih d (by omega) a (by omega) ?_)
    intro y he sy
    have gy := good (node c [y,leaf c]) (root_emb (Matches.cons he (Matches.refl Emb.refl _)))
      (by rw [binary_size,binary_size]; omega)
    exact (pair_right gy (by omega)).2.2

/-- A minimal obstruction to a comb with d forks has at most 2*d+3 vertices. -/
private theorem force (c : Color) (d : Nat) (x : RT) (h : 2*d+3 < sz x)
    (good : AllDrops c d x) : Fig c d x := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    cases x with
    | node e l =>
      match l with
      | [] => simp [sz,forestSize] at h
      | [a] =>
        have es : sz (node e [a]) = sz a+1 := by rw [sz,forestSize,forestSize,Nat.add_zero]
        have ga := good a (sub_up _ _) es.symm
        obtain ⟨t,ht,st⟩ := drop_one (t := a) (by omega)
        have gt := good (node e [t]) (up_iff.mpr ht)
          (by rw [es,sz,forestSize,forestSize]; omega)
        rw [← fig_color gt]
        exact .stem ga
      | [a,b] =>
        rcases Nat.le_total (sz b) (sz a) with le|le
        · exact force_pair ih h le good
        · have eq : sz (node e [b,a]) = sz (node e [a,b]) :=
            by rw [binary_size,binary_size,Nat.add_comm (sz b)]
          have gb : AllDrops c d (node e [b,a]) :=
            fun _ he hs => good _ (he.trans (swap_emb _ _ _)) (hs.trans eq)
          exact (force_pair ih (by omega) le gb).down (swap_emb _ _ _)
      | a::b::t::ts =>
        rw [sz] at h
        cases d with
        | zero =>
          obtain ⟨m,hm,emb,eq⟩ := drop_forest (l := a::b::t::ts) (d := 2)
            (by simp) (by omega)
          have small := good (node e m) (root_emb emb) (by rw [sz,sz,eq])
          cases small <;> simp at hm
        | succ d =>
          obtain ⟨m,hm,emb,eq⟩ := drop_forest (l := a::b::t::ts) (d := 3)
            (by simp) (by omega)
          have bound := fig_degree (good (node e m) (root_emb emb) (by rw [sz,sz,eq]))
          omega

theorem outside_drop (h : Outside c a) (hs : 7 < sz a) :
    ∃ b, Outside c b ∧ Emb b a ∧ sz b+1 = sz a := by
  apply Classical.byContradiction
  intro no
  apply outside_iff.mp h
  apply force c 2 a hs
  intro y he sy
  apply Classical.byContradiction
  exact fun bad => no ⟨y,outside_iff.mpr bad,he,sy⟩

theorem outside_trim {a : RT} (h : Outside c a) {n : Nat} (hn : 7 ≤ n) (hs : n ≤ sz a) :
    ∃ b, Outside c b ∧ Emb b a ∧ sz b = n := by
  by_cases e : n = sz a
  · exact ⟨a,h,.refl _,e.symm⟩
  obtain ⟨y,hy,he,sy⟩ := outside_drop h (by omega)
  obtain ⟨b,hb,be,bs⟩ := outside_trim hy hn (by omega)
  exact ⟨b,hb,be.trans he,bs⟩
termination_by sz a
decreasing_by omega

/-- A late outside tree larger than i forces a long alternative prefix. -/
theorem outside_gain {N : Nat} {u : List RT} (hn : IsTREE3 N) (hu : Run sz Emb 1 u)
    (ou : All (Outside c) u) {i : Nat} (hi : i = 1+u.length) (big : 7 ≤ i)
    (ha : Outside c a) (hs : i < sz a) (no : ∀ y ∈ u, ¬ Emb y a) :
    tower (2*i-9)+2 ≤ N+1 := by
  have pick (j : Nat) : ∃ b, Outside c b ∧ Emb b a ∧ sz b = 7+min j (i-7) :=
    outside_trim ha (by omega) (by omega)
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  have cost (j) (_ : j ≤ i-7) : sz (f j) ≤ 1+u.length := by rw [(hf j).2.2]; omega
  have bad (j k) (lt : k < j) (hj : j ≤ i-7) (e : Emb (f j) (f k)) : False := by
    have := e.size_le
    rw [(hf j).2.2,(hf k).2.2] at this
    omega
  obtain ⟨v,hv,ev,mv⟩ := Grid.descent (r := Emb) (w := sz) (i-7) f cost bad
  have both : Run sz Emb 1 (u++v) := hu.append hv (by
    intro x hx y hy e
    obtain ⟨j,_,rfl⟩ := mv _ hy
    exact no _ hx (e.trans (hf j).2.1))
  have out : All (Outside c) (u++v) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ou _ hx
    · obtain ⟨j,_,rfl⟩ := mv _ hx
      exact (hf j).1
  have len : 1+(u++v).length = 2*i-6 := by rw [List.length_append]; omega
  obtain ⟨t,ht,tt,et⟩ := two_lower c (show 5 ≤ 1+(u++v).length by omega)
  have comp := hn.compete both out t ht (fun x hx => .inl (tt x hx))
  rw [et,len,show 2*i-6-3 = 2*i-9 by omega] at comp
  exact comp

end Comb
end Tree3
end

-- Tree3/Records.lean
section

namespace Tree3.Records
open Grid
abbrev Class := RT → Prop
def Hits (cs : List Class) (t : RT) := ∃ C ∈ cs, C t
def Chains (cs : List Class) := ∀ C ∈ cs, Chain C

/-- A two-dimensional record splits into at most 2|x| chains upon its
first use at x. This formulation also allows one- and zero-dimensional records. -/
def Plane (P : Class) :=
  ∀ x, P x → ∃ cs, Chains cs ∧ cs.length ≤ 2*sz x ∧
    ∀ y, P y → ¬ Emb x y → Hits cs y
def Planes (ps : List Class) := ∀ P ∈ ps, Plane P

def scale (q b : Nat) := 2*q+4*b+4

variable {p q b : Nat} {cs ps : List Class} {l : List RT}

private theorem next_scale {s j : Nat} (hp : 1 ≤ p) (hs : s ≤ q+2*b*p)
    (hj : j ≤ 2^s*p) :
    scale q b*(j+2) ≤ 2^(scale q b*(p+1)) := by
  let A := scale q b
  have ha : 4 ≤ A := by unfold A scale; omega
  have h1 : j+2 ≤ 4*(2^s*2^p) := by
    have h := Nat.mul_le_mul_left (2^s) (show p+1 ≤ 2^p from Nat.lt_two_pow_self)
    rw [Nat.mul_add,Nat.mul_one] at h
    have := Nat.two_pow_pos s
    omega
  have h2 : 4*A ≤ 2^(A+1) := by
    rw [Nat.pow_succ]
    have := twice_le_exp A; omega
  change A*(j+2) ≤ 2^(A*(p+1))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h1)
  rw [← Nat.mul_assoc,Nat.mul_comm A 4]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h2)
  rw [← Nat.pow_add,← Nat.pow_add]
  apply exp_mono
  have hq : q ≤ q*p := by simpa using Nat.mul_le_mul_left q hp
  rw [Nat.mul_add  A,Nat.mul_one]
  unfold A scale
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 q,Nat.mul_assoc 4 b]
  rw [Nat.mul_assoc 2 b] at hs
  omega

private theorem until_plane (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hl : ∀ y ∈ l, Hits cs y) (hs : cs.length ≤ q+2*b*p) :
    scale q b * (p+l.length+2) ≤ 2^(scale q b*(p+1)) := by
  apply next_scale hp hs
  exact chains_bound run cs hc [] (fun y hy => .inr (hl y hy))

private theorem remove_plane {P : Class} (h : P ∈ ps) :
    ∃ ps' : List Class, ps.length = ps'.length+1 ∧
      ps' ⊆ ps ∧ ∀ y, Hits ps y → P y ∨ Hits ps' y := by
  obtain ⟨a,t,rfl⟩ := List.append_of_mem h
  refine ⟨a++t,by simp [Nat.add_assoc],?_,?_⟩
  · intro C hC
    rcases List.mem_append.mp hC with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · rintro y ⟨C,hC,hy⟩
    simp only [List.mem_append,List.mem_cons] at hC
    rcases hC with h|rfl|h
    · exact .inr ⟨_,List.mem_append_left _ h,hy⟩
    · exact .inl hy
    · exact .inr ⟨_,List.mem_append_right _ h,hy⟩

theorem hits_join {a b : List Class} {x : RT} : Hits (a++b) x ↔ Hits a x ∨ Hits b x := by
  constructor
  · rintro ⟨c,hc,h⟩
    rcases List.mem_append.mp hc with m|m
    · exact .inl ⟨_,m,h⟩
    · exact .inr ⟨_,m,h⟩
  · rintro (⟨_,m,h⟩|⟨_,m,h⟩)
    · exact ⟨_,List.mem_append_left _ m,h⟩
    · exact ⟨_,List.mem_append_right _ m,h⟩

theorem chains_join {a b : List Class} (ha : Chains a) (hb : Chains b) : Chains (a++b) :=
  fun C hC => (List.mem_append.mp hC).elim (ha C) (hb C)

theorem interleave_aux {p : Nat} {l : List RT} {cs ps : List Class} (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hb : Planes ps)
    (hl : ∀ y ∈ l, Hits cs y ∨ Hits ps y)
    {used : Nat} (hs : cs.length ≤ q+2*used*p) (hu : used+ps.length ≤ b) :
    p+l.length ≤ iter (ps.length+1) (scale q b*(p+1)) := by
  have maxc : cs.length ≤ q+2*b*p :=
    Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right p
      (Nat.mul_le_mul_left 2 (by omega))) q)
  by_cases plain : ∀ y ∈ l, Hits cs y
  · have hi := until_plane hp run hc plain maxc
    have h1 : p+l.length ≤ scale q b * (p+l.length+2) := by
      have := Nat.mul_le_mul_right (p+l.length+2) (show 1 ≤ scale q b by unfold scale; omega)
      rw [Nat.one_mul] at this; omega
    rw [iter]
    exact Nat.le_trans (Nat.le_trans h1 hi) (Nat.le_trans (Nat.le_add_right _ _) (iter_lower _ _))
  obtain ⟨u,x,t,rfl,cover,C,hC,px⟩ := first_other (P := Hits cs) (Q := Hits ps) hl plain
  obtain ⟨h1,h2,_⟩ := run.split
  obtain ⟨cx,avoid,tail⟩ := h2.uncons
  obtain ⟨ds,hd,bd,sub⟩ := hb _ hC x px
  obtain ⟨ps',len,hsub,split'⟩ := remove_plane hC
  have cov (y) (hy : y ∈ t) : Hits (cs++ds) y ∨ Hits ps' y := by
    rw [hits_join]
    rcases hl _ (List.mem_append_right _ (List.mem_cons_of_mem x hy)) with hit|hit
    · exact .inl (.inl hit)
    rcases split' _ hit with py|hp'
    · exact .inl (.inr (sub _ py (avoid _ hy)))
    · exact .inr hp'
  have hsize : (cs++ds).length ≤ q+2*(used+1)*(p+u.length+1) := by
    rw [List.length_append,Nat.mul_add 2 used,Nat.add_mul]
    have := Nat.mul_le_mul_left (2*used) (show p ≤ p+u.length+1 by omega)
    omega
  have step := interleave_aux (show 1 ≤ p+u.length+1 by omega) tail (chains_join hc hd)
    (fun C hC => hb C (hsub hC)) cov hsize (by omega : used+1+ps'.length ≤ b)
  rw [len,iter,List.length_append,List.length_cons,
    show p+(u.length+(t.length+1)) = p+u.length+1+t.length by omega]
  exact Nat.le_trans step (iter_mono _ (until_plane hp h1 hc cover maxc))
termination_by ps.length
decreasing_by omega

theorem interleave (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hb : Planes ps)
    (hl : ∀ y ∈ l, Hits cs y ∨ Hits ps y) :
    p+l.length ≤ iter (ps.length+1) (scale cs.length ps.length*(p+1)) :=
  interleave_aux hp run hc hb hl (used := 0) (by simp) (by simp)

theorem iter_bound {u v m n : Nat} (h : u ≤ v) (hs : m ≤ tower n) :
    iter u m ≤ tower (v+n) := by
  have := iter_mono u hs
  rw [iter_tower] at this
  exact Nat.le_trans this (tower_mono (by omega))

end Tree3.Records
end

-- Tree3/Sparse.lean
section

namespace Tree3
open Comb Grid Records
namespace Records

theorem Q_plane (c : Color) : Plane (Q c) := by
  intro x hx
  obtain ⟨p,he,len⟩ := Q_extend hx
  refine ⟨lines c p,lines_chain _ _,?_,fun _ hy no =>
    lines_cover hy (fun k => no (he.trans k))⟩
  simp only [lines,List.length_cons,List.length_append,List.length_map,List.length_range]
  have := sz_pos x; omega

def slice (c : Color) (u : Cut) (x : RT) :=
  ∃ z, x = two c z ∧ z u.1 = u.2

theorem slice_plane (c : Color) (u : Cut) : Plane (slice c u) := by
  rintro _ ⟨z,rfl,hz⟩
  let o : Pt := fun _ => 0
  let rs := faceRays o z u.1
  refine ⟨rs.map (slot c),?_,?_,?_⟩
  · intro S hS; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hS; exact slot_chain _ _
  · rw [List.length_map,show rs = faceRays o z u.1 by rfl,faceRays,List.length_map,
      cut_length (show Dom o z from fun _ => Nat.zero_le _),size_two]
    omega
  · rintro _ ⟨y,rfl,hy⟩ no
    have hf : face u.1 z y := ⟨hy.trans hz.symm,fun d => no (two_iff.mpr d)⟩
    obtain ⟨r,hr,hity⟩ := face_hits (show Dom o y from fun _ => Nat.zero_le _) hf
    exact ⟨slot c r,List.mem_map.mpr ⟨_,hr,rfl⟩,y,rfl,hity⟩

theorem K_extend {c : Color} {x : RT} (hx : K c x) :
    ∃ z, Emb x (two c z) ∧ vol z ≤ sz x := by
  rcases hx with ⟨z,rfl⟩|h
  · exact ⟨z,.refl _,by rw [size_two]; omega⟩
  · obtain ⟨p,he,le⟩ := Q_extend h
    exact ⟨pt p.1 (p.2,0),he.trans (one_two (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),le⟩

theorem K_planes {c : Color} {x : RT} (hx : K c x) :
    ∃ ps, Planes ps ∧ ps.length ≤ sz x+1 ∧ ∀ y, K c y → ¬ Emb x y → Hits ps y := by
  obtain ⟨z,he,le⟩ := K_extend hx
  let o : Pt := fun _ => 0
  refine ⟨Q c :: (cuts o z).map (slice c),?_,?_,?_⟩
  · intro P h
    rcases List.mem_cons.mp h with rfl|h
    · exact Q_plane _
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; exact slice_plane _ _
  · rw [List.length_cons,List.length_map,cut_length (show Dom o z from fun _ => Nat.zero_le _)]
    omega
  · intro y hy no
    rcases hy with ⟨w,rfl⟩|q
    · have bad : ¬ Dom z w := fun h => no (he.trans (two_iff.mpr h))
      obtain ⟨i,hi⟩ := Classical.not_forall.mp bad
      have mem := cut_mem (a := o) (b := z) i (w i) (Nat.zero_le _) (by omega)
      exact ⟨slice c (i,w i),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩),w,rfl,rfl⟩
    · exact ⟨Q c,List.mem_cons_self,q⟩

theorem mixed_bound {c : Color} {x : RT} {l : List RT} {cs : List Class} {i : Nat}
    (h : Run sz Emb i (x::l)) (hx : K c x) (hc : Chains cs)
    (cover : ∀ y ∈ l, K c y ∨ Hits cs y)
    (big : 2^32 ≤ i) (small : scale cs.length (i+1)*(i+2) ≤ tower (i-12)) :
    i+1+l.length ≤ tower (2*i-9) := by
  obtain ⟨cx,no,tail⟩ := h.uncons
  obtain ⟨ps,hp,len,planes⟩ := K_planes hx
  have cov (y) (hy : y ∈ l) : Hits cs y ∨ Hits ps y :=
    (cover y hy).symm.imp_right fun h => planes _ h (no _ hy)
  have sc : scale cs.length ps.length*(i+1+1) ≤ tower (i-12) := by
    apply Nat.le_trans _ small
    exact Nat.mul_le_mul_right _ (by unfold scale; omega)
  have b := interleave (by omega) tail hc hp cov
  have le := iter_bound (Nat.le_refl (ps.length+1)) sc
  exact Nat.le_trans (Nat.le_trans b le) (tower_mono (by omega))

end Records

/-- Sufficient data at the first visit to the comb class. The chain cover
only concerns exterior items strictly after this visit. -/
def Sparse (N : Nat) : Prop :=
  ∃ (c : Color) (u : List RT) (x : RT) (l : List RT) (cs : List Class),
    let i := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ All (Outside c) u ∧ K c x ∧
    2^32 ≤ i ∧ Chains cs ∧ scale cs.length (i+1)*(i+2) ≤ tower (i-12) ∧
    ∀ y ∈ l, K c y ∨ (Outside c y ∧ Hits cs y)

theorem frontier_of_sparse {N : Nat} (hn : IsTREE3 N) (hs : Sparse N) : Frontier N := by
  obtain ⟨c,u,x,l,cs,h,eq,ou,kx,big,hc,small,cover⟩ := hs
  obtain ⟨ru,tail,cross⟩ := h.split
  have upper := mixed_bound tail kx hc
    (fun _ hy => (cover _ hy).imp_right And.right) big small
  refine ⟨c,u,x::l,h,eq,big,ou,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact .inl kx
  rcases cover _ hy with h|⟨ho,_⟩
  · exact .inl h
  refine .inr ⟨ho,Nat.le_of_not_gt fun lt => ?_⟩
  have b := outside_gain hn ru ou rfl (by omega) ho lt
    (fun _ hx => cross _ hx _ (List.mem_cons_of_mem x hy))
  rw [List.length_append,List.length_cons] at eq
  omega

theorem digits_of_sparse (hs : Sparse TREE3) : TREE3 % (10^100) = C :=
  digits_of_frontier (frontier_of_sparse tree3_spec hs)

end Tree3
end

-- Tree3/Growth.lean
section

namespace Tree3
open Grid Comb

/-- A two-parameter extraction at t. The last clause permits compression
of small embedded trees, without requiring a large instance to fit t. -/
structure Family (i : Nat) (D : RT → Prop) (t : RT) (f : Pair → RT) : Prop where
  outside : ∀ p, D (f p)
  size : ∀ p, sz (f p) ≤ 10000*(p.1+p.2+4)
  desc : ∀ p q, (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) → ¬ Emb (f p) (f q)
  back : ∀ p z, sz z ≤ i → Emb z (f p) → Emb z t

namespace Family
variable {i p n : Nat} {D : RT → Prop} {t : RT} {f : Pair → RT}

private theorem block (h : Family i D t f) (x m : Nat) (hp : 100000 ≤ p)
    (hx : 100000*(x+m) ≤ p) :
    ∃ l, Run sz Emb p l ∧ l.length = m*(p/100000+1) ∧
      ∀ y ∈ l, ∃ j k, x ≤ j ∧ j < x+m ∧ y = f (j,k) := by
  induction m with
  | zero => exact ⟨[],.nil,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,eb,mb⟩ := ih (by omega)
    have hc (k) (hk : k ≤ p/100000) : sz (f (x+m,k)) ≤ p := by
      have := h.size (x+m,k)
      simp only at this
      omega
    obtain ⟨l,hl,el,ml⟩ := descent (r := Emb) (w := sz) _ (fun k => f (x+m,k)) hc
      (fun j k lt _ => h.desc _ _ (.inr ⟨rfl,lt⟩))
    refine ⟨l++b,hl.append (hb.weaken (by omega)) ?_,?_,?_⟩
    · intro a ha y hy
      obtain ⟨j,_,rfl⟩ := ml _ ha
      obtain ⟨k,s,_,lt,rfl⟩ := mb _ hy
      exact h.desc _ _ (.inl lt)
    · rw [List.length_append,eb,el,Nat.succ_mul,Nat.add_comm]
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨k,_,rfl⟩ := ml _ hy
        exact ⟨x+m,k,by omega,by omega,rfl⟩
      · obtain ⟨j,k,lo,hi,e⟩ := mb _ hy
        exact ⟨j,k,lo,by omega,e⟩

/-- Each block of 100000 rows at least doubles the available budget. -/
theorem grow (h : Family i D t f) (hp : 100000 ≤ p) (hn : 10000000000*n ≤ p) :
    ∃ l, Run sz Emb p l ∧ p+l.length ≥ p*2^n ∧
      ∀ y ∈ l, ∃ j k, j < 100000*n ∧ y = f (j,k) := by
  induction n generalizing p with
  | zero => exact ⟨[],.nil,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,eb,mb⟩ := h.block (100000*n) 100000 hp (by rw [← Nat.mul_succ,← Nat.mul_assoc]; exact hn)
    have double : 2*p ≤ p+b.length := by omega
    obtain ⟨l,hl,el,ml⟩ := ih (p := p+b.length) (by omega) (by omega)
    refine ⟨b++l,hb.append hl ?_,?_,?_⟩
    · intro a ha y hy
      obtain ⟨j,k,lo,_,rfl⟩ := mb _ ha
      obtain ⟨j',k',hi,rfl⟩ := ml _ hy
      exact h.desc _ _ (.inl (Nat.lt_of_lt_of_le hi lo))
    · rw [List.length_append,← Nat.add_assoc,Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm p 2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ double) el
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨j,k,_,hi,e⟩ := mb _ hy
        exact ⟨j,k,by omega,e⟩
      · obtain ⟨j,k,hi,e⟩ := ml _ hy
        exact ⟨j,k,by omega,e⟩

theorem safe {u : List RT} (h : Family i D t f) (hu : Run sz Emb 1 u)
    (hi : i = 1+u.length) (safe : ∀ a ∈ u, ¬ Emb a t) :
    ∀ a ∈ u, ∀ z, ¬ Emb a (f z) := by
  intro a ha z he
  apply safe a ha
  apply h.back z _ _ he
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  have := (Run.iff_indices.mp hu).1 _ hj
  omega

theorem force_height {N : Nat} {c : Color} {u : List RT}
    (h : Family i (Outside c) t f) (hn : IsTREE3 N) (hu : Run sz Emb 1 u)
    (ou : All (Outside c) u) (hi : i = 1+u.length) (safe : ∀ a ∈ u, ¬ Emb a t)
    (hp : 100000 ≤ i) (hl : 10000000000*n ≤ i) :
    tower (2^n) < N+1 := by
  obtain ⟨l,run,gain,mem⟩ := h.grow hp hl
  have both : Run sz Emb 1 (u++l) := by
    rw [hi] at run
    apply hu.append run
    intro x hx y hy
    obtain ⟨j,k,_,rfl⟩ := mem _ hy
    exact h.safe hu hi safe x hx _
  have outside : All (Outside c) (u++l) := by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact ou _ hy
    · obtain ⟨j,k,_,rfl⟩ := mem _ hy; exact h.outside _
  have h' : 2^n ≤ 1+(u++l).length-3 := by
    have := Nat.mul_le_mul_right (2^n) (show 4 ≤ i by omega)
    have := Nat.two_pow_pos n
    rw [List.length_append]; omega
  obtain ⟨v,hv,av,ev⟩ := two_lower c (show 5 ≤ 1+(u++l).length by rw [List.length_append]; omega)
  have b := hn.compete both outside _ hv (fun y hy => .inl (av _ hy))
  rw [ev] at b
  have := tower_mono h'
  omega
end Family
end Tree3
end

-- Tree3/Bounds.lean
section

namespace Tree3.Records
open Grid

def cap (d i : Nat) := (202*i)^d
def height (m : Nat) := 2^(5*m*m)

theorem tower_exp (n : Nat) : 2^n ≤ tower n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    rw [tower]
    exact exp_mono (tower_gt n)

set_option maxRecDepth 4096 in
theorem exp_space {n : Nat} (h : 54 ≤ n) :
    10000000000*(5*(n+1)*(n+1)) ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n h ih =>
    have hn : 54 ≤ n := h
    have hl : 54*n ≤ n*n := Nat.mul_le_mul_right _ hn
    have bound : 5*(n.succ+1)*(n.succ+1) ≤ 2*(5*(n+1)*(n+1)) := by
      rw [show 5*(n.succ+1)*(n.succ+1) = 5*(n*n)+20*n+20 by grind,
          show 5*(n+1)*(n+1) = 5*(n*n)+10*n+5 by grind]
      omega
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (by omega)

private theorem sq_large {m : Nat} (hm : 54 ≤ m) : 54*m ≤ m*m :=
  Nat.mul_le_mul_right _ hm

theorem cap_bound {d i m : Nat} (hm : 54 ≤ m) (hd : d ≤ m) (hi : i ≤ 2^m) :
    cap d i ≤ 2^(2*m*m) := by
  have step : 202*i ≤ 2^(2*m) := by
    have le : 8+m ≤ 2*m := by omega
    apply Nat.le_trans _ (exp_mono le)
    rw [Nat.pow_add]
    omega
  unfold cap
  apply Nat.le_trans (Nat.pow_le_pow_left step d)
  rw [← Nat.pow_mul]
  exact exp_mono (Nat.mul_le_mul_left _ hd)

theorem scale_bound {q b i m : Nat} (hm : 54 ≤ m) (hi : i ≤ 2^m)
    (hq : q ≤ 2^(2*m*m)) (hb : b ≤ 2^(2*m*m)+i+1) :
    b+1+scale q b*(i+2) ≤ height m := by
  let A := 2^(2*m*m)
  have big := sq_large hm
  have iA : i+2 ≤ A := by
    have ha := exp_mono (show m+2 ≤ 2*m*m by rw [Nat.mul_assoc]; omega)
    rw [Nat.pow_add] at ha
    have := Nat.two_pow_pos m
    unfold A
    omega
  have bA : b+1 ≤ 2*A := by unfold A at *; omega
  have qA : q ≤ A := hq
  have sA : scale q b ≤ 14*A := by unfold scale; omega
  have square : A ≤ A*A := by
    have h := Nat.mul_le_mul_left A (show 1 ≤ A by omega)
    simpa using h
  have h := Nat.mul_le_mul sA iA
  rw [Nat.mul_assoc 14] at h
  have last : 16*(A*A) ≤ height m := by
    unfold A height
    rw [show 16 = 2^4 by decide,← Nat.pow_add,← Nat.pow_add]
    apply exp_mono
    rw [Nat.mul_assoc 2 m,Nat.mul_assoc 5 m]
    omega
  omega

theorem large_start {s d : Nat} (hs : 10^16 ≤ s) (hd : d ≤ 2^(10000*s*s)) :
    height d < tower (s-6) := by
  have sp := exp_space (n := s-8) (by omega)
  have h : 2*(10000*s*s)+3 < 2^(s-8) := by
    have hh : s ≤ 2*(s-8+1) := by omega
    have le := Nat.mul_le_mul hh hh
    have a : s ≤ s*s := by simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [show 2*(s-8+1)*(2*(s-8+1)) = 4*((s-8+1)*(s-8+1)) by grind] at le
    rw [Nat.mul_assoc 5] at sp
    rw [Nat.mul_assoc 10000]; omega
  have mid : 5*d*d < tower (s-7) := by
    rw [show s-7 = s-8+1 by omega,tower]
    have lt := Nat.lt_of_lt_of_le h (tower_exp _)
    apply Nat.lt_of_le_of_lt _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
    have hsq := Nat.mul_le_mul hd hd
    rw [Nat.pow_add,show 2*(10000*s*s) = 10000*s*s + 10000*s*s by omega,
      Nat.pow_add,Nat.mul_assoc 5]
    omega
  unfold height
  rw [show s-6 = s-7+1 by omega,tower]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr mid

theorem choose_m {d i : Nat} (hd : 54 ≤ d) (hi : 2^d < i) :
    ∃ m, d ≤ m ∧ i ≤ 2^m ∧ 10000000000*(5*m*m) ≤ i ∧ height m ≤ tower (i-12) := by
  obtain ⟨n,hn,hmin⟩ := least_witness (fun n => i ≤ 2^n)
    ⟨i,Nat.le_of_lt Nat.lt_two_pow_self⟩
  have dn : d < n := Nat.lt_of_not_ge (fun le => Nat.not_le_of_gt hi (Nat.le_trans hn (exp_mono le)))
  cases n with
  | zero => omega
  | succ n =>
    have low : 2^n < i := Nat.lt_of_not_ge (fun le => Nat.not_succ_le_self n (hmin n le))
    have sp := exp_space (n := n) (by omega)
    have big := sq_large (m := n+1) (by omega)
    refine ⟨n+1,by omega,hn,by omega,?_⟩
    apply Nat.le_trans _ (tower_exp _)
    apply exp_mono
    rw [Nat.mul_assoc 5] at sp ⊢
    omega
end Tree3.Records
end

-- Tree3/Three.lean
section
namespace Tree3.Comb
open Grid
variable {c : Color} {x y : Pt} {i j : Nat}

def three (c : Color) (i : Nat) (x : Pt) := wrap c i (fork c (two c x))

theorem size_three (c : Color) (i : Nat) (x : Pt) : sz (three c i x) = 7+i+vol x := by
  rw [three,size_wrap,size_fork,size_two]; omega

theorem three_iff : Emb (three c i x) (three c j y) ↔ i ≤ j ∧ Dom x y := by
  have hb : Emb (leaf c) (two c y) :=
    (leaf_node _ _).trans (sub_wrap c (y 0) (fork c (one c (y 1,y 2))))
  have no : ¬ Emb (fork c (two c x)) (two c y) :=
    fun h => two_one (fork_cancel (one_leaf c (y 1,y 2)) (fork_wrap (i := y 0) h))
  rw [three,three,cancel_gap hb no,two_iff]

theorem layer3 (c : Color) {p i : Nat} (hp : 7+i ≤ p) :
    ∃ l, Run sz Emb p l ∧ (∀ t ∈ l, ∃ z, t = three c i z) ∧
      p+l.length+3 = 7+i+tower (p-(7+i)+2) := by
  obtain ⟨l,hl,eq⟩ := lower3 hp
  refine ⟨l.map (three c i),hl.map _
    (by intro z _; rw [size_three]; exact Nat.le_refl _)
    (fun _ _ _ _ h => (three_iff.mp h).2),?_,by rw [List.length_map,eq]⟩
  intro t ht; obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht; exact ⟨z,rfl⟩

/-- Exactly the freedom used at the first monochromatic comb. -/
def FreeThree (N : Nat) (c : Color) (s : Nat) :=
  ∃ u, Run sz Emb 1 u ∧ s = 1+u.length ∧ s ≤ N ∧
    ∀ a ∈ u, ∀ i z, ¬ Emb a (three c i z)

theorem start_lower {N s : Nat} (h : IsTREE3 N) (free : FreeThree N c s)
    (hs : 8 ≤ s) : tower (tower (s-6)) < N+1 := by
  obtain ⟨u,hu,rfl,_,safe⟩ := free
  obtain ⟨l,hl,ml,el⟩ := layer3 c (i := 1) hs
  obtain ⟨t,ht,mt,et⟩ := layer3 c (i := 0) (p := 1+u.length+l.length) (by omega)
  have run : Run sz Emb (1+u.length) (l++t) := hl.append ht (by
    intro a ha b hb e
    obtain ⟨x,rfl⟩ := ml a ha
    obtain ⟨y,rfl⟩ := mt b hb
    have := (three_iff.mp e).1
    omega)
  have both := hu.append run (by
    intro a ha b hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨x,rfl⟩ := ml b hb; exact safe a ha 1 x
    · obtain ⟨x,rfl⟩ := mt b hb; exact safe a ha 0 x)
  have upper := h.bound both
  rw [List.length_append,List.length_append] at upper
  rw [show 1+u.length-(7+1)+2 = 1+u.length-6 by omega] at el
  rw [show 1+u.length+l.length-(7+0)+2 = tower (1+u.length-6) by omega] at et
  omega
end Tree3.Comb
end

-- Tree3/Stage.lean
section

namespace Tree3
open Records Grid Comb

/-- Exterior items have at most two free coordinates. In the absence of
two-parameter extraction the same items need only one free coordinate. -/
def ExteriorRecords (c : Color) (d i : Nat) (l : List RT) : Prop :=
  (∃ ps, Planes ps ∧ ps.length ≤ cap d i ∧ ∀ t ∈ l, K c t ∨ Hits ps t) ∧
  ((∃ cs, Chains cs ∧ cs.length ≤ cap d i ∧
    ∀ t ∈ l, K c t ∨ (Outside c t ∧ Hits cs t)) ∨
   (∃ t ∈ l, ∃ f, Family i (Outside c) t f))

/-- The combinatorial input before the two global estimates in §5. -/
def Stage (N : Nat) : Prop :=
  ∃ (c : Color) (s d : Nat) (u : List RT) (x : RT) (l : List RT),
    let i := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ All (Outside c) u ∧ K c x ∧
    10^16 ≤ s ∧ s ≤ i ∧ FreeThree N c s ∧ 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧
    ExteriorRecords c d i l

namespace Records
theorem crude {c : Color} {x : RT} {l : List RT} {d i m : Nat}
    (h : Run sz Emb i (x::l)) (hx : K c x) (data : ExteriorRecords c d i l)
    (hi : i ≤ 2^m) (hd : d ≤ m) (hm : 54 ≤ m) :
    i+1+l.length ≤ tower (height m) := by
  obtain ⟨ext,he,len,cover⟩ := data.1
  obtain ⟨cost,no,tail⟩ := h.uncons
  obtain ⟨inside,ht,lt,sub⟩ := K_planes hx
  let ps := ext++inside
  have valid : Planes ps := fun _ h => (List.mem_append.mp h).elim (he _) (ht _)
  have cover' (y) (hy : y ∈ l) : Hits [] y ∨ Hits ps y := by
    right; apply hits_join.mpr
    exact (cover _ hy).symm.imp_right fun ky => sub y ky (no _ hy)
  have ub := interleave (by omega) tail (by simp [Chains]) valid cover'
  have lim := cap_bound hm hd hi
  have size : ps.length ≤ 2^(2*m*m)+i+1 := by unfold ps; rw [List.length_append]; omega
  have bound := scale_bound (q := 0) hm hi (Nat.zero_le _) size
  have lt' := iter_bound (Nat.le_refl (ps.length+1)) (Nat.le_of_lt
    (tower_gt (scale 0 ps.length*(i+2))))
  exact Nat.le_trans (Nat.le_trans ub lt') (tower_mono bound)
end Records

theorem sparse_of_stage {N : Nat} (hn : IsTREE3 N) (h : Stage N) : Sparse N := by
  obtain ⟨c,s,d,u,x,l,run,eq,ou,kx,hs,si,free,hd,bound,recs⟩ := h
  let i := 1+u.length
  obtain ⟨ru,tail,cross⟩ := run.split
  have len : i+1+l.length = N+1 := by
    rw [List.length_append,List.length_cons] at eq
    unfold i; omega
  have upper (m : Nat) (hm : d ≤ m) (hi : i ≤ 2^m) : N+1 ≤ tower (height m) := by
    rw [← len]
    exact crude tail kx recs hi hm (by omega)
  have large : 2^d < i := by
    apply Nat.lt_of_not_ge
    intro hi
    have lb := start_lower hn free (by omega)
    have hb := tower_strict (large_start hs bound)
    exact Nat.not_le_of_gt (Nat.lt_trans hb lb) (upper d (Nat.le_refl _) hi)
  obtain ⟨m,dm,im,room,space⟩ := choose_m hd large
  rcases recs.2 with ⟨cs,hc,lc,cover⟩|⟨t,ht,f,hf⟩
  · have le := Nat.le_trans lc (cap_bound (by omega) dm im)
    have h' := scale_bound (b := i+1) (by omega) im le (by omega)
    have cost : scale cs.length (i+1)*(i+2) ≤ tower (i-12) :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) h') space
    exact ⟨c,u,x,l,cs,run,eq,ou,kx,by omega,hc,cost,cover⟩
  · have improve := hf.force_height hn ru ou rfl
      (fun _ ha => cross _ ha t (List.mem_cons_of_mem x ht)) (by omega) room
    exact False.elim (Nat.not_le_of_gt improve (upper m dm im))

theorem shape_of_stage {N : Nat} (hn : IsTREE3 N) (h : Stage N) :
    ∃ m, 110 ≤ m ∧ N+1 = 4*tower m :=
  shape_of_frontier hn (frontier_of_sparse hn (sparse_of_stage hn h))

theorem digits_of_stage (h : Stage TREE3) : TREE3 % (10^100) = C :=
  digits_of_sparse (sparse_of_stage tree3_spec h)

end Tree3
end

-- Tree3/Reverse.lean
section

namespace Tree3

private theorem all_used {α : Type} {l : List RT} {t : List α} {g : α → RT}
    (f : Fin l.length → α) (inj : Function.Injective f) (mem : ∀ i, f i ∈ t)
    (le : ∀ i, sz (l.get i) ≤ sz (g (f i)))
    (eq : (t.map (fun a => sz (g a))).sum ≤ forestSize l) :
    ∀ a ∈ t, ∃ i, f i = a ∧ sz (l.get i) = sz (g a) := by
  induction l generalizing t with
  | nil =>
    intro a ha
    obtain ⟨b,c,rfl⟩ := List.append_of_mem ha
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at eq
    have := sz_pos (g a); omega
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem 0)
    have hm (i : Fin l.length) : f i.succ ∈ a++b := by
      have ne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (inj h)
      simpa [ne] using mem i.succ
    have first : sz x ≤ sz (g (f 0)) := le 0
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at eq
    have bound : ((a++b).map (fun i => sz (g i))).sum ≤ forestSize l := by
      rw [List.map_append,List.sum_append]; omega
    have sub := ih (fun i => f i.succ) (fun _ _ h => Fin.succ_inj.mp (inj h)) hm
      (fun i => le i.succ) bound
    intro y hy
    by_cases ey : y = f 0
    · subst y
      have aux {u : List RT} {s : List α} (k : Fin u.length → α)
          (hk : Function.Injective k) (hs : ∀ i, k i ∈ s)
          (hl : ∀ i, sz (u.get i) ≤ sz (g (k i))) :
          forestSize u ≤ (s.map (fun a => sz (g a))).sum := by
        induction u generalizing s with
        | nil => exact Nat.zero_le _
        | cons w u ih' =>
          obtain ⟨m,n,rfl⟩ := List.append_of_mem (hs 0)
          have hs' (i : Fin u.length) : k i.succ ∈ m++n := by
            have ne : k i.succ ≠ k 0 := fun he => Fin.succ_ne_zero i (hk he)
            simpa [ne] using hs i.succ
          have sub' := ih' (fun i => k i.succ) (fun _ _ h => Fin.succ_inj.mp (hk h))
            hs' (fun i => hl i.succ)
          have h0 : sz w ≤ sz (g (k 0)) := hl 0
          simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at sub' ⊢
          omega
      have tiny := aux (u := l) (fun i => f i.succ)
        (fun _ _ h => Fin.succ_inj.mp (inj h)) hm (fun i => le i.succ)
      rw [List.map_append,List.sum_append] at tiny
      exact ⟨0,rfl,show sz x = sz (g (f 0)) by omega⟩
    · obtain ⟨i,hi,he⟩ := sub y (by simpa [ey] using hy)
      exact ⟨i.succ,hi,he⟩

theorem Emb.reverse_equal {a b : RT} (h : Emb a b) (eq : sz a = sz b) : Emb b a := by
  induction h with
  | down hy he _ =>
    have := he.size_le; have := child_lt hy; omega
  | @root c l m f inj sub ih =>
    rw [sz,sz] at eq
    have es : ((List.finRange m.length).map (fun i => sz (m.get i))).sum = forestSize m := by
      clear eq f inj sub ih
      induction m with
      | nil => rfl
      | cons t m e =>
        rw [show List.finRange (t::m).length = 0 :: (List.finRange m.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,forestSize]
        exact congrArg (sz t + ·) e
    have used := all_used (g := m.get) f inj (fun i => List.mem_finRange _)
      (fun i => (sub i).size_le) (by omega)
    obtain ⟨g,hg⟩ := Classical.skolem.mp (fun i => used i (List.mem_finRange _))
    refine .root g (fun i j e => (hg i).1.symm.trans ((congrArg f e).trans (hg j).1)) ?_
    intro i
    have he := (hg i).2
    have h := ih (g i) (by rw [(hg i).1]; exact he)
    rw [(hg i).1] at h
    exact h
end Tree3
end

-- Tree3/Tags.lean
section

namespace Tree3.Records
open Grid

theorem one_chain {P : Class} (z : RT → Nat)
    (h : ∀ x, P x → ∀ y, P y → z x ≤ z y → Emb x y) : Chain P := by
  intro x hx y hy le
  rcases Nat.le_total (z x) (z y) with e|e
  · exact h _ hx _ hy e
  · have rev := h _ hy _ hx e
    exact rev.reverse_equal (Nat.le_antisymm rev.size_le le)

theorem two_plane {P : Class} (u v : RT → Nat)
    (hu : ∀ x, P x → u x ≤ sz x) (hv : ∀ x, P x → v x ≤ sz x)
    (h : ∀ x, P x → ∀ y, P y → u x ≤ u y → v x ≤ v y → Emb x y) : Plane P := by
  intro x hx
  let row := fun n y => P y ∧ u y = n
  let col := fun n y => P y ∧ v y = n
  refine ⟨(List.range (u x)).map row ++ (List.range (v x)).map col,?_,?_,?_⟩
  · intro C hc
    rcases List.mem_append.mp hc with ha|hb
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      apply one_chain v
      rintro a ⟨pa,ha⟩ b ⟨pb,hb⟩
      exact h _ pa _ pb (by omega)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      apply one_chain u
      rintro a ⟨pa,ha⟩ b ⟨pb,hb⟩ e
      exact h _ pa _ pb e (by omega)
  · simp only [List.length_append,List.length_map,List.length_range]
    have := hu x hx; have := hv x hx; omega
  · intro y hy no
    apply hits_join.mpr
    by_cases lt : u y < u x
    · exact .inl ⟨row (u y),List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩,hy,rfl⟩
    · have lt' : v y < v x := Nat.lt_of_not_ge (fun e => no (h _ hx _ hy (by omega) e))
      exact .inr ⟨col (v y),List.mem_map.mpr ⟨_,List.mem_range.mpr lt',rfl⟩,hy,rfl⟩

def tags (w : Nat) : (d : Nat) → List (Fin d → Nat)
  | 0 => [fun i => Fin.elim0 i]
  | d+1 => (pairs (List.range w) (tags w d)).map (fun z => Fin.cases z.1 z.2)

theorem tags_len (w d : Nat) : (tags w d).length = w^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tags,List.length_map,pairs_len,List.length_range,ih,Nat.pow_succ']

theorem tags_mem {w d : Nat} {t : Fin d → Nat} (h : ∀ i, t i < w) : t ∈ tags w d := by
  induction d with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    have hs := ih (t := fun i => t i.succ) fun _ => h _
    refine List.mem_map.mpr ⟨_,pairs_mem (List.mem_range.mpr (h 0)) hs,?_⟩
    funext i; induction i using Fin.cases <;> rfl

/-- The skeleton has d bits and d nonnegative coordinates. -/
structure Code (d : Nat) where
  bit : RT → Fin d → Bool
  val : RT → Fin d → Nat

variable {d i : Nat} {C : Code d} {P : Class} {a : Fin d → Nat}

structure Code.Valid (C : Code d) (P : Class) : Prop where
  bounded : ∀ x, P x → ∀ j, C.val x j ≤ sz x
  embed : ∀ x, P x → ∀ y, P y → C.bit x = C.bit y →
    (∀ j, C.val x j ≤ C.val y j) → Emb x y

def Code.tag (C : Code d) (i : Nat) (t : RT) (j : Fin d) :=
  2*min (100*i) (C.val t j) + (C.bit t j).toNat

def Code.entry (C : Code d) (i : Nat) (P : Class) (a : Fin d → Nat) (x : RT) :=
  P x ∧ C.tag i x = a

def Active (i : Nat) (a : Fin d → Nat) (j : Fin d) := 200*i ≤ a j

theorem active_iff {x : RT} (e : C.tag i x = a) (j) :
    Active i a j ↔ 100*i ≤ C.val x j := by
  rw [Active,← e,Code.tag]
  cases C.bit x j <;> simp [Bool.toNat] <;> omega

theorem Code.Valid.compare (hc : C.Valid P) {x y : RT}
    (hx : C.entry i P a x) (hy : C.entry i P a y)
    (h : ∀ j, Active i a j → C.val x j ≤ C.val y j) : Emb x y := by
  have eq := hx.2.trans hy.2.symm
  apply hc.embed _ hx.1 _ hy.1
  · funext j
    have e := congrFun eq j
    unfold Code.tag at e
    cases ex : C.bit x j <;> cases ey : C.bit y j <;> simp [ex,ey] at e ⊢ <;> omega
  · intro j
    by_cases big : Active i a j
    · exact h _ big
    have lt : ¬100*i ≤ C.val x j := fun k => big ((active_iff hx.2 _).mpr k)
    have e := congrFun eq j
    unfold Code.tag at e
    cases ex : C.bit x j <;> cases ey : C.bit y j <;> simp [ex,ey] at e <;> omega

def Many2 {d : Nat} (f : Fin d → Prop) := ∃ a b, f a ∧ f b ∧ a ≠ b
def Many3 {d : Nat} (f : Fin d → Prop) :=
  ∃ a b c, f a ∧ f b ∧ f c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem atMostOne {f : Fin d → Prop} (hd : 0 < d) (h : ¬ Many2 f) :
    ∃ a, ∀ j, f j → j = a := by
  by_cases ex : ∃ j, f j
  · obtain ⟨a,ha⟩ := ex
    exact ⟨a,fun j hj => Classical.byContradiction fun ne => h ⟨j,a,hj,ha,ne⟩⟩
  · exact ⟨⟨0,hd⟩,fun j hj => False.elim (ex ⟨j,hj⟩)⟩

private theorem atMostTwo {f : Fin d → Prop} (hd : 0 < d) (h : ¬ Many3 f) :
    ∃ a b, ∀ j, f j → j = a ∨ j = b := by
  by_cases ex : Many2 f
  · obtain ⟨a,b,ha,hb,ne⟩ := ex
    refine ⟨a,b,?_⟩
    intro j hj
    by_cases e : j = a
    · exact .inl e
    exact .inr (Classical.byContradiction fun ne' => h ⟨j,a,b,hj,ha,hb,e,ne',ne⟩)
  · obtain ⟨a,ha⟩ := atMostOne hd ex
    exact ⟨a,a,fun _ h => .inl (ha _ h)⟩

def Large (C : Code d) (i : Nat) (x : RT) (j : Fin d) := 100*i ≤ C.val x j

theorem Code.Valid.planes (hc : C.Valid P) (hd : 0 < d)
    (lim : ∀ x, P x → ¬ Many3 (Large C i x)) : Plane (C.entry i P a) := by
  by_cases ex : ∃ t, C.entry i P a t
  · obtain ⟨t,pt,ht⟩ := ex
    have eq : Active i a = Large C i t := funext fun j => propext (active_iff ht j)
    obtain ⟨b,c,sub⟩ := atMostTwo hd (f := Active i a) (by rw [eq]; exact lim _ pt)
    apply two_plane (fun x => C.val x b) (fun x => C.val x c)
      (fun x hx => hc.bounded _ hx.1 _) (fun x hx => hc.bounded _ hx.1 _)
    intro x hx y hy hb hc'
    apply hc.compare hx hy
    intro j hj
    rcases sub j hj with rfl|rfl
    · exact hb
    · exact hc'
  · exact fun x hx => False.elim (ex ⟨x,hx⟩)

theorem Code.Valid.chains (hc : C.Valid P) (hd : 0 < d)
    (lim : ∀ x, P x → ¬ Many2 (Large C i x)) : Chain (C.entry i P a) := by
  by_cases ex : ∃ t, C.entry i P a t
  · obtain ⟨t,pt,ht⟩ := ex
    have eq : Active i a = Large C i t := funext fun j => propext (active_iff ht j)
    obtain ⟨b,sub⟩ := atMostOne hd (f := Active i a) (by rw [eq]; exact lim _ pt)
    apply one_chain (fun x => C.val x b)
    intro x hx y hy hb
    apply hc.compare hx hy
    intro j hj
    rw [sub _ hj]; exact hb
  · exact fun x hx => False.elim (ex ⟨x,hx⟩)

def Code.book (C : Code d) (P : Class) (i : Nat) :=
  (tags (202*i) d).map (C.entry i P)

theorem book_len (C : Code d) (P : Class) (i : Nat) : (C.book P i).length = cap d i := by
  rw [Code.book,List.length_map,tags_len]; rfl

theorem book_hits (C : Code d) (hi : 0 < i) {x : RT} (hx : P x) :
    Hits (C.book P i) x := by
  have mem : C.tag i x ∈ tags (202*i) d := by
    apply tags_mem
    intro j; unfold Code.tag
    cases C.bit x j <;> simp [Bool.toNat] <;> omega
  exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hx,rfl⟩

end Tree3.Records
end

-- Tree3/CombCode.lean
section
namespace Tree3.Comb
open RT Records

def World (c : Color) (t : RT) := ∃ d, Fig c d t
theorem world_down {c : Color} {t y : RT} (h : World c y) (e : Emb t y) : World c t := by
  obtain ⟨d,hd⟩ := h
  exact ⟨_,hd.down e⟩

theorem three_world (c : Color) (i : Nat) (x : Grid.Pt) : World c (three c i x) :=
  ⟨3,Fig.wrapped _ (.left (K_fig (.inl ⟨_,rfl⟩)))⟩

theorem K_world {c : Color} {t : RT} (ht : K c t) : World c t := ⟨2,K_fig ht⟩

/-- An extra terminal fork gives a uniform encoding even for the empty word. -/
def spindle (c : Color) : List Nat → RT
  | [] => leaf c
  | j::js => wrap c j (fork c (spindle c js))

theorem spindle_fig (c : Color) (l : List Nat) : Fig c l.length (spindle c l) := by
  induction l with
  | nil => exact .tip
  | cons _ _ ih => exact Fig.wrapped _ (.left ih)

theorem spindle_size (c : Color) (l : List Nat) :
    sz (spindle c l) = 1+2*l.length+l.sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [spindle,size_wrap,size_fork,ih,List.length_cons,List.sum_cons]; omega

theorem fork_depth {c : Color} {t : RT} {d : Nat} (h : Fig c d (fork c t)) :
    0 < d ∧ Fig c (d-1) t := by
  cases h with
  | left h => exact ⟨by omega,h⟩
  | right h => exact ⟨by omega,.tip⟩

theorem spindle_depth {c : Color} {d : Nat} {l : List Nat}
    (h : Fig c d (spindle c l)) : l.length ≤ d := by
  induction l generalizing d with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨pos,sub⟩ := fork_depth (h.down (sub_wrap c i (fork c (spindle c l))))
    have := ih sub
    rw [List.length_cons]; omega

theorem spindle_leaf (c : Color) (l : List Nat) : Emb (leaf c) (spindle c l) := by
  cases l with
  | nil => exact .refl _
  | cons i l => exact (leaf_node _ _).trans (sub_wrap c i (fork c (spindle c l)))

theorem spindle_cons {c : Color} {i j : Nat} {l m : List Nat} (len : l.length = m.length) :
    Emb (spindle c (i::l)) (spindle c (j::m)) ↔ i ≤ j ∧ Emb (spindle c l) (spindle c m) := by
  have no : ¬ Emb (fork c (spindle c l)) (spindle c m) := by
    intro h
    obtain ⟨pos,sub⟩ := fork_depth ((spindle_fig _ _).down h)
    have := spindle_depth sub
    omega
  rw [spindle,spindle,cancel_gap (spindle_leaf _ _) no]

end Tree3.Comb

namespace Tree3.Records
open Comb

variable {d : Nat}
def Code.word (C : Code d) (t : RT) : List (Fin d) → List Nat
  | [] => []
  | j::l => (C.bit t j).toNat :: (1-(C.bit t j).toNat) :: C.val t j :: C.word t l

def Code.encode (C : Code d) (c : Color) (t : RT) := spindle c (C.word t (List.finRange d))

def Code.Budget (C : Code d) (P : Class) :=
  ∀ t, P t → ((List.finRange d).map (C.val t)).sum ≤ sz t

theorem Code.word_len (C : Code d) (t : RT) (l : List (Fin d)) :
    (C.word t l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Code.word,List.length_cons,ih]; omega

theorem Code.word_sum (C : Code d) (t : RT) (l : List (Fin d)) :
    (C.word t l).sum = l.length+(l.map (C.val t)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [Code.word,List.sum_cons,ih,List.length_cons,List.map_cons]
    cases C.bit t j <;> simp [Bool.toNat] <;> omega

theorem Code.reflect_word {C : Code d} {c : Color} {s t : RT} {l : List (Fin d)}
    (he : Emb (spindle c (C.word s l)) (spindle c (C.word t l))) :
    ∀ j ∈ l, C.bit s j = C.bit t j ∧ C.val s j ≤ C.val t j := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have len : (C.word s l).length = (C.word t l).length := by rw [word_len,word_len]
    rw [word,word,spindle_cons (by simp [len]),spindle_cons (by simp [len]),
        spindle_cons len] at he
    obtain ⟨a,b,le,tail⟩ := he
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact ⟨by cases es : C.bit s k <;> cases et : C.bit t k <;>
          simp [es,et,Bool.toNat] at a b ⊢,le⟩
    · exact ih tail k hk

theorem Code.reflect {P : Class} {C : Code d} (hc : C.Valid P) {c : Color} {s t : RT}
    (hs : P s) (ht : P t) (he : Emb (C.encode c s) (C.encode c t)) : Emb s t := by
  have e (j) := C.reflect_word he j (List.mem_finRange j)
  exact hc.embed s hs t ht (funext fun j => (e j).1) (fun j => (e j).2)

theorem Code.cost {P : Class} {C : Code d} (hc : C.Budget P) {c : Color} {t : RT}
    (ht : P t) : sz (C.encode c t) ≤ sz t+7*d+1 := by
  rw [encode,spindle_size,word_len,word_sum,List.length_finRange]
  have := hc _ ht; omega

theorem Code.world (C : Code d) (c : Color) (t : RT) : World c (C.encode c t) :=
  ⟨_,spindle_fig _ _⟩

end Tree3.Records
end

-- Tree3/Triple.lean
section

namespace Tree3

/-- Only the first-coordinate slices 1 and 0 of the three-parameter
construction are needed. -/
def TripleAt (p : Nat) (D : RT → Prop) (t : RT) :=
  ∃ f g, Family p D t f ∧ Family p D t g ∧ ∀ x y, ¬ Emb (f x) (g y)

private theorem poly_exp {n : Nat} (hn : 256 ≤ n) :
    10^30*((n+1)*(n+1)) ≤ 2^n := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    have hh : 256 ≤ n := h
    have hs := Nat.mul_le_mul_right n hh
    have le : (n.succ+1)*(n.succ+1) ≤ 2*((n+1)*(n+1)) := by
      rw [show (n.succ+1)*(n.succ+1) = n*n+4*n+4 by grind,
          show (n+1)*(n+1) = n*n+2*n+1 by grind]; omega
    rw [Nat.pow_succ]; omega

theorem double_growth {p : Nat} (hp : 10^16 ≤ p) :
    10000000000*p^3 ≤ p*2^(p/10000000000) := by
  let n := p/10000000000
  have big := poly_exp (n := n) (by unfold n; omega)
  have h : p ≤ 10000000000*(n+1) := by unfold n; omega
  have hsq := Nat.mul_le_mul h h
  rw [show 10000000000*(n+1)*(10000000000*(n+1)) = 10^20*((n+1)*(n+1)) by grind] at hsq
  have hb : 10000000000*(p*p) ≤ 2^n := by omega
  rw [show 10000000000*p^3 = p*(10000000000*(p*p)) by grind]
  exact Nat.mul_le_mul_left _ hb

theorem TripleAt.grow {p : Nat} {D : RT → Prop} {t : RT} (h : TripleAt p D t)
    (hp : 10^16 ≤ p) {u : List RT} (hu : Run sz Emb 1 u)
    (eq : p = 1+u.length) (safe : ∀ x ∈ u, ¬ Emb x t) :
    ∃ l, Run sz Emb 1 (u++l) ∧ Comb.All D l ∧ 2^(p^3) ≤ p+l.length := by
  obtain ⟨f,g,hf,hg,no⟩ := h
  obtain ⟨a,ha,ea,ma⟩ := hf.grow (p := p) (by omega)
    (n := p/10000000000) (by omega)
  obtain ⟨b,hb,eb,mb⟩ := hg.grow (p := p+a.length) (by omega)
    (Nat.le_trans (double_growth hp) ea)
  have both := ha.append hb (by
    intro x hx y hy
    obtain ⟨_,_,_,rfl⟩ := ma _ hx
    obtain ⟨_,_,_,rfl⟩ := mb _ hy
    exact no _ _)
  refine ⟨a++b,hu.append (by rw [← eq]; exact both) ?_,?_,?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨_,_,_,rfl⟩ := ma _ h
      exact hf.safe hu eq safe x hx _
    · obtain ⟨_,_,_,rfl⟩ := mb _ h
      exact hg.safe hu eq safe x hx _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨_,_,_,rfl⟩ := ma _ h; exact hf.outside _
    · obtain ⟨_,_,_,rfl⟩ := mb _ h; exact hg.outside _
  · have h' := Nat.mul_le_mul_right (2^(p^3)) (show 1 ≤ p+a.length by omega)
    rw [Nat.one_mul] at h'
    rw [List.length_append,← Nat.add_assoc]; exact Nat.le_trans h' eb

theorem Run.map_offset {p q e : Nat} {l : List RT} (h : Run sz Emb p l)
    (f : RT → RT) (hp : p+e ≤ q) (cost : ∀ x ∈ l, sz (f x) ≤ sz x+e)
    (back : ∀ x ∈ l, ∀ y ∈ l, Emb (f x) (f y) → Emb x y) :
    Run sz Emb q (l.map f) := by
  induction h generalizing q with
  | nil => exact .nil
  | @cons p x l cx bad _ ih =>
    have := cost x (by simp)
    refine .cons (by omega) ?_ (ih (by omega)
      (fun _ h => cost _ (List.mem_cons_of_mem _ h))
      (fun _ h _ k => back _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ k)))
    intro y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact bad z hz (back x (by simp) _ (List.mem_cons_of_mem _ hz) e)

namespace Records
open Comb Grid
theorem offset_bound {s d : Nat} (hs : 10^16 ≤ s) (hd : d ≤ 2^(10000*s*s)) :
    s+1+(7*d+1) < 2^(s^3) := by
  have h : s ≤ 2^(10000*s*s) := by
    apply Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    apply exp_mono
    simpa using Nat.mul_le_mul_right s (show 1 ≤ 10000*s by omega)
  have le : 10000*s*s+4 ≤ s^3 := by
    have b := Nat.mul_le_mul_right (s*s) (show 10004 ≤ s by omega)
    have z : s ≤ s*s := by simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [Nat.mul_assoc,show s^3 = s*(s*s) by grind]; omega
  have high := exp_mono le
  rw [Nat.pow_add] at high
  omega

/-- The first s-1 items rule out no monochromatic c-comb. The item at s
is discarded and all later items are encoded after the longer prefix. -/
theorem no_triple {N s d : Nat} {c : Color} {u l : List RT} {x t : RT}
    (hn : IsTREE3 N) (run : Run sz Emb 1 (u++x::l)) (eq : (u++x::l).length = N)
    (hi : s = 1+u.length) (hs : 10^16 ≤ s) (free : ∀ y ∈ u, ¬ World c y)
    (hd : d ≤ 2^(10000*s*s)) {C : Code d}
    (valid : C.Valid (fun a => a ∈ l)) (bud : C.Budget (fun a => a ∈ l))
    (ht : t ∈ l) : ¬ TripleAt s (fun z => ¬ World c z) t := by
  intro h
  obtain ⟨hu,rest,cross⟩ := run.split
  obtain ⟨v,hv,ov,ev⟩ := h.grow hs hu hi (fun y hy => cross y hy t (List.mem_cons_of_mem x ht))
  have space := offset_bound hs hd
  have len : s+1+(7*d+1) < 1+(u++v).length := by rw [List.length_append]; omega
  have added : Run sz Emb (1+(u++v).length) (l.map (C.encode c)) := by
    apply rest.uncons.2.2.map_offset (e := 7*d+1) _ (by omega)
    · intro a ha; rw [← Nat.add_assoc]; exact Code.cost bud ha
    · intro a ha b hb; exact Code.reflect valid ha hb
  have both := hv.append added (by
    intro a ha b hb he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have w := world_down (C.world c y) he
    exact (List.mem_append.mp ha).elim (fun m => free _ m w) (fun m => ov _ m w))
  have b := hn.bound both
  simp only [List.length_append,List.length_map,List.length_cons] at b eq len
  omega
end Records
end Tree3
end

-- Tree3/Seed.lean
section

namespace Tree3
open Comb Records

/-- What the skeleton and extraction arguments must supply for an actual
suffix. The two thresholds need not coincide. -/
structure Extraction {d : Nat} (C : Code d) (c : Color) (s : Nat) (l : List RT) : Prop where
  valid : C.Valid (fun t => t ∈ l)
  budget : C.Budget (fun t => t ∈ l)
  three_out : ∀ t ∈ l, ¬ World c t → Many3 (Large C s t) →
    TripleAt s (fun z => ¬ World c z) t
  three_in : ∀ t ∈ l, World c t → ∀ i, s ≤ i → Many3 (Large C i t) →
    ∀ z, K c z → sz z ≤ i → Emb z t
  pair : ∀ t ∈ l, Outside c t → ∀ i, s ≤ i → Many2 (Large C i t) →
    ∃ f, Family i (Outside c) t f

/-- The seed condition proved from the skeleton in Reduction. Only the first occurrence of an
unrestricted monochromatic comb of one chosen color is used here. -/
def Seed (N : Nat) :=
  ∃ (c : Color) (u : List RT) (x : RT) (l : List RT) (d : Nat) (C : Code d),
    let s := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ (∀ y ∈ u, ¬ World c y) ∧
    World c x ∧ 10^16 ≤ s ∧ 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧ Extraction C c s l

def SeedGoal := ∀ N, IsTREE3 N → Seed N

theorem IsTREE3.has_leaf {N : Nat} {l : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb 1 l) (hl : l.length = N) (c : Color) : leaf c ∈ l := by
  apply Classical.byContradiction
  intro no
  have last : Run sz Emb (1+l.length) [leaf c] := .cons
    (show 1 ≤ 1+l.length by omega) (by simp) .nil
  have longer := h.append last (by
    intro y hy z hz e
    rw [List.mem_singleton] at hz; subst z
    exact no ((emb_leaf e) ▸ hy))
  have := hn.bound longer
  rw [List.length_append,List.length_singleton] at this; omega

private theorem norm (c : Color) :
    ∃ f : RT → RT, ∀ t, Emb t (f t) ∧ Emb (f t) t ∧
      (Fig c 2 t → K c (f t)) ∧ (Outside c t → f t = t) := by
  apply (Classical.skolem (p := fun t b => Emb t b ∧ Emb b t ∧
    (Fig c 2 t → K c b) ∧ (Outside c t → b = t))).mp
  intro t
  by_cases h : Fig c 2 t
  · obtain ⟨b,hb,he,hr⟩ := h.normalize (by decide)
    exact ⟨b,he,hr,fun _ => hb,fun ho => False.elim (outside_iff.mp ho h)⟩
  · exact ⟨t,.refl _,.refl _,fun ha => False.elim (h ha),fun _ => rfl⟩

private theorem records_from_code {c : Color} {i d : Nat} {l : List RT} {C : Code d}
    (hi : 0 < i) (hd : 0 < d) (cov : ∀ y ∈ l, K c y ∨ Outside c y)
    (valid : C.Valid (fun t => t ∈ l ∧ Outside c t))
    (lim : ∀ y ∈ l, Outside c y → ¬ Many3 (Large C i y))
    (pair : ∀ y ∈ l, Outside c y → Many2 (Large C i y) → ∃ f, Family i (Outside c) y f) :
    ExteriorRecords c d i l := by
  let P := fun t => t ∈ l ∧ Outside c t
  let bs := C.book P i
  have entries (S) (hs : S ∈ bs) : ∃ a, S = C.entry i P a := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs; exact ⟨_,rfl⟩
  have cover (y) (hy : y ∈ l) : K c y ∨ (Outside c y ∧ Hits bs y) :=
    (cov y hy).imp_right (fun ho => ⟨ho,book_hits C hi (P := P) ⟨hy,ho⟩⟩)
  constructor
  · refine ⟨bs,?_,Nat.le_of_eq (book_len ..),fun _ hy => (cover _ hy).imp_right And.right⟩
    intro S hs
    obtain ⟨_,rfl⟩ := entries S hs
    exact valid.planes hd (fun _ ht => lim _ ht.1 ht.2)
  · by_cases ex : ∃ t, P t ∧ Many2 (Large C i t)
    · obtain ⟨t,⟨ht,ho⟩,hm⟩ := ex
      exact .inr ⟨t,ht,pair t ht ho hm⟩
    left
    refine ⟨bs,?_,Nat.le_of_eq (book_len ..),cover⟩
    intro S hs
    obtain ⟨_,rfl⟩ := entries S hs
    exact valid.chains hd (fun _ ht hm => ex ⟨_,ht,hm⟩)

/-- Transfer the code to the normalized suffix after the first K item.
Every exterior item is unchanged by normalization. -/
private theorem bridge_records {c : Color} {s i d : Nat} {z : RT}
    {l t : List RT} {C : Code d} (ex : Extraction C c s l) (hd : 0 < d) (hi : 0 < i)
    (si : s ≤ i) (kz : K c z) (cz : sz z ≤ i)
    (cov : ∀ y ∈ t, K c y ∨ Outside c y)
    (sub : ∀ y ∈ t, Outside c y → y ∈ l)
    (avoid : ∀ y ∈ t, ¬ Emb z y)
    (none : ∀ y ∈ l, ¬ TripleAt s (fun b => ¬ World c b) y) :
    ExteriorRecords c d i t := by
  refine records_from_code (C := C) hi hd cov
    ⟨fun _ hy => ex.valid.bounded _ (sub _ hy.1 hy.2),
     fun _ hx _ hy => ex.valid.embed _ (sub _ hx.1 hx.2) _ (sub _ hy.1 hy.2)⟩ ?_ ?_
  · intro y hy ho hm
    have hy' := sub _ hy ho
    by_cases w : World c y
    · exact avoid _ hy (ex.three_in _ hy' w _ si hm _ kz cz)
    · have m3 : Many3 (Large C s y) := by
        obtain ⟨a,b,j,ha,hb,hj,ne⟩ := hm
        unfold Large at *
        exact ⟨a,b,j,by omega,by omega,by omega,ne⟩
      exact none _ hy' (ex.three_out _ hy' w m3)
  · exact fun _ hy ho => ex.pair _ (sub _ hy ho) ho _ si

theorem stage_of_seed {N : Nat} (hn : IsTREE3 N) (seed : Seed N) : Stage N := by
  obtain ⟨c,u,x,l,d,C,run,eq,free,_,big,hd,bound,ex⟩ := seed
  let s := 1+u.length
  have none := fun y hy => no_triple hn run eq rfl big free bound ex.valid ex.budget (t := y) hy
  have ft : FreeThree N c s := by
    refine ⟨u,run.split.1,rfl,?_,fun _ hy i z he => free _ hy (world_down (three_world c i z) he)⟩
    unfold s; rw [List.length_append,List.length_cons] at eq; omega
  have seen : leaf c ∈ x::l := by
    rcases List.mem_append.mp (hn.has_leaf run eq c) with h|h
    · exact False.elim (free _ h ⟨0,.tip⟩)
    · exact h
  have dich (y) (_ : y ∈ x::l) : Outside c y ∨ Fig c 2 y := by
    rw [outside_iff]; exact (Classical.em _).symm
  obtain ⟨v,a,t,split',ov,fa⟩ := first_other dich
    (fun h => outside_iff.mp (h _ seen) .tip)
  have subset : t ⊆ l := by
    cases v with
    | nil =>
      simp at split'
      rw [split'.2]; exact fun _ hy => hy
    | cons b v =>
      simp only [List.cons_append,List.cons.injEq] at split'
      rw [split'.2]
      exact fun _ hy => List.mem_append_right _ (List.mem_cons_of_mem a hy)
  let b := u++v
  have pre : All (Outside c) b := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact fun z hz e => free _ h (world_down (K_world hz) e)
    · exact ov _ h
  rw [split',← List.append_assoc] at run eq
  obtain ⟨rb,rt,cross⟩ := run.split
  obtain ⟨f,hf⟩ := norm c
  have normrun : Run sz Emb (1+b.length) (f a :: t.map f) :=
    rt.map f (fun _ _ => (hf _).2.1.size_le)
      (fun _ _ _ _ e => (hf _).1.trans (e.trans (hf _).2.1))
  have all : Run sz Emb 1 (b++f a::t.map f) := by
    apply rb.append normrun
    intro y hy z hz e
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (show z ∈ (a::t).map f from hz)
    exact cross _ hy _ hw (e.trans (hf _).2.1)
  have len : (b++f a::t.map f).length = N := by
    simp only [List.length_append,List.length_cons,List.length_map,b] at eq ⊢; exact eq
  have si : s ≤ 1+b.length := by unfold b s; rw [List.length_append]; omega
  have kz := (hf a).2.2.1 fa
  refine ⟨c,s,d,b,f a,t.map f,all,len,pre,kz,big,si,ft,hd,bound,
    bridge_records ex (by omega) (by omega) si kz normrun.uncons.1 ?_ ?_ normrun.uncons.2.1 none⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    by_cases hw' : Fig c 2 w
    · exact .inl ((hf _).2.2.1 hw')
    have ho := outside_iff.mpr hw'
    rw [(hf _).2.2.2 ho]; exact .inr ho
  · intro y hy ho
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have out : Outside c w := fun z hz he => ho z hz ((hf _).2.1.trans he)
    rw [(hf _).2.2.2 out]; exact subset hw

theorem shape_of_seedGoal (h : SeedGoal) : ShapeGoal :=
  fun N hn => shape_of_stage hn (stage_of_seed hn (h N hn))

theorem digits_of_seed (h : Seed TREE3) : TREE3 % (10^100) = C :=
  digits_of_stage (stage_of_seed tree3_spec h)

theorem final_of_seedGoal (h : SeedGoal) : FinalGoal :=
  final_of_shape (shape_of_seedGoal h)
end Tree3
end

-- Tree3/Rank.lean
section

namespace Tree3
open RT Comb

namespace Binary

def pair (c : Color) (x y : RT) : RT := node c [x,y]

def perfect (c : Color) : Nat → RT
  | 0 => leaf c
  | n+1 => pair c (perfect c n) (perfect c n)

/-- The finite monochromatic binary trees, closed under embedding. -/
def Pure (c : Color) (x : RT) := ∃ n, Emb x (perfect c n)

variable {c : Color} {x y a b : RT} {i j : Nat}

theorem pair_mono (h : Emb x y) (k : Emb a b) : Emb (pair c x a) (pair c y b) :=
  root_emb (Matches.cons h (Matches.cons k (Matches.nil _)))

theorem pair_l (c : Color) (x y : RT) : Emb x (pair c x y) :=
  .down (show x ∈ [x,y] by simp) (.refl _)

theorem pair_r (c : Color) (x y : RT) : Emb y (pair c x y) :=
  .down (show y ∈ [x,y] by simp) (.refl _)

theorem perfect_mono (c : Color) (h : i ≤ j) : Emb (perfect c i) (perfect c j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (pair_l _ _ _)

theorem Pure.down (h : Pure c y) (e : Emb x y) : Pure c x := by
  obtain ⟨n,he⟩ := h; exact ⟨n,e.trans he⟩

theorem pure_leaf (c : Color) : Pure c (leaf c) := ⟨0,.refl _⟩

theorem pure_pair (ha : Pure c a) (hb : Pure c b) : Pure c (pair c a b) := by
  obtain ⟨i,ea⟩ := ha; obtain ⟨j,eb⟩ := hb
  exact ⟨max i j+1,pair_mono (ea.trans (perfect_mono _ (Nat.le_max_left i j)))
    (eb.trans (perfect_mono _ (Nat.le_max_right i j)))⟩

theorem pure_up (ha : Pure c a) : Pure c (up c a) := by
  obtain ⟨i,ea⟩ := ha
  exact ⟨i+1,root_emb (Matches.cons ea (Matches.nil _))⟩

theorem of_world (h : World c a) : Pure c a := by
  obtain ⟨_,h⟩ := h
  induction h with
  | tip => exact pure_leaf _
  | stem _ ih => exact pure_up ih
  | left _ ih => exact pure_pair (pure_leaf _) ih
  | right _ ih => exact pure_pair ih (pure_leaf _)

/-- An embedding in some perfect tree can be shortened to height |x|. -/
theorem Pure.short (h : Pure c x) : Emb x (perfect c (sz x)) := by
  obtain ⟨n,he⟩ := h
  induction n generalizing x with
  | zero =>
    rw [emb_leaf he]
    exact perfect_mono c (Nat.zero_le _)
  | succ n ih =>
    cases x with
    | node e l =>
      rcases Emb.node_iff.mp he with ⟨t,ht,et⟩|⟨rfl,f,inj,sub⟩
      · simp at ht; subst t; exact ih et
      · let p := perfect e n
        have small (i : Fin l.length) : Emb (l.get i) (perfect e (forestSize l)) := by
          have ee := sub i
          have hmem : [p,p].get (f i) ∈ [p,p] := List.get_mem _ _
          have eq : [p,p].get (f i) = p := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hmem
          rw [eq] at ee
          have lt := child_lt (y := node e l) (List.get_mem l i)
          rw [sz] at lt
          exact (ih ee).trans (perfect_mono _ (by omega))
        rw [sz,perfect]
        refine .root f inj ?_
        intro i
        have m := List.get_mem [perfect e (forestSize l),perfect e (forestSize l)] (f i)
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
        rw [m]; exact small i

/-- A witness for an uncolored perfect binary subtree of height n. -/
inductive Tall : Nat → RT → Prop where
  | zero (t : RT) : Tall 0 t
  | down {n x y} (mem : x ∈ kids y) (sub : Tall n x) : Tall n y
  | joint {n c} {l : List RT} (i j : Fin l.length) (ne : i ≠ j)
      (a : Tall n (l.get i)) (b : Tall n (l.get j)) : Tall (n+1) (node c l)

theorem Tall.lower {n : Nat} (h : Tall n x) : ∀ m, m ≤ n → Tall m x := by
  induction h with
  | zero x =>
    intro m hm
    rw [show m = 0 by omega]; exact .zero _
  | down mem _ ih => exact fun m hm => .down mem (ih m hm)
  | joint i j ne _ _ ia ib =>
    intro m hm
    cases m with
    | zero => exact .zero _
    | succ m => exact .joint i j ne (ia m (by omega)) (ib m (by omega))

theorem Tall.mono {n : Nat} (h : Tall n x) (e : Emb x y) : Tall n y := by
  induction e generalizing n with
  | down mem _ ih => exact .down mem (ih h)
  | @root c l m f inj _ ih =>
    cases h with
    | zero => exact .zero _
    | down mem ht =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show _ ∈ l from mem)
      exact .down (List.get_mem m (f i)) (ih i ht)
    | joint i j ne a b =>
      exact .joint (f i) (f j) (fun h => ne (inj h)) (ih i a) (ih j b)

private theorem join_perfect {n : Nat} {l : List RT} {i j : Fin l.length} (ne : i ≠ j)
    (a : Emb (perfect c n) (l.get i)) (b : Emb (perfect c n) (l.get j)) :
    Emb (perfect c (n+1)) (node c l) := by
  let f (k : Fin 2) := if k = 0 then i else j
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine .root f ?_ ?_
  · intro s t
    rcases two s with rfl|rfl <;> rcases two t with rfl|rfl <;> simp [f,ne,Ne.symm ne]
  · intro k
    rcases two k with rfl|rfl
    · exact a
    · exact b

/-- Pigeonhole for perfect binary subtrees. At a fork of color c spend
one unit of the c budget in both directions. If either direction succeeds
in another color it suffices alone. No bound on color changes is used. -/
theorem Tall.colored {n : Nat} (h : Tall n x) (v : Grid.Pt) (hv : Grid.vol v = n) :
    ∃ c, Emb (perfect c (v c)) x := by
  induction h generalizing v with
  | zero x =>
    cases x with
    | node c l =>
      have z : v c = 0 := by
        unfold Grid.vol at hv; rcases Grid.axes c with rfl|rfl|rfl <;> omega
      exact ⟨c,by rw [z]; exact leaf_node _ _⟩
  | down mem _ ih =>
    obtain ⟨c,hc⟩ := ih v hv
    exact ⟨c,.down mem hc⟩
  | @joint n c l i j ne _ _ ia ib =>
    by_cases z : v c = 0
    · exact ⟨c,by rw [z]; exact leaf_node _ _⟩
    let w : Grid.Pt := fun d => if d = c then v d-1 else v d
    have hw : Grid.vol w = n := by
      unfold w Grid.vol
      unfold Grid.vol at hv
      rcases Grid.axes c with rfl|rfl|rfl <;> simp <;> omega
    obtain ⟨p,hp⟩ := ia w hw
    obtain ⟨q,hq⟩ := ib w hw
    by_cases pc : p = c
    · subst p
      by_cases qc : q = c
      · subst q
        have e : v c = w c + 1 := by simp [w]; omega
        exact ⟨c,by rw [e]; exact join_perfect ne hp hq⟩
      · rw [show w q = v q by simp [w,qc]] at hq
        exact ⟨q,.down (List.get_mem _ _) hq⟩
    · rw [show w p = v p by simp [w,pc]] at hp
      exact ⟨p,.down (List.get_mem _ _) hp⟩

theorem rank_bound {t : Nat} (ban : ∀ c, ∃ y, Pure c y ∧ sz y ≤ t ∧ ¬ Emb y x) :
    ¬ Tall (3*t) x := by
  intro h
  obtain ⟨c,e⟩ := h.colored (fun _ => t) (by change t+t+t = 3*t; omega)
  obtain ⟨y,hy,le,no⟩ := ban c
  exact no (hy.short.trans ((perfect_mono c le).trans e))

end Binary
end Tree3
end

-- Tree3/BinList.lean
section

namespace Tree3.Binary
open RT Comb

def Rank (r : Nat) (t : RT) := Tall r t ∧ ¬ Tall (r+1) t

variable {c : Color} {x y a b : RT} {i j n : Nat}

theorem tall_pair (ha : Tall i a) (hb : Tall i b) : Tall (i+1) (pair c a b) :=
  .joint 0 1 (show (0 : Fin 2) ≠ 1 by decide) ha hb

theorem tall_cases (h : Tall (n+1) (pair c a b)) :
    Tall (n+1) a ∨ Tall (n+1) b ∨ (Tall n a ∧ Tall n b) := by
  cases h with
  | down h sub =>
    change _ ∈ [a,b] at h
    simp at h; rcases h with rfl|rfl
    · exact .inl sub
    · exact .inr (.inl sub)
  | joint i j ne u v =>
    have cc : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases cc i with rfl|rfl <;> rcases cc j with rfl|rfl
    · exact False.elim (ne rfl)
    · exact .inr (.inr ⟨u,v⟩)
    · exact .inr (.inr ⟨v,u⟩)
    · exact False.elim (ne rfl)

theorem rank_pair (ha : Rank i a) (hb : Rank i b) : Rank (i+1) (pair c a b) := by
  refine ⟨tall_pair ha.1 hb.1,?_⟩
  intro h
  rcases tall_cases h with h|h|h
  · exact ha.2 (h.lower _ (by omega))
  · exact hb.2 (h.lower _ (by omega))
  · exact ha.2 h.1

theorem rank_side (ha : ¬ Tall i a) (hb : Rank i b) : Rank i (pair c a b) := by
  refine ⟨hb.1.mono (pair_r _ _ _),?_⟩
  intro h
  rcases tall_cases h with h|h|h
  · exact ha (h.lower _ (by omega))
  · exact hb.2 h
  · exact ha h.1

theorem rank_up (h : Rank i x) : Rank i (up c x) := by
  refine ⟨h.1.mono (sub_up _ _),?_⟩
  intro e
  cases e with
  | down m e =>
    simp [kids,up] at m
    exact h.2 (m ▸ e)
  | joint j k ne _ _ => exact ne ((show ∀ j k : Fin 1, j = k by decide) j k)

theorem rank_wrap (n : Nat) (h : Rank i x) : Rank i (wrap c n x) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact rank_up ih

theorem rank_perfect (c : Color) (n : Nat) : Rank n (perfect c n) := by
  induction n with
  | zero =>
    refine ⟨.zero _,?_⟩
    intro e
    cases e with
    | down m _ => simp [perfect,leaf,kids] at m
    | joint i _ _ _ _ => exact Fin.elim0 i
  | succ _ ih => exact rank_pair ih ih

theorem size_pair (c : Color) (x y : RT) : sz (pair c x y) = sz x + sz y + 1 := by
  simp only [pair,sz,forestSize,Nat.add_zero]

theorem size_perfect (c : Color) (n : Nat) : sz (perfect c n) + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [perfect,size_pair,Nat.pow_succ 2 (n+1)]; omega

theorem pair_cases (h : Emb (pair c x y) (pair c a b)) :
    Emb (pair c x y) a ∨ Emb (pair c x y) b ∨
      (Emb x a ∧ Emb y b) ∨ (Emb x b ∧ Emb y a) := by
  rcases Emb.node_iff.mp h with ⟨t,ht,he⟩|⟨_,f,inj,e⟩
  · simp at ht; rcases ht with rfl|rfl
    · exact .inl he
    · exact .inr (.inl he)
  · have cc : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    have ne : f 0 ≠ f 1 := fun he => absurd (inj he) (show (0 : Fin 2) ≠ 1 by decide)
    have l := e 0; have r := e 1
    rcases cc (f 0) with h0|h0 <;> rcases cc (f 1) with h1|h1
    · exact False.elim (ne (h0.trans h1.symm))
    · rw [h0] at l; rw [h1] at r; exact .inr (.inr (.inl ⟨l,r⟩))
    · rw [h0] at l; rw [h1] at r; exact .inr (.inr (.inr ⟨l,r⟩))
    · exact False.elim (ne (h0.trans h1.symm))

def table (c : Color) (n : Nat) : List RT → RT
  | [] => perfect c n
  | x::xs => pair c x (table c n xs)

def Light (n : Nat) (xs : List RT) := ∀ x ∈ xs, ¬ Tall n x

theorem table_rank {xs : List RT} (h : Light n xs) : Rank n (table c n xs) := by
  induction xs with
  | nil => exact rank_perfect _ _
  | cons x l ih =>
    exact rank_side (h _ (by simp)) (ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)))

theorem table_size (c : Color) (n : Nat) (l : List RT) :
    sz (table c n l) = sz (perfect c n) + l.length + forestSize l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [table,size_pair,ih,List.length_cons,forestSize]
    omega

theorem table_big (c : Color) (n : Nat) (x : RT) (l : List RT) :
    sz (perfect c n) < sz (table c n (x::l)) := by
  rw [table_size,List.length_cons]; omega

theorem table_step {xs ys : List RT} (hx : Light n xs) (hy : ¬ Tall n y)
    (he : Emb (table c n (x::xs)) (table c n (y::ys))) :
    Emb (table c n (x::xs)) (table c n ys) ∨
      (Emb x y ∧ Emb (table c n xs) (table c n ys)) := by
  have no : ¬ Emb (table c n xs) y := fun h => hy ((table_rank hx).1.mono h)
  rcases pair_cases he with h|h|h|h
  · exact False.elim (no ((pair_r _ _ _).trans h))
  · exact .inl h
  · exact .inr h
  · exact False.elim (no h.2)

/-- The table gives ordered subsequence matching despite unordered trees. -/
inductive Subseq (r : RT → RT → Prop) : List RT → List RT → Prop
  | nil {ys} : Subseq r [] ys
  | skip {x xs ys} : Subseq r xs ys → Subseq r xs (x::ys)
  | cons {x y xs ys} : r x y → Subseq r xs ys → Subseq r (x::xs) (y::ys)

theorem table_reflect {xs ys : List RT} (hx : Light n xs) (hy : Light n ys)
    (he : Emb (table c n xs) (table c n ys)) : Subseq Emb xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact False.elim (Nat.not_le_of_gt (table_big c n x xs) he.size_le)
  | cons y ys ih =>
    have hy' : Light n ys := fun _ hm => hy _ (List.mem_cons_of_mem _ hm)
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      have hx' : Light n xs := fun _ hm => hx _ (List.mem_cons_of_mem _ hm)
      rcases table_step hx' (hy y (by simp)) he with e|⟨e1,e2⟩
      · exact .skip (ih hx hy' e)
      · exact .cons e1 (ih hx' hy' e2)

theorem Subseq.matches {r : RT → RT → Prop} {l m : List RT} (h : Subseq r l m) :
    Matches r l m := by
  induction h with
  | nil => exact .nil _
  | skip _ ih => exact ih.skip _
  | cons h _ ih => exact .cons h ih
end Tree3.Binary
end

-- Tree3/Marker.lean
section
namespace Tree3.Binary
open RT Comb

variable {c : Color} {r m i j : Nat} {l t : List RT}

/-- A common marker construction for node colors and copy numbers. -/
def mark (c : Color) (r m i : Nat) := pair c (wrap c i (perfect c r))
  (wrap c (2*m-i) (perfect c r))

theorem mark_rank (c : Color) (r m i : Nat) : Rank (r+1) (mark c r m i) :=
  rank_pair (rank_wrap _ (rank_perfect _ _)) (rank_wrap _ (rank_perfect _ _))

theorem mark_size (c : Color) (r : Nat) (hi : i ≤ m) :
    sz (mark c r m i)+1 = 2^(r+2)+2*m := by
  rw [mark,size_pair,size_wrap,size_wrap,Nat.pow_succ _ (r+1)]
  have := size_perfect c r
  omega

theorem mark_inj (hi : i ≤ m) (hj : j ≤ m)
    (h : Emb (mark c r m i) (mark c r m j)) : i = j := by
  have non : ∀ k, ¬ Emb (mark c r m i) (wrap c k (perfect c r)) :=
    fun k e => (rank_wrap k (rank_perfect c r)).2 ((mark_rank _ _ _ _).1.mono e)
  rcases pair_cases h with e|e|⟨a,b⟩|⟨a,b⟩
  · exact False.elim (non _ e)
  · exact False.elim (non _ e)
  · have ha := a.size_le; have hb := b.size_le
    rw [size_wrap,size_wrap] at ha hb
    omega
  · have ha := a.size_le; have hb := b.size_le
    rw [size_wrap,size_wrap] at ha hb
    omega

theorem mark_not_list (hi : i ≤ 2) (hl : Light (r+1) l) :
    ¬ Emb (mark c (r+1) 2 i) (table c (r+2) l) := by
  intro e
  induction l with
  | nil =>
    have a := mark_size c (r+1) hi
    rw [show r+1+2 = (r+2)+1 by omega] at a
    have b := size_perfect c (r+2)
    have le : sz (mark c (r+1) 2 i) ≤ sz (perfect c (r+2)) := e.size_le
    omega
  | cons x xs ih =>
    have no := hl x (by simp)
    have left (k : Nat) : ¬ Emb (wrap c k (perfect c (r+1))) x :=
      fun h => no ((rank_wrap k (rank_perfect _ _)).1.mono h)
    rcases pair_cases e with e|e|⟨a,_⟩|⟨_,b⟩
    · exact left i ((pair_l _ _ _).trans e)
    · exact ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) e
    · exact left _ a
    · exact left _ b

def row (c : Color) (r : Nat) (a : Color) (l : List RT) :=
  pair c (mark c (r+1) 2 a.val) (table c (r+2) l)

def link (c : Color) (r : Nat) (a : Color) (l : List RT) (rest : RT) :=
  pair c (row c r a l) rest

theorem light_succ (h : Light r l) : Light (r+1) l :=
  fun _ hm he => h _ hm (he.lower _ (by omega))

theorem row_rank (c a : Color) (h : Light (r+1) l) : Rank (r+3) (row c r a l) :=
  rank_pair (mark_rank _ _ _ _) (table_rank (light_succ h))

theorem row_reflect {a b : Color} (hl : Light (r+1) l) (ht : Light (r+1) t)
    (h : Emb (row c r a l) (row c r b t)) : a = b ∧ Matches Emb l t := by
  have ra := (row_rank c a hl).1
  have ha : a.val ≤ 2 := by omega
  have hb : b.val ≤ 2 := by omega
  rcases pair_cases h with h|h|⟨em,et⟩|⟨em,_⟩
  · exact False.elim ((mark_rank _ _ _ _).2 (ra.mono h))
  · exact False.elim ((table_rank (light_succ ht)).2 (ra.mono h))
  · exact ⟨Fin.ext (mark_inj ha hb em),
      (table_reflect (light_succ hl) (light_succ ht) et).matches⟩
  · exact False.elim (mark_not_list ha ht em)

theorem link_rank {a : Color} {z : RT} (hl : Light (r+1) l) (hz : Rank (r+4) z) :
    Rank (r+4) (link c r a l z) := rank_side (row_rank _ _ hl).2 hz

theorem link_compare {a b : Color} {z w : RT} (hl : Light (r+1) l)
    (ht : Light (r+1) t) (hz : Rank (r+4) z)
    (h : Emb (link c r a l z) (link c r b t w)) :
    Emb (link c r a l z) w ∨ (a = b ∧ Matches Emb l t ∧ Emb z w) := by
  have no : ¬ Emb z (row c r b t) := fun e => (row_rank _ _ ht).2 (hz.1.mono e)
  rcases pair_cases h with h|h|⟨er,ez⟩|⟨_,ez⟩
  · exact False.elim (no ((pair_r _ _ _).trans h))
  · exact .inl h
  · have e := row_reflect hl ht er
    exact .inr ⟨e.1,e.2,ez⟩
  · exact False.elim (no ez)

theorem wrap_pure {x : RT} (h : Pure c x) (j : Nat) : Pure c (wrap c j x) := by
  induction j with
  | zero => exact h
  | succ _ ih => exact pure_up ih

theorem pure_perfect (c : Color) (r : Nat) : Pure c (perfect c r) := ⟨r,.refl _⟩
theorem pure_mark (c : Color) (r m i : Nat) : Pure c (mark c r m i) :=
  pure_pair (wrap_pure (pure_perfect _ _) _) (wrap_pure (pure_perfect _ _) _)

theorem link_pure {a : Color} {z : RT} (hl : All (Pure c) l) (hz : Pure c z) :
    Pure c (link c r a l z) := by
  apply pure_pair _ hz
  apply pure_pair (pure_mark _ _ _ _)
  induction l with
  | nil => exact pure_perfect _ _
  | cons b l ih =>
    exact pure_pair (hl _ (by simp)) (ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)))

theorem link_size (c : Color) (r : Nat) (a : Color) (l : List RT) (z : RT) :
    sz (link c r a l z) = sz z + forestSize l + l.length + 2^(r+4) + 4 := by
  rw [link,row,size_pair,size_pair,table_size]
  have h := mark_size c (r+1) (show a.val ≤ 2 by omega)
  have := size_perfect c (r+2)
  rw [show r+1+2 = r+3 by omega] at h
  have p : 2^(r+3) = 2^(r+2)*2 := Nat.pow_succ _ _
  rw [Nat.pow_succ 2 (r+3)]
  omega

end Tree3.Binary
end

-- Tree3/Spine.lean
section
namespace Tree3.Binary
open Comb RT

variable {r : Nat} {c : Color} {x y : RT} {l m : List RT}

private theorem match_swap (x y : RT) (l : List RT) :
    Matches Emb (y::x::l) (x::y::l) := by
  let f : Fin (l.length+2) → Fin (l.length+2) :=
    Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
  refine ⟨f,?_,?_⟩
  · have inv (i) : f (f i) = i := by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => induction i using Fin.cases <;> rfl
    exact fun i j h => (inv i).symm.trans ((congrArg f h).trans (inv j))
  · intro i
    induction i using Fin.cases with
    | zero => exact .refl _
    | succ i => induction i using Fin.cases <;> exact .refl _

theorem perm_matches (h : l.Perm m) : Matches Emb l m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (.refl _) ih
  | swap => exact match_swap _ _ _
  | trans _ _ ih ik => exact Matches.trans (r := Emb) (fun _ _ _ => Emb.trans) ih ik

theorem perm_emb (c : Color) (h : l.Perm m) : Emb (node c l) (node c m) :=
  root_emb (perm_matches h)

theorem perm_size (c : Color) (h : l.Perm m) : sz (node c l) = sz (node c m) :=
  Nat.le_antisymm (perm_emb c h).size_le (perm_emb c h.symm).size_le

private theorem split_heavy (l : List RT) (r : Nat) :
    Light r l ∨ (∃ x xs, l.Perm (x::xs) ∧ Tall r x ∧ Light r xs) ∨
      ∃ i j, i ≠ j ∧ Tall r (l.get i) ∧ Tall r (l.get j) := by
  induction l with
  | nil => exact .inl (by simp [Light])
  | cons a l ih =>
    by_cases h : Tall r a
    · by_cases e : Light r l
      · exact .inr (.inl ⟨a,l,.refl _,h,e⟩)
      · have ex : ∃ x ∈ l, Tall r x := by
          apply Classical.byContradiction
          exact fun no => e fun x hx ht => no ⟨x,hx,ht⟩
        obtain ⟨x,hx,ht⟩ := ex
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
        exact .inr (.inr ⟨0,i.succ,Ne.symm (Fin.succ_ne_zero _),h,ht⟩)
    · have add (s : List RT) (h' : Light r s) : Light r (a::s) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact h
        · exact h' x hx
      rcases ih with hl|⟨x,xs,hp,ht,hs⟩|⟨i,j,ne,u,v⟩
      · exact .inl (add _ hl)
      · exact .inr (.inl ⟨x,a::xs,(hp.cons a).trans (.swap x a xs),ht,add _ hs⟩)
      · exact .inr (.inr ⟨i.succ,j.succ,fun e => ne (Fin.succ_inj.mp e),u,v⟩)

def factor (r : Nat) := 100*2^(4*r)

/-- Encoding invariant at a fixed source rank limit. -/
structure Codec (c : Color) (r : Nat) where
  f : RT → RT
  pure : ∀ x, ¬ Tall r x → Pure c (f x)
  rank : ∀ x, ¬ Tall r x → Rank (4*r) (f x)
  size : ∀ x, ¬ Tall r x → sz (f x) ≤ factor r * sz x
  reflect : ∀ x y, ¬ Tall r x → ¬ Tall r y → Emb (f x) (f y) → Emb x y

variable (E : Codec c r)

theorem Codec.light (h : Light r l) : Light (4*r+1) (l.map E.f) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact (E.rank _ (h _ ht)).2

theorem Codec.all_pure (h : Light r l) : All (Pure c) (l.map E.f) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact E.pure _ (h _ ht)

theorem Codec.all_size (h : Light r l) : forestSize (l.map E.f) ≤ factor r * forestSize l := by
  induction l with
  | nil => simp [forestSize]
  | cons a l ih =>
    rw [List.map_cons,forestSize,forestSize,Nat.mul_add]
    exact Nat.add_le_add (E.size _ (h _ (by simp))) (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))

theorem Codec.recover (hl : Light r l) (hm : Light r m)
    (h : Matches Emb (l.map E.f) (m.map E.f)) : Matches Emb l m := by
  obtain ⟨f,inj,he⟩ := h
  let g (i : Fin l.length) : Fin m.length :=
    (f (i.cast (List.length_map E.f).symm)).cast (List.length_map E.f)
  refine ⟨g,?_,?_⟩
  · intro i j hij
    have eq := inj (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val hij))
    have ev := congrArg Fin.val eq
    exact Fin.ext ev
  · intro i
    apply E.reflect _ _ (hl _ (List.get_mem _ _)) (hm _ (List.get_mem _ _))
    have e := he (i.cast (List.length_map E.f).symm)
    simp only [List.get_eq_getElem,List.getElem_map] at e
    exact e

/-- The nonempty main table. Rearranging the children to put the heavy
one first is an implementation choice, justified in both directions. -/
inductive Spine {c : Color} {r : Nat} (E : Codec c r) : RT → RT → Prop where
  | last {a l} (hl : Light r l) :
      Spine E (node a l)
        (link c (4*r) a (l.map E.f) (perfect c (4*r+4)))
  | more {a l t x z} (hp : l.Perm (x::t)) (ht : Light r t) (rest : Spine E x z) :
      Spine E (node a l) (link c (4*r) a (t.map E.f) z)

theorem spine_exists (t : RT) (ht : ¬ Tall (r+1) t) : ∃ z, Spine E t z := by
  cases t with
  | node a l =>
    rcases split_heavy l r with hl|⟨x,t,hp,_,hs⟩|⟨i,j,ne,u,v⟩
    · exact ⟨_,.last hl⟩
    · have mem : x ∈ l := hp.mem_iff.mpr (by simp)
      obtain ⟨z,hz⟩ := spine_exists x (fun h => ht (.down mem h))
      exact ⟨_,.more hp hs hz⟩
    · exact False.elim (ht (.joint i j ne u v))
termination_by sz t
decreasing_by subst_vars; exact child_lt mem

end Tree3.Binary
end

-- Tree3/BinCode.lean
section
namespace Tree3.Binary
open Comb RT
variable {r : Nat} {c : Color} {E : Codec c r} {x y a b : RT}

theorem Spine.rank (h : Spine E x a) : Rank (4*r+4) a := by
  induction h with
  | last hl => exact link_rank (E.light hl) (rank_perfect _ _)
  | more _ hl _ ih => exact link_rank (E.light hl) ih

theorem Spine.pure (h : Spine E x a) : Pure c a := by
  induction h with
  | last hl => exact link_pure (E.all_pure hl) (pure_perfect _ _)
  | more _ hl _ ih => exact link_pure (E.all_pure hl) ih

theorem Spine.big (h : Spine E x a) : sz (perfect c (4*r+4)) < sz a := by
  have := Nat.two_pow_pos (4*r+4)
  induction h with
  | last _ => rw [link_size]; omega
  | more _ _ _ ih => rw [link_size]; omega

theorem Spine.reflect (hx : Spine E x a) (hy : Spine E y b) (he : Emb a b) : Emb x y := by
  have := Nat.two_pow_pos (4*r+4)
  induction hy generalizing x a with
  | @last d l hl =>
    cases hx with
    | last hs =>
      rcases link_compare (E.light hs) (E.light hl) (rank_perfect _ _) he with e|⟨rfl,m,_⟩
      · exact False.elim (Nat.not_le_of_gt (Spine.big (E := E) (Spine.last hs)) e.size_le)
      · exact root_emb (E.recover hs hl m)
    | more hp hs tail =>
      rcases link_compare (E.light hs) (E.light hl) tail.rank he with e|⟨_,_,e⟩
      · have := e.size_le; rw [link_size] at this; have := tail.big; omega
      · exact False.elim (Nat.not_le_of_gt tail.big e.size_le)
  | @more d l t w z hp ht rest ih =>
    have mem : w ∈ l := hp.mem_iff.mpr (by simp)
    cases hx with
    | last hs =>
      rcases link_compare (E.light hs) (E.light ht) (rank_perfect _ _) he with e|⟨rfl,m,_⟩
      · exact .down mem (ih (.last hs) e)
      · exact (root_emb ((E.recover hs ht m).skip _)).trans (perm_emb _ hp.symm)
    | more hq hs tail =>
      rcases link_compare (E.light hs) (E.light ht) tail.rank he with e|⟨rfl,m,ee⟩
      · exact .down mem (ih (.more hq hs tail) e)
      · exact (perm_emb _ hq).trans ((root_emb
          ((E.recover hs ht m).cons (ih tail ee))).trans (perm_emb _ hp.symm))

private theorem factor_eq (r : Nat) : factor (r+1) = 16*factor r := by
  unfold factor
  rw [Nat.mul_add,Nat.pow_add]; omega

theorem Spine.size (h : Spine E x a) : sz a ≤ factor (r+1)*sz x := by
  have hf := factor_eq r
  have hp := Nat.two_pow_pos (4*r)
  have step : 2^(4*r+4) = 2^(4*r)*16 := Nat.pow_add _ _ _
  have low : 1 ≤ factor r := by unfold factor; omega
  induction h with
  | @last d l hl =>
    rw [link_size,List.length_map,sz,Nat.mul_add,Nat.mul_one,hf,Nat.mul_assoc 16]
    have b := E.all_size hl
    have u := length_le_size l
    have v := Nat.mul_le_mul_right (forestSize l) low
    rw [Nat.one_mul] at v
    have e := size_perfect c (4*r+4)
    rw [Nat.pow_succ] at e
    have fe : factor r = 100*2^(4*r) := rfl
    omega
  | @more d l t w z hp' ht _ ih =>
    rw [link_size,List.length_map,perm_size _ hp',sz,forestSize,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have b := E.all_size ht
    have u := length_le_size t
    have v := Nat.mul_le_mul_right (forestSize t) low
    rw [Nat.one_mul] at v
    have hh : factor (r+1)*forestSize t = 16*(factor r*forestSize t) := by
      rw [hf,Nat.mul_assoc]
    have fe : factor r = 100*2^(4*r) := rfl
    omega

theorem codec_exists (c : Color) (r : Nat) : Nonempty (Codec c r) := by
  induction r with
  | zero =>
    have no {x : RT} (h : ¬ Tall 0 x) : False := h (.zero _)
    exact ⟨⟨id,fun _ h => (no h).elim,fun _ h => (no h).elim,
      fun _ h => (no h).elim,fun _ _ h => (no h).elim⟩⟩
  | succ r ih =>
    obtain ⟨E⟩ := ih
    have ex (x : RT) : ∃ z, ¬ Tall (r+1) x → Spine E x z := by
      by_cases hx : Tall (r+1) x
      · exact ⟨x,fun no => False.elim (no hx)⟩
      obtain ⟨z,hz⟩ := spine_exists E x hx
      exact ⟨z,fun _ => hz⟩
    obtain ⟨f,hf⟩ := Classical.skolem.mp ex
    refine ⟨⟨f,fun _ h => (hf _ h).pure,?_,fun _ h => (hf _ h).size,
      fun _ _ h k => (hf _ h).reflect (hf _ k)⟩⟩
    intro x h
    rw [Nat.mul_add]; exact (hf _ h).rank

def Codec.copy (E : Codec c r) (x : RT) (j : Nat) :=
  pair c (mark c (4*r) (factor r) j) (E.f x)

theorem Codec.copy_pure (E : Codec c r) (h : ¬ Tall r x) (i : Nat) :
    Pure c (E.copy x i) := pure_pair (pure_mark ..) (E.pure _ h)

theorem Codec.copy_size (E : Codec c r) (h : ¬ Tall r x) {i : Nat} (hi : i ≤ factor r) :
    sz (E.copy x i) ≤ factor r * sz x + 4*factor r := by
  rw [copy,size_pair]
  have b := E.size _ h
  have e := mark_size c (4*r) hi
  rw [Nat.pow_add] at e
  have f : factor r = 100*2^(4*r) := rfl
  omega

theorem Codec.copy_reflect (E : Codec c r) (hx : ¬ Tall r x) (hy : ¬ Tall r y)
    {i j : Nat} (hi : i ≤ factor r) (hj : j ≤ factor r)
    (e : Emb (E.copy x i) (E.copy y j)) : i = j ∧ Emb x y := by
  have no : ¬ Emb (mark c (4*r) (factor r) i) (E.f y) :=
    fun h => (E.rank _ hy).2 ((mark_rank _ _ _ _).1.mono h)
  rcases pair_cases e with e|e|⟨a,b⟩|⟨a,_⟩
  · have := e.size_le; rw [size_pair] at this
    have := mark_size c (4*r) hi; have := mark_size c (4*r) hj; omega
  · exact False.elim (no ((pair_l _ _ _).trans e))
  · exact ⟨mark_inj hi hj a,E.reflect _ _ hx hy b⟩
  · exact False.elim (no a)
end Tree3.Binary
end

-- Tree3/Copy.lean
section
namespace Tree3.Binary
open Comb RT Grid

variable {c : Color} {r p j : Nat} {l : List RT} {t : RT}

theorem factor_pos (r : Nat) : 1 ≤ factor r := by
  unfold factor; have := Nat.two_pow_pos (4*r); omega

def Codec.batch (E : Codec c r) (t : RT) := (List.range (factor r)).map (E.copy t)

theorem Codec.batch_len (E : Codec c r) (t : RT) : (E.batch t).length = factor r := by
  simp [batch]

theorem Codec.batch_mem {E : Codec c r} {x : RT} (h : x ∈ E.batch t) :
    ∃ i, i < factor r ∧ E.copy t i = x := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,eq⟩

theorem Codec.batch_run (E : Codec c r) (ht : ¬ Tall r t)
    (hp : factor r * sz t + 4*factor r ≤ j) : Run sz Emb j (E.batch t) := by
  apply Run.iff_indices.mpr
  constructor
  · intro i hi
    obtain ⟨k,hk,eq⟩ := batch_mem (E := E) (t := t) (List.getElem_mem hi)
    rw [← eq]
    exact Nat.le_trans (E.copy_size ht (Nat.le_of_lt hk)) (by omega)
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk lt e
    simp only [batch,List.getElem_map,List.getElem_range] at e
    rw [batch_len] at hi hk
    have := (E.copy_reflect ht ht (Nat.le_of_lt hi) (Nat.le_of_lt hk) e).1
    omega

theorem Codec.batches (E : Codec c r) (h : Run sz Emb p l) (light : Light r l)
    (hp : factor r * p + 4*factor r ≤ j) :
    ∃ m, Run sz Emb j m ∧ m.length = factor r*l.length ∧ All (Pure c) m ∧
      ∀ y ∈ m, ∃ t ∈ l, ∃ i, i < factor r ∧ E.copy t i = y := by
  induction h generalizing j with
  | nil => exact ⟨[],.nil,by simp [All]⟩
  | @cons p t l ct avoid _ ih =>
    have lt := light t (by simp)
    have ht : Run sz Emb j (E.batch t) :=
      E.batch_run lt (by have := Nat.mul_le_mul_left (factor r) ct; omega)
    have light' : Light r l := fun _ hy => light _ (List.mem_cons_of_mem _ hy)
    obtain ⟨m,hm,len,all,mem⟩ := ih light' (j := j+(E.batch t).length)
      (by rw [Nat.mul_add,Nat.mul_one,batch_len]; omega)
    refine ⟨E.batch t++m,ht.append hm ?_,?_,?_,?_⟩
    · intro a ha y hy e
      obtain ⟨i,hi,rfl⟩ := batch_mem ha
      obtain ⟨z,hz,k,hk,rfl⟩ := mem _ hy
      exact avoid _ hz (E.copy_reflect lt (light' _ hz) (Nat.le_of_lt hi) (Nat.le_of_lt hk) e).2
    · rw [List.length_append,len,batch_len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨i,_,rfl⟩ := batch_mem hy
        exact E.copy_pure lt i
      · exact all _ hy
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact ⟨t,by simp,batch_mem hy⟩
      · obtain ⟨z,hz,rest⟩ := mem y hy
        exact ⟨z,List.mem_cons_of_mem _ hz,rest⟩

theorem copy_contradiction {N : Nat} {v : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb (p+1) l) (light : Light r l) (len : N = p+l.length)
    (run : Run sz Emb 1 v) (free : ∀ x ∈ v, ¬ Pure c x)
    (large : factor r * (p+5) ≤ 1+v.length) : False := by
  obtain ⟨E⟩ := codec_exists c r
  have space : factor r * (p+1) + 4*factor r ≤ 1+v.length := by
    rw [Nat.mul_add] at large ⊢; omega
  obtain ⟨m,hm,lm,pm,_⟩ := E.batches h light space
  have both := run.append hm (fun x hx y hy e => free _ hx ((pm _ hy).down e))
  have := hn.bound both
  rw [List.length_append,lm] at this
  have h1 := Nat.mul_le_mul_right (p+5) (factor_pos r)
  have h2 := Nat.mul_le_mul_right l.length (factor_pos r)
  rw [Nat.one_mul] at h1 h2
  omega

theorem factor_bound (p : Nat) (hp : 1 ≤ p) :
    factor (3*p)*(p+5) ≤ 2^(13*p+10) := by
  have e : 100*(p+5) ≤ 2^(p+10) := by
    rw [Nat.pow_add]; have : p < 2^p := Nat.lt_two_pow_self; omega
  unfold factor
  rw [show 13*p+10 = 4*(3*p)+(p+10) by omega,Nat.pow_add,
    Nat.mul_comm 100,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

theorem small_factor (p : Nat) (hp : 1 ≤ p) (small : p < 10^16) :
    factor (3*p)*(p+5) ≤ tower 6 := by
  apply Nat.le_trans (factor_bound p hp)
  rw [tower]
  apply exp_mono
  have e : 2^60 ≤ tower 5 := exp_mono (show 60 ≤ tower 4 by decide)
  omega

theorem large_factor (p : Nat) (hp : 10^16 ≤ p) :
    factor (3*p)*(p+5) ≤ 2^(p^3) := by
  apply Nat.le_trans (factor_bound p (by omega))
  apply exp_mono
  have h1 := Nat.mul_le_mul_left p (show 23 ≤ p by omega)
  have h2 := Nat.mul_le_mul_left (p*p) (show 1 ≤ p by omega)
  rw [Nat.mul_one] at h2
  rw [Nat.pow_succ,Nat.pow_two]; omega

end Tree3.Binary
end

-- Tree3/Start.lean
section

namespace Tree3.Binary
open RT Comb

variable {a b c : Color} {x y : RT}

def Absent (c : Color) (t : RT) := ¬ Emb (leaf c) t

theorem absent_node {l : List RT} (ne : a ≠ b) (hl : All (Absent a) l) :
    Absent a (node b l) := by
  intro h
  rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨e,_⟩
  · exact hl t ht e
  · exact ne e

theorem absent_leaf (ne : a ≠ b) : Absent a (leaf b) := absent_node ne (by simp [All])

theorem absent_up (ne : a ≠ b) (h : Absent a x) : Absent a (up b x) :=
  absent_node ne (by simpa [All] using h)

theorem absent_pair (ne : a ≠ b) (h : Absent a x) (k : Absent a y) :
    Absent a (pair b x y) := absent_node ne (by simp [All,h,k])

theorem Pure.absent (hy : Pure b y) (ne : a ≠ b) : Absent a y := by
  obtain ⟨n,e⟩ := hy
  have h : Absent a (perfect b n) := by
    clear e
    induction n with
    | zero => exact absent_leaf ne
    | succ n ih => exact absent_pair ne ih ih
  exact fun he => h (he.trans e)

def star (b : Color) (n : Nat) := node b (List.replicate n (leaf b))

theorem star_size (b : Color) (n : Nat) : sz (star b n) = n+1 := by
  rw [star,sz]
  have aux : forestSize (List.replicate n (leaf b)) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,forestSize,ih,show sz (leaf b) = 1 by rfl,Nat.add_comm]
  rw [aux]

theorem star_absent (ne : a ≠ b) (n : Nat) : Absent a (star b n) := by
  apply absent_node ne
  intro t ht
  have eq := (List.mem_replicate.mp ht).2
  rw [eq]; exact absent_leaf ne

theorem star_not_K {n : Nat} (hn : 3 ≤ n) (h : K b y) : ¬ Emb (star b n) y := by
  intro e
  have bound : ∀ {d l}, Fig b d (node b l) → l.length ≤ 2 := by
    intro d l fig; cases fig <;> simp
  have := bound ((K_fig h).down e)
  rw [List.length_replicate] at this; omega

private theorem size_no (h : sz y < sz x) : ¬ Emb x y := fun e => Nat.not_le_of_gt h e.size_le

private theorem cb_up (u : Color) (t : RT)
    (h : ¬ Emb (up c (leaf b)) t) (huc : u ≠ c) :
    ¬ Emb (up c (leaf b)) (up u t) := by
  intro e
  rcases Emb.node_iff.mp e with ⟨x,hx,ex⟩|⟨ec,_⟩
  · simp at hx; subst x; exact h ex
  · exact huc ec.symm

private theorem fork_up_no {tColor : Color} :
    ¬ Emb (pair b (leaf c) (leaf c)) (up b (up tColor (leaf c))) := by
  intro e
  rcases Emb.node_iff.mp e with ⟨u,hu,he⟩|⟨_,f,inj,_⟩
  · simp at hu; subst u
    exact size_no (x := pair b (leaf c) (leaf c)) (y := up tColor (leaf c)) (show 2 < 3 by decide) he
  · have := slot_length f inj; simp at this

def opening (a b c : Color) :=
  [leaf a, up c (leaf b), pair b (leaf c) (leaf c), up b (up c (leaf c)),up b (up b (leaf c))]

theorem opening_run (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Run sz Emb 1 (opening a b c) := by
  have ll : ¬ Emb (up c (leaf b)) (leaf c) := size_no (show 1 < 2 by decide)
  have cc : Absent b (up c (leaf c)) := absent_up bc (absent_leaf bc)
  have cbcc : ¬ Emb (up c (leaf b)) (up c (leaf c)) := fun h => cc ((sub_up _ _).trans h)
  have first : ∀ z ∈ [up c (leaf b),pair b (leaf c) (leaf c),up b (up c (leaf c)),up b (up b (leaf c))],
      ¬ Emb (leaf a) z := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact absent_up ac (absent_leaf ab)
    · exact absent_pair ab (absent_leaf ac) (absent_leaf ac)
    · exact absent_up ab (absent_up ac (absent_leaf ac))
    · exact absent_up ab (absent_up ab (absent_leaf ac))
  refine .cons (Nat.le_refl 1) first (.cons (Nat.le_refl 2) ?_
    (.cons (Nat.le_refl 3) ?_ (.cons (show 3 ≤ 4 by decide) ?_ (.cons
      (show 3 ≤ 5 by decide) (by simp) .nil))))
  · intro z hz; simp at hz
    rcases hz with rfl|rfl|rfl
    · intro e
      rcases Emb.node_iff.mp e with ⟨t,ht,he⟩|⟨eq,_⟩
      · simp at ht; subst t; exact ll he
      · exact bc eq.symm
    · exact cb_up b _ cbcc bc
    · exact cb_up b _ (cb_up b _ ll bc) bc
  · intro z hz; simp at hz
    rcases hz with rfl|rfl <;> exact fork_up_no
  · intro z hz; simp at hz; subst z
    intro e
    have e' : Emb (up c (leaf c)) (up b (leaf c)) := up_iff.mp e
    exact cb_up (b := c) b (leaf c) (size_no (show 1 < 2 by decide)) bc e'

private theorem opening_free (ac : a ≠ c) (bc : b ≠ c) :
    ∀ z ∈ opening a b c, ¬ Pure c z := by
  intro z hz hp
  simp [opening] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact hp.absent ac (.refl _)
  · exact hp.absent bc (sub_up _ _)
  · exact hp.absent bc (leaf_node _ _)
  · exact hp.absent bc (leaf_node _ _)
  · exact hp.absent bc (leaf_node _ _)

theorem start (c : Color) :
    ∃ v, Run sz Emb 1 v ∧ (∀ t ∈ v, ¬ Pure c t) ∧ tower 6 ≤ 1+v.length := by
  obtain ⟨a,b,ab,ac,bc⟩ := (show ∀ c : Color, ∃ a b : Color, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) c
  let stars := [star b 5,star b 4,star b 3]
  have sr : Run sz Emb 6 stars := by
    refine .cons (by rw [star_size]; decide) ?_ (.cons (by rw [star_size]; decide) ?_
      (.cons (by rw [star_size]; decide) (by simp) .nil))
    · intro y hy; simp at hy
      rcases hy with rfl|rfl <;> exact size_no (by rw [star_size,star_size]; decide)
    · intro y hy; simp at hy; subst y
      exact size_no (by rw [star_size,star_size]; decide)
  obtain ⟨l,hl,kt,eq⟩ := two_lower b (show 5 ≤ 9 by decide)
  have late : Run sz Emb 6 (stars++l) := by
    apply sr.append hl
    intro x hx y hy
    simp [stars] at hx
    rcases hx with rfl|rfl|rfl <;> exact star_not_K (by decide) (.inl (kt _ hy))
  have any (t : RT) (ht : t ∈ stars++l) :
      Absent a t ∧ Absent c t ∧ Emb (leaf b) t := by
    rcases List.mem_append.mp ht with ht|ht
    · simp [stars] at ht
      rcases ht with rfl|rfl|rfl <;> exact
        ⟨star_absent ab _,star_absent (Ne.symm bc) _,leaf_node _ _⟩
    · have hp := of_world (K_world (c := b) (.inl (kt _ ht)))
      obtain ⟨p,rfl⟩ := kt _ ht
      exact ⟨hp.absent ab,hp.absent (Ne.symm bc),
        (leaf_node _ _).trans (sub_wrap b (p 0) (fork b (one b (p 1,p 2))))⟩
  have join := (opening_run ab ac bc).append (t := stars++l) late (by
    intro x hx y hy e
    obtain ⟨na,nc,_⟩ := any _ hy
    simp [opening] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact na e
    · exact nc ((leaf_node _ _).trans e)
    · exact nc ((pair_l _ _ _).trans e)
    · exact nc ((sub_up _ _).trans ((sub_up _ _).trans e))
    · exact nc ((sub_up _ _).trans ((sub_up _ _).trans e)))
  refine ⟨_,join,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact opening_free ac bc _ hz
    · exact fun hp => hp.absent bc (any _ hz).2.2
  · rw [List.length_append,List.length_append,show (opening a b c).length = 5 by rfl,
        show stars.length = 3 by rfl]
    rw [show 9-3 = 6 by decide] at eq
    omega
end Tree3.Binary
end

-- Tree3/Visits.lean
section

namespace Tree3
open RT Binary Comb

def Seen (P : Color → RT → Prop) (v : List RT) := ∀ c, ∃ y ∈ v, P c y

structure Visit (P : Color → RT → Prop) (seq : List RT) where
  c : Color
  u : List RT
  x : RT
  l : List RT
  eq : seq = u++x::l
  free : ∀ y ∈ u, ¬ P c y
  first : P c x
  seen : Seen P (u++[x])
  earliest : ∀ v w, seq = v++w → Seen P v → 1+u.length ≤ v.length

variable {P : Color → RT → Prop} {seq : List RT} {N : Nat}

theorem visit_exists (all : Seen P seq) : Nonempty (Visit P seq) := by
  let ok := fun n => ∃ v w, seq = v++w ∧ Seen P v ∧ v.length = n
  obtain ⟨n,⟨v,l,e,hs,rfl⟩,mn⟩ := least_witness ok ⟨_,seq,[],by simp,all,rfl⟩
  rcases List.eq_nil_or_concat v with rfl|⟨u,x,eq⟩
  · obtain ⟨_,hm,_⟩ := hs 0; simp at hm
  rw [List.concat_eq_append] at eq
  subst v
  rw [List.append_assoc] at e
  have first (v w) (h : seq = v++w) (s : Seen P v) : 1+u.length ≤ v.length := by
    have b := mn _ ⟨v,w,h,s,rfl⟩
    simp only [List.length_append,List.length_singleton] at b; omega
  have no : ¬ Seen P u := fun h => by have := first _ _ e h; omega
  obtain ⟨c,hc⟩ := Classical.not_forall.mp no
  obtain ⟨y,hy,py⟩ := hs c
  rcases List.mem_append.mp hy with hy|hy
  · exact False.elim (hc ⟨_,hy,py⟩)
  rw [List.mem_singleton] at hy; subst y
  exact ⟨⟨c,u,x,l,e,fun _ hm hp => hc ⟨_,hm,hp⟩,py,hs,first⟩⟩

namespace Visit
variable (v : Visit P seq)
def pos := 1+v.u.length

theorem whole : seq = (v.u++[v.x])++v.l := by rw [List.append_assoc]; exact v.eq

theorem prefix_run (h : Run sz Emb 1 seq) : Run sz Emb 1 v.u := by
  rw [v.eq] at h; exact h.split.1

theorem suffix_run (h : Run sz Emb 1 seq) : Run sz Emb (v.pos+1) v.l := by
  rw [v.eq] at h; exact h.split.2.1.uncons.2.2

theorem len (v : Visit P seq) : seq.length = v.pos+v.l.length := by
  rw [congrArg List.length v.eq,List.length_append,List.length_cons]; unfold pos; omega

theorem bans (h : Run sz Emb 1 seq) (c : Color) :
    ∃ y, P c y ∧ sz y ≤ v.pos ∧ ∀ z ∈ v.l, ¬ Emb y z := by
  rw [v.whole] at h
  obtain ⟨y,hy,py⟩ := v.seen c
  refine ⟨_,py,?_,h.split.2.2 _ hy⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have := (Run.iff_indices.mp h.split.1).1 j hj
  rw [List.length_append,List.length_singleton] at hj; unfold pos; omega

theorem suffix_subset (v : Visit P seq) {Q} (w : Visit Q seq) (le : v.pos ≤ w.pos) :
    w.l ⊆ v.l := by
  have sub : v.l <:+ seq := ⟨_,v.whole.symm⟩
  have sub' : w.l <:+ seq := ⟨_,w.whole.symm⟩
  have eq : w.l = v.l.drop (w.pos-v.pos) := by
    have a := List.suffix_iff_eq_drop.mp sub
    have b := List.suffix_iff_eq_drop.mp sub'
    rw [a,List.drop_drop,show seq.length-v.l.length+(w.pos-v.pos) =
      seq.length-w.l.length by have := v.len; have := w.len; omega,← b]
  rw [eq]; exact List.drop_subset _ _
end Visit

namespace Binary
variable (v : Visit Pure seq)

theorem after_rank (h : Run sz Emb 1 seq) : Light (3*v.pos) v.l := by
  intro y hy
  apply rank_bound
  intro c
  obtain ⟨x,hx,hb,no⟩ := v.bans h c
  exact ⟨x,hx,hb,no y hy⟩

theorem early_impossible (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N)
    (v : Visit Pure seq) : 10^16 ≤ v.pos := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨w,run,free,big⟩ := start v.c
  have sp := small_factor _ (show 1 ≤ v.pos by unfold Visit.pos; omega) small
  exact copy_contradiction hn (v.suffix_run h) (after_rank v h) (eq.symm.trans v.len)
    run free (Nat.le_trans sp big)

theorem barred (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N)
    (v : Visit Pure seq) {y : RT} (hy : y ∈ v.l) :
    ¬ TripleAt v.pos (fun t => ¬ Pure v.c t) y := by
  intro ex
  have big := early_impossible hn h eq v
  have safe : ∀ z ∈ v.u, ¬ Emb z y := by
    rw [v.eq] at h
    exact fun _ hz => h.split.2.2 _ hz _ (List.mem_cons_of_mem _ hy)
  obtain ⟨l,run,free,len⟩ := ex.grow big (v.prefix_run h) rfl safe
  have out : ∀ z ∈ v.u++l, ¬ Pure v.c z := by
    intro z hz; exact (List.mem_append.mp hz).elim (v.free _) (free _)
  have le : factor (3*v.pos)*(v.pos+5) ≤ 1+(v.u++l).length := by
    rw [List.length_append,← Nat.add_assoc]
    exact Nat.le_trans (large_factor _ big) len
  exact copy_contradiction hn (v.suffix_run h) (after_rank v h) (eq.symm.trans v.len)
    run out le
end Binary

theorem TripleAt.weaken {p q : Nat} {D : RT → Prop} {x : RT}
    (h : TripleAt q D x) (le : p ≤ q) : TripleAt p D x := by
  obtain ⟨f,g,a,b,c⟩ := h
  exact ⟨f,g,⟨a.outside,a.size,a.desc,fun _ _ hs => a.back _ _ (Nat.le_trans hs le)⟩,
    ⟨b.outside,b.size,b.desc,fun _ _ hs => b.back _ _ (Nat.le_trans hs le)⟩,c⟩

theorem visits_ordered (v : Visit Pure seq) (w : Visit World seq) : v.pos ≤ w.pos := by
  have s : Seen Pure (w.u++[w.x]) := by
    intro c
    obtain ⟨x,hx,h⟩ := w.seen c
    exact ⟨_,hx,of_world h⟩
  have le := v.earliest _ _ w.whole s
  rw [List.length_append,List.length_singleton] at le
  unfold Visit.pos; omega

theorem visits_exist (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N) :
    Nonempty (Visit Pure seq) ∧ Nonempty (Visit World seq) :=
  ⟨visit_exists (fun c => ⟨_,hn.has_leaf h eq c,pure_leaf c⟩),
   visit_exists (fun c => ⟨_,hn.has_leaf h eq c,0,.tip⟩)⟩

end Tree3
end

-- Tree3/Reduction.lean
section

namespace Tree3
open RT Comb Binary Records

private theorem singleton_of_small {t : RT} (h : sz t ≤ 1) : ∃ c, t = leaf c := by
  cases t with
  | node c l =>
    have := length_le_size l
    rw [sz] at h
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact ⟨_,rfl⟩

private theorem two_of_small {t : RT} {a : Color} (h : sz t ≤ 2) (no : Absent a t) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ Emb t (up b (leaf c)) := by
  cases t with
  | node b l =>
    have ne : b ≠ a := by rintro rfl; exact no (leaf_node _ _)
    have hl := length_le_size l
    rw [sz] at h
    match l with
    | [] => exact ⟨b,b,ne,ne,leaf_node _ _⟩
    | [x] =>
      rw [forestSize] at h
      obtain ⟨c,rfl⟩ := singleton_of_small (t := x) (by omega)
      exact ⟨b,c,ne,by rintro rfl; exact no (sub_up _ _),.refl _⟩
    | _::_::_ => simp only [List.length_cons] at hl; omega

/-- The first two positions suffice to exclude one color and one two-letter
pattern on each remaining branch. A singleton at position two also suffices. -/
theorem early_bans {u l : List RT} (hu : 2 ≤ u.length) (h : Run sz Emb 1 (u++l)) :
    ∃ a b c, b ≠ a ∧ c ≠ a ∧ ∀ t ∈ l, Absent a t ∧ ¬ Emb (up b (leaf c)) t := by
  obtain ⟨run,_,no⟩ := h.split
  have h0 : 0 < u.length := by omega
  have h1 : 1 < u.length := by omega
  obtain ⟨a,ha⟩ := singleton_of_small ((Run.iff_indices.mp run).1 0 h0)
  have ban := List.pairwise_iff_getElem.mp run.pairwise 0 1 h0 h1 (by decide)
  rw [ha] at ban
  obtain ⟨b,c,nb,nc,he⟩ := two_of_small ((Run.iff_indices.mp run).1 1 h1) (a := a) ban
  refine ⟨a,b,c,nb,nc,?_⟩
  intro t ht
  have e := no _ (List.getElem_mem h0) _ ht
  rw [ha] at e
  exact ⟨e,fun k => no _ (List.getElem_mem h1) _ ht (he.trans k)⟩

/-- Local restrictions obtained from a longest sequence. All the hypotheses
refer to the remaining finite list, not to a maximum or a residue. -/
structure Restrictions (s : Nat) (l : List RT) : Prop where
  large : 10^16 ≤ s
  path : ∃ a b c, b ≠ a ∧ c ≠ a ∧ ∀ t ∈ l, Absent a t ∧ ¬ Emb (up b (leaf c)) t
  combs : ∀ c, ∃ y, World c y ∧ sz y ≤ s ∧ ∀ t ∈ l, ¬ Emb y t
  binary : ∃ γ, ∀ t ∈ l, ¬ TripleAt s (fun z => ¬ Pure γ z) t

theorem restricted_suffix {N : Nat} {seq : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb 1 seq) (eq : seq.length = N) (w : Visit World seq) :
    Restrictions w.pos w.l := by
  obtain ⟨⟨v⟩,_⟩ := visits_exist hn h eq
  have le := visits_ordered v w
  have big := Nat.le_trans (early_impossible hn h eq v) le
  refine ⟨big,?_,w.bans h,⟨v.c,?_⟩⟩
  · rw [w.whole] at h
    apply early_bans _ h
    rw [List.length_append,List.length_singleton]
    unfold Visit.pos at big; omega
  · intro t ht tri
    exact barred hn h eq v (v.suffix_subset w le ht) (tri.weaken le)

/-- The coding statement used in the reduction. Local constructs the code
from the two extraction results proved in Extract. -/
def SkeletonGoal : Prop :=
  ∀ s l, Restrictions s l → ∀ c : Color,
    ∃ (d : Nat) (C : Code d), 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧ Extraction C c s l

theorem seed_of_skeleton (H : SkeletonGoal) : SeedGoal := by
  intro N hn
  obtain ⟨seq,h,eq⟩ := reach_iff.mp hn.1
  obtain ⟨_,⟨w⟩⟩ := visits_exist hn h eq
  have rest := restricted_suffix hn h eq w
  obtain ⟨d,C,hd,bd,ex⟩ := H _ _ rest w.c
  rw [w.eq] at h eq
  exact ⟨w.c,w.u,w.x,w.l,d,C,h,eq,w.free,w.first,rest.large,hd,bd,ex⟩

theorem shape_of_skeleton (H : SkeletonGoal) : ShapeGoal :=
  shape_of_seedGoal (seed_of_skeleton H)

theorem digits_of_skeleton (H : SkeletonGoal) : TREE3 % (10^100) = C :=
  digits_of_seed (seed_of_skeleton H TREE3 tree3_spec)

theorem final_of_skeleton (H : SkeletonGoal) : FinalGoal :=
  final_of_seedGoal (seed_of_skeleton H)

end Tree3
end

-- Tree3/Compress.lean
section
namespace Tree3

open RT Binary Comb

/-- Every observation with at most s vertices in x is also present in y. -/
def Fits (s : Nat) (x y : RT) := ∀ z, sz z ≤ s → Emb z x → Emb z y

namespace Fits
variable {s n m : Nat} {a b x y z : RT} {c : Color}

theorem of_emb (e : Emb x y) : Fits s x y := fun _ _ h => h.trans e

theorem trans (h : Fits s x y) (k : Fits s y z) : Fits s x z :=
  fun w hw e => k w hw (h w hw e)

theorem root {l t : List RT} (h : Matches (Fits s) l t) :
    Fits s (node c l) (node c t) := by
  obtain ⟨g,hg,sub⟩ := h
  intro w hw e
  cases w with
  | node d m =>
    rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
      exact .down (List.get_mem _ (g i)) (sub i _ hw he)
    · refine .root (fun i => g (f i)) (fun _ _ h => hf (hg h)) ?_
      intro i
      have lt := child_lt (y := node d m) (List.get_mem _ i)
      exact sub _ _ (by omega) (le i)

theorem pair_mono (h : Fits s x y) (k : Fits s a b) : Fits s (pair c x a) (pair c y b) :=
  root (Matches.cons h (Matches.cons k (Matches.nil _)))

theorem wrap_mono (h : Fits s x y) (n : Nat) : Fits s (wrap c n x) (wrap c n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact root (Matches.cons ih (Matches.nil _))

theorem wrap_cut (s n : Nat) (c : Color) (x : RT) : Fits s (wrap c n x) (wrap c s x) := by
  induction s generalizing n with
  | zero =>
    intro z hz; have := sz_pos z; omega
  | succ s ih =>
    induction n with
    | zero => exact of_emb (sub_wrap _ _ _)
    | succ n inner =>
      intro z hz e
      cases z with
      | node d l =>
        rcases Emb.node_iff.mp (show Emb (node d l) (up c (wrap c n x)) from e) with
          ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
        · simp at hy; subst y; exact inner _ hz he
        · have len := slot_length f hf
          match l with
          | [] => exact leaf_node _ _
          | [a] =>
            have he := le 0
            rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at he
            have hl := child_lt (y := node d [a]) (x := a) (by simp [kids])
            exact up_iff.mpr (ih n a (by omega) he)
          | _::_::_ => simp at len

private theorem redirect {k : Nat} (h : k ≤ s) (t : List RT) (x : RT)
    (f : Fin k → Fin (List.replicate n x ++ t).length) (hf : Function.Injective f) :
    ∃ g : Fin k → Fin (List.replicate s x ++ t).length, Function.Injective g ∧
      ∀ i, (List.replicate n x ++ t).get (f i) = (List.replicate s x ++ t).get (g i) := by
  let g (i : Fin k) : Fin (List.replicate s x ++ t).length :=
    ⟨if (f i).val < n then i.val else s+((f i).val-n), by
      have lt := (f i).isLt
      simp only [List.length_append,List.length_replicate] at lt ⊢
      split <;> omega⟩
  refine ⟨g,?_,?_⟩
  · intro i j eq
    have ev := congrArg Fin.val eq
    simp only [g] at ev
    split at ev <;> split at ev
    · exact Fin.ext ev
    · omega
    · omega
    · exact hf (Fin.ext (by omega))
  · intro i
    rw [List.get_eq_getElem,List.get_eq_getElem]
    by_cases lt : (f i).val < n
    · have small : (g i).val < s := by simp [g,lt]; omega
      rw [List.getElem_append_left (by simpa using lt),List.getElem_replicate,
        List.getElem_append_left (by simpa using small),List.getElem_replicate]
    · have big : s ≤ (g i).val := by simp [g,lt]
      rw [List.getElem_append_right (by simp; omega),List.getElem_append_right (by simpa using big)]
      simp [g,lt]

theorem repeat_cut (s n : Nat) (c : Color) (x : RT) (t : List RT) :
    Fits s (node c (List.replicate n x ++ t)) (node c (List.replicate s x ++ t)) := by
  intro z hz e
  have pos := sz_pos z
  cases z with
  | node d m =>
    rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
    · apply Emb.down _ he
      change y ∈ _ ++ t
      rcases List.mem_append.mp hy with hy|hy
      · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,(List.mem_replicate.mp hy).2⟩)
      · exact List.mem_append_right _ hy
    · have bound := length_le_size m
      rw [sz] at hz
      obtain ⟨g,hg,eq⟩ := redirect (s := s) (by omega) t x f hf
      exact .root g hg (fun i => (eq i) ▸ le i)

theorem repeat_middle (s n : Nat) (c : Color) (x : RT) (l t : List RT) :
    Fits s (node c (l++List.replicate n x++t)) (node c (l++List.replicate s x++t)) := by
  have h (k) : (l++List.replicate k x++t).Perm (List.replicate k x++(l++t)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right t
  exact (of_emb (perm_emb _ (h n))).trans
    ((repeat_cut s n c x (l++t)).trans (of_emb (perm_emb _ (h s).symm)))
end Fits
end Tree3
end

-- Tree3/Arms.lean
section

namespace Tree3
open RT Binary Comb Grid

namespace Arms
structure Arm where
  top : RT
  mid : RT
  bot : RT
  ht : sz top = 3
  hm : sz mid = 2
  hb : sz bot = 1
  em : Emb mid top
  eb : Emb bot mid

theorem arm_of_three {a : RT} (h : sz a = 3) : ∃ A : Arm, A.top = a := by
  obtain ⟨b,be,bs⟩ := drop_one (t := a) (by omega)
  obtain ⟨d,de,ds⟩ := drop_one (t := b) (by omega)
  exact ⟨⟨a,b,d,h,by omega,by omega,be,de⟩,rfl⟩

variable {c : Color} {s : Nat} {t : RT}

def arms (A : Arm) (k : Nat) (p : Pair) :=
  List.replicate k A.top ++ List.replicate p.1 A.mid ++ List.replicate (p.2+5) A.bot
def make (A : Arm) (c : Color) (k : Nat) (p : Pair) := node c (arms A k p)

theorem parts (A : Arm) (k : Nat) (p : Pair) {u : RT} (h : u ∈ arms A k p) :
    Emb u A.top := by
  simp only [arms,List.mem_append,List.mem_replicate] at h
  rcases h with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact .refl _
  · exact A.em
  · exact A.eb.trans A.em

theorem arms_len (A : Arm) (k : Nat) (p : Pair) : (arms A k p).length = k+p.1+(p.2+5) := by
  simp [arms,Nat.add_assoc]

theorem make_cost (A : Arm) (c : Color) (k : Nat) (p : Pair) :
    sz (make A c k p) = 3*k+2*p.1+p.2+6 := by
  have sum (m : Nat) (x : RT) : ((List.replicate m x).map sz).sum = m*sz x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [make,sz,forest_sum]
  simp only [arms,List.map_append,List.sum_append,sum,A.ht,A.hm,A.hb]
  omega

private theorem abundance (k : Nat) {u v : List RT} (e : Matches Emb u v) :
    (u.map (fun t => if k ≤ sz t then 1 else 0)).sum ≤
    (v.map (fun t => if k ≤ sz t then 1 else 0)).sum := by
  obtain ⟨f,inj,sub⟩ := e
  apply slot_sum f inj
  intro i
  have h := (sub i).size_le
  split <;> split <;> omega

theorem make_order (A : Arm) {i j : Nat} {p q : Pair}
    (e : Emb (make A c i p) (make A c j q)) :
    i ≤ j ∧ i+p.1 ≤ j+q.1 ∧ i+p.1+p.2 ≤ j+q.1+q.2 := by
  rcases Emb.node_iff.mp e with ⟨t,ht,he⟩|⟨_,m⟩
  · have h := he.trans (parts A j q ht)
    have bad : sz (make A c i p) ≤ sz A.top := h.size_le
    rw [make_cost,A.ht] at bad; omega
  · have high := abundance 3 m
    have mid := abundance 2 m
    obtain ⟨f,inj,_⟩ := m
    have len := slot_length f inj
    have counts (k n : Nat) (x : RT) :
        ((List.replicate n x).map (fun t => if k ≤ sz t then 1 else 0)).sum =
          if k ≤ sz x then n else 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ,List.map_cons,List.sum_cons,ih]
        split <;> omega
    simp only [arms,List.map_append,List.sum_append,counts,A.ht,A.hm,A.hb] at high mid
    rw [arms_len,arms_len] at len
    simp at high mid; omega

theorem make_out (A : Arm) (c γ : Color) (k : Nat) (p : Pair) :
    ¬ Pure γ (make A c k p) := by
  rintro ⟨n,h⟩
  induction n with
  | zero =>
    have hs := h.size_le
    rw [make_cost,show sz (perfect γ 0) = 1 by rfl] at hs; omega
  | succ n ih =>
    rcases Emb.node_iff.mp h with ⟨x,hx,ex⟩|⟨_,f,hf,_⟩
    · simp at hx; subst x; exact ih ex
    · have len := slot_length f hf
      rw [arms_len] at len; simp at len; omega

theorem make_fits (A : Arm) (c : Color) (s k : Nat) (p : Pair) :
    Fits s (make A c k p) (node c (List.replicate s A.top)) := by
  intro u hu e
  have pos := sz_pos u
  cases u with
  | node d l =>
    rcases Emb.node_iff.mp e with ⟨x,hx,ex⟩|⟨rfl,f,hf,sub⟩
    · exact .down (show A.top ∈ List.replicate s A.top from
        List.mem_replicate.mpr ⟨by omega,rfl⟩) (ex.trans (parts _ _ _ hx))
    · have len := length_le_size l
      rw [sz] at hu
      let g : Fin l.length → Fin (List.replicate s A.top).length :=
        fun i => ⟨i.val,by rw [List.length_replicate]; omega⟩
      refine .root g (fun _ _ he => Fin.ext (congrArg Fin.val he : (g _).val = (g _).val)) ?_
      intro i
      rw [List.get_eq_getElem (l := List.replicate s A.top),List.getElem_replicate]
      exact (sub i).trans (parts _ _ _ (List.get_mem _ _))

theorem triple (γ : Color) (A : Arm) (h : Emb (node c (List.replicate s A.top)) t) :
    TripleAt s (fun z => ¬ Pure γ z) t := by
  have fam (i : Nat) (hi : i ≤ 1) : Family s (fun z => ¬ Pure γ z) t (make A c i) := by
    refine ⟨make_out A c γ i,?_,?_,?_⟩
    · intro p; rw [make_cost]; omega
    · intro p q bad e; have := make_order A e; omega
    · intro p z hz e; exact (make_fits A c s i p _ hz e).trans h
  exact ⟨_,_,fam 1 (by decide),fam 0 (by decide),fun _ _ e => by have := make_order A e; omega⟩

end Arms
end Tree3
end

-- Tree3/Degree.lean
section

namespace Tree3
open RT Comb Binary
namespace Arms

theorem three_small {t : RT} (h : 3 ≤ sz t) : ∃ x ∈ pool 3, sz x = 3 ∧ Emb x t := by
  by_cases e : sz t = 3
  · exact ⟨_,mem_pool (Nat.le_of_eq e),e,.refl _⟩
  obtain ⟨y,hy,ey⟩ := drop_one (t := t) (by omega)
  obtain ⟨x,hx,eq,ex⟩ := three_small (t := y) (by omega)
  exact ⟨x,hx,eq,ex.trans hy⟩
termination_by sz t
decreasing_by omega

open Classical in
noncomputable def supports (x : RT) (l : List RT) :=
  l.filter (fun t => decide (sz x = 3 ∧ Emb x t))

theorem supports_match (x : RT) (n : Nat) (l : List RT)
    (hn : n ≤ (supports x l).length) : Matches Emb (List.replicate n x) l := by
  induction l generalizing n with
  | nil =>
    simp [supports] at hn
    subst n; exact Matches.nil _
  | cons a l ih =>
    classical
    by_cases ha : sz x = 3 ∧ Emb x a
    · cases n with
      | zero => exact Matches.nil _
      | succ n =>
        have e : supports x (a::l) = a::supports x l := by simp [supports,ha]
        rw [e,List.length_cons] at hn
        rw [List.replicate_succ]
        exact .cons ha.2 (ih n (by omega))
    · have e : supports x (a::l) = supports x l := by simp [supports,ha]
      rw [e] at hn
      exact .skip _ (ih n hn)

def largeChildren (l : List RT) := l.filter (fun t => decide (3 ≤ sz t))

private theorem count_union {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] <;> omega

open Classical in
private theorem count_cover (l : List RT) (s : Nat) (pool' : List RT)
    (bound : ∀ x ∈ pool', (supports x l).length ≤ s) :
    (l.filter (fun t => decide (∃ x ∈ pool', sz x = 3 ∧ Emb x t))).length ≤ pool'.length*s := by
  classical
  induction pool' with
  | nil => simp
  | cons x xs ih =>
    have h := bound _ (List.mem_cons_self)
    have le := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    let p := fun t => decide (sz x = 3 ∧ Emb x t)
    let q := fun t => decide (∃ y ∈ xs, sz y = 3 ∧ Emb y t)
    have e : (fun t => decide (∃ y ∈ x::xs, sz y = 3 ∧ Emb y t)) =
        (fun t => p t || q t) := by
      funext t; simp [p,q]
    rw [e,List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (count_union l p q)
    change (supports x l).length + _ ≤ _
    exact Nat.le_trans (Nat.add_le_add h le) (Nat.le_of_eq (Nat.add_comm _ _))

theorem child_bound {l : List RT} {s : Nat} {t : RT} {γ c : Color}
    (ht : ¬ TripleAt s (fun z => ¬ Pure γ z) t)
    (e : Emb (node c l) t) :
    (largeChildren l).length ≤ 471*s := by
  classical
  have small (x) (_ : x ∈ pool 3) : (supports x l).length ≤ s := by
    by_cases sx : sz x = 3
    · apply Nat.le_of_not_gt
      intro gt
      obtain ⟨A,rfl⟩ := arm_of_three sx
      exact ht (triple γ A ((root_emb (supports_match _ s l (Nat.le_of_lt gt))).trans e))
    · have emp : supports x l = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [supports,sx])
      rw [emp]; exact Nat.zero_le _
  have e' : largeChildren l =
      l.filter (fun t => decide (∃ x ∈ pool 3, sz x = 3 ∧ Emb x t)) := by
    unfold largeChildren
    congr 1
    funext t
    by_cases h : 3 ≤ sz t
    · simp [h,three_small h]
    · have no : ¬ ∃ x ∈ pool 3, sz x = 3 ∧ Emb x t := by
        rintro ⟨x,_,eq,he⟩; have := he.size_le; omega
      simp [no,h]
  rw [e']
  have b := count_cover l s _ small
  rw [show (pool 3).length = 471 by decide +kernel] at b
  exact b

end Arms

/-- A bound at every vertex, also valid for embedded subtrees. -/
def FewLarge (s : Nat) (t : RT) := ∀ c l, Emb (node c l) t →
  (Arms.largeChildren l).length ≤ 471*s

theorem Restrictions.degree {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, FewLarge s t := by
  obtain ⟨γ,ban⟩ := h.binary
  exact fun t ht _ _ he => Arms.child_bound (ban t ht) he
end Tree3
end

-- Tree3/Brush.lean
section
namespace Tree3
open RT Comb Binary Grid

def paint (c : Color) : RT → RT
  | node _ l => node c (l.map (paint c))

theorem Emb.paint_mono {a b : RT} (e : Emb a b) (c : Color) : Emb (paint c a) (paint c b) := by
  induction e with
  | @down x y z mem _ ih =>
    cases z with
    | node d l =>
      rw [paint]
      exact .down (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
  | @root d l m f inj _ ih =>
    rw [paint,paint]
    let g (i : Fin (l.map (paint c)).length) : Fin (m.map (paint c)).length :=
      (f (i.cast (List.length_map _))).cast (List.length_map _).symm
    refine .root g ?_ ?_
    · intro i j he
      have hev := congrArg Fin.val he
      have eq := inj (Fin.ext hev)
      have ev := congrArg Fin.val eq
      exact Fin.ext ev
    · intro i
      simp only [List.get_eq_getElem,List.getElem_map]
      exact ih (i.cast (List.length_map _))

theorem paint_wrap (c : Color) (n : Nat) (x : RT) :
    paint c (wrap c n x) = wrap c n (paint c x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrap,up,paint,List.map_cons,List.map_nil,ih]

namespace Brush
def branch (c d : Color) (t : RT) := pair c (leaf d) t

def brush (c d : Color) : Nat → RT
  | 0 => leaf c
  | n+1 => branch c d (brush c d n)

def mixed (c d : Color) (k : Nat) (p : Pair) :=
  wrap c k (branch c d (wrap c p.1 (branch c d (line c p.2))))

variable {c d : Color} {m n s : Nat} {x t : RT}

theorem brush_sub (c d : Color) (le : m ≤ n) : Emb (brush c d m) (brush c d n) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (pair_r _ _ _)

theorem unroll (e : Emb t (brush c d n)) (k : Nat) :
    Emb (wrap c k t) (brush c d (n+k)) := by
  induction k with
  | zero => exact e
  | succ k ih => exact root_emb (Matches.skip _ (Matches.cons ih (Matches.nil _)))

theorem growing (c d : Color) (s : Nat) :
    Emb (mixed c d s (s,s)) (brush c d (3*s+2)) := by
  have h : Emb (line c s) (brush c d s) := by
    have u := unroll (c := c) (d := d) (n := 0) (t := leaf c) (.refl _) s
    rw [Nat.zero_add] at u; exact u
  have add {y : RT} {k : Nat} (e : Emb y (brush c d k)) :
      Emb (branch c d y) (brush c d (k+1)) := pair_mono (.refl _) e
  rw [show 3*s+2 = s+1+s+1+s by omega]
  exact unroll (add (unroll (add h) s)) s

theorem mixed_paint (c d : Color) (k : Nat) (p : Pair) :
    paint c (mixed c d k p) = two c (pt k p) := by
  simp only [mixed,branch,pair,line,paint_wrap,paint,leaf,List.map_cons,List.map_nil]
  rfl

theorem mixed_iff {i j : Nat} {p q : Pair} (e : Emb (mixed c d i p) (mixed c d j q)) :
    i ≤ j ∧ dom2 p q := by
  have h := e.paint_mono c
  rw [mixed_paint,mixed_paint] at h
  exact pt_dom.mp (two_iff.mp h)

theorem mixed_size (c d : Color) (k : Nat) (p : Pair) :
    sz (mixed c d k p) = k+p.1+p.2+5 := by
  simp only [mixed,branch,size_wrap,size_pair,size_line,show sz (leaf d) = 1 by rfl]
  omega

theorem compress (c d : Color) (s k : Nat) (p : Pair) :
    Fits s (mixed c d k p) (mixed c d s (s,s)) := by
  have step {a b : RT} (n : Nat) (f : Fits s a b) :
      Fits s (wrap c n (branch c d a)) (wrap c s (branch c d b)) :=
    (Fits.wrap_cut s n _ _).trans
      ((Fits.pair_mono (Fits.of_emb (.refl _)) f).wrap_mono _)
  exact step k (step p.1 (Fits.wrap_cut s p.2 _ _))

theorem mixed_out (γ : Color) (h : c ≠ d) (k : Nat) (p : Pair) :
    ¬ Pure γ (mixed c d k p) := by
  intro hp
  have root : Pure γ (branch c d (wrap c p.1 (branch c d (line c p.2)))) :=
    hp.down (sub_wrap _ _ _)
  by_cases eq : c = γ
  · subst γ; exact root.absent (Ne.symm h) (pair_l _ _ _)
  · exact root.absent eq (leaf_node _ _)

theorem triple (γ : Color) (ne : c ≠ d) (h : Emb (brush c d (3*s+2)) t) :
    TripleAt s (fun z => ¬ Pure γ z) t := by
  have fam (i : Nat) (hi : i ≤ 1) : Family s (fun z => ¬ Pure γ z) t (mixed c d i) := by
    refine ⟨mixed_out γ ne i,?_,?_,?_⟩
    · intro p; rw [mixed_size]; omega
    · intro p q bad e
      obtain ⟨_,a,b⟩ := mixed_iff e
      omega
    · intro p z hz e
      exact ((compress c d s i p _ hz e).trans (growing _ _ _)).trans h
  exact ⟨_,_,fam 1 (by decide),fam 0 (by decide),fun _ _ e => by have := (mixed_iff e).1; omega⟩

theorem universal {n : Nat} (h : Fig c n t) : Emb t (brush c c (sz t)) := by
  induction h with
  | tip => exact leaf_node _ _
  | @stem d t _ ih =>
    rw [show sz (up c t) = sz t+1 by simp [up,sz,forestSize]]
    exact root_emb (Matches.skip _ (Matches.cons ih (Matches.nil _)))
  | @left d t _ ih =>
    have h : Emb (fork c t) (brush c c (sz t+1)) := pair_mono (.refl _) ih
    exact h.trans (brush_sub _ _ (by rw [size_fork]; omega))
  | @right d t _ ih =>
    have h : Emb (fork c t) (brush c c (sz t+1)) := pair_mono (.refl _) ih
    apply (swap_emb _ _ _).trans (h.trans (brush_sub _ _ ?_))
    simp only [sz,forestSize,leaf]; omega

end Brush
open Brush

def NoBrush (s : Nat) (t : RT) := ∀ c d, ¬ Emb (brush c d (3*s+2)) t

theorem Restrictions.brush {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, NoBrush s t := by
  intro t ht c d e
  by_cases eq : c = d
  · subst d
    obtain ⟨y,⟨n,fig⟩,le,no⟩ := h.combs c
    exact no t ht (((universal fig).trans (brush_sub _ _ (by omega))).trans e)
  · obtain ⟨γ,ban⟩ := h.binary
    exact ban _ ht (triple γ eq e)
end Tree3
end

-- Tree3/Path.lean
section

namespace Tree3
open RT Comb Binary Brush Grid

/-- A path with n distinguished forks. At each fork one may select any
one off-path vertex as the side leaf. Unselected vertices may be skipped. -/
inductive Forks : Nat → RT → Prop where
  | stop (x : RT) : Forks 0 x
  | step {n x y c d} (e : Emb (branch c d y) x) (rest : Forks n y) : Forks (n+1) x

private def mass (a : Color → Color → Nat) := vol (fun i => vol (a i))
private def lower (a : Color → Color → Nat) (c d : Color) :=
  fun i j => if i = c ∧ j = d then a i j - 1 else a i j

private theorem lower_mass (a : Color → Color → Nat) {c d : Color} (h : 0 < a c d) :
    mass (lower a c d)+1 = mass a := by
  rcases axes c with rfl|rfl|rfl <;> rcases axes d with rfl|rfl|rfl <;>
    simp [mass,vol,lower] <;> omega

private theorem bound_forks {n : Nat} {t : RT} (h : Forks n t) (a : Color → Color → Nat)
    (ban : ∀ c d, ¬ Emb (brush c d (a c d)) t) : n ≤ mass a := by
  induction h generalizing a with
  | stop => exact Nat.zero_le _
  | @step n x y c d e rest ih =>
    have pos : 0 < a c d := by
      apply Nat.pos_of_ne_zero
      intro eq
      apply ban c d
      rw [eq]; exact (leaf_node _ _).trans e
    have next (i j : Color) : ¬ Emb (brush i j (lower a c d i j)) y := by
      intro sub
      apply ban i j
      unfold lower at sub
      split at sub
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [show a i j = (a i j-1)+1 by omega]
        exact (pair_mono (.refl _) sub).trans e
      · exact sub.trans ((pair_r _ _ _).trans e)
    have := ih _ next
    have := lower_mass a pos
    omega

theorem NoBrush.path {s n : Nat} {t : RT} (ht : NoBrush s t) (hn : Forks n t) :
    n ≤ 27*s+18 := by
  have := bound_forks hn (fun _ _ => 3*s+2) ht
  simp only [mass,vol] at this
  omega

/-- Successive color changes along a path, with a specified first color. -/
inductive Changes : Color → Nat → RT → Prop where
  | stop {x c} (h : Emb (leaf c) x) : Changes c 0 x
  | step {x y c d n} (ne : c ≠ d) (e : Emb (up c y) x) (h : Changes d n y) :
      Changes c (n+1) x

theorem Changes.head {c : Color} {n : Nat} {x : RT} (h : Changes c n x) : Emb (leaf c) x := by
  cases h with
  | stop h => exact h
  | step _ e _ => exact (leaf_node _ _).trans e

private theorem three_color : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a →
    b ≠ c → c ≠ d → b = d := by
  have aux : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a → b ≠ c → d = b ∨ d = c := by decide
  intro a b c d hab hac had hbc hcd
  exact ((aux _ _ _ _ hab hac had hbc).resolve_right (Ne.symm hcd)).symm

private theorem ternary : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a →
    b ≠ c → d = b ∨ d = c := by decide

theorem Changes.bound {a b c d : Color} {t : RT} {n : Nat}
    (h : Changes d n t) (nb : b ≠ a) (nc : c ≠ a)
    (no : Absent a t) (no2 : ¬ Emb (up b (leaf c)) t) : n ≤ 2 := by
  by_cases small : n ≤ 2
  · exact small
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  rw [Nat.add_comm] at hk
  subst n
  cases h with
  | @step _ y _ e _ de u h1 =>
    cases h1 with
    | @step _ z _ f _ ef v h2 =>
      cases h2 with
      | @step _ w _ g _ fg q h3 =>
        have yt := (sub_up _ _).trans u
        have zt := ((sub_up _ _).trans v).trans yt
        have wt := ((sub_up _ _).trans q).trans zt
        have da : d ≠ a := by rintro rfl; exact no ((leaf_node _ _).trans u)
        have ea : e ≠ a := by rintro rfl; exact no (((leaf_node _ _).trans v).trans yt)
        have fa : f ≠ a := by rintro rfl; exact no (((leaf_node _ _).trans q).trans zt)
        have ga : g ≠ a := by rintro rfl; exact no (h3.head.trans wt)
        have df := three_color _ _ _ _ da ea fa de ef
        have eg := three_color _ _ _ _ ea fa ga ef fg
        have zb : Emb (leaf f) z := (leaf_node _ _).trans q
        have yc : Emb (leaf e) y := (leaf_node _ _).trans v
        apply False.elim
        apply no2
        rcases ternary _ _ _ _ da ea nb de with rfl|rfl
        · rcases ternary _ _ _ _ da ea nc de with rfl|rfl
          · subst f; exact (up_iff.mpr (zb.trans ((sub_up _ _).trans v))).trans u
          · exact (up_iff.mpr yc).trans u
        · rcases ternary _ _ _ _ da ea nc de with rfl|rfl
          · subst f; exact (up_iff.mpr zb).trans (v.trans yt)
          · subst g; exact (up_iff.mpr (h3.head.trans ((sub_up _ _).trans q))).trans (v.trans yt)

/-- Size and shape bounds for the finite tree problem. -/
structure Bounded (s : Nat) (t : RT) : Prop where
  degree : FewLarge s t
  forks : ∀ n, Forks n t → n ≤ 27*s+18
  changes : ∀ c n, Changes c n t → n ≤ 2

theorem Restrictions.bounded {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, Bounded s t := by
  obtain ⟨_,_,_,nb,nc,path⟩ := h.path
  exact fun t ht => ⟨h.degree t ht,fun _ => (h.brush _ ht).path,
    fun _ _ e => e.bound nb nc (path _ ht).1 (path _ ht).2⟩

end Tree3
end

-- Tree3/Words.lean
section

namespace Tree3.Book
open Binary Comb RT
abbrev Cell := Bool × Nat
abbrev Word := List Cell

/-- A digit of the output consists of one structural bit and one coordinate. -/
def mass (l : Word) := (l.map Prod.snd).sum

theorem mass_add (a b : Word) : mass (a++b) = mass a + mass b := by
  simp [mass]

def markColor (c : Color) : Word := [(decide (c = 0),0),(decide (c = 1),0)]

def Reads : Word → Word → Prop
  | [],_ => True
  | _::_,[] => False
  | (b,x)::xs,(c,y)::ys => b = c ∧ x ≤ y ∧ Reads xs ys

variable {a b : Color} {u v w z : Word}

theorem color_eq (h : Reads (markColor a++u) (markColor b++v)) : a = b ∧ Reads u v := by
  simp only [markColor,List.cons_append,List.nil_append,Reads] at h
  obtain ⟨e,_,f,_,g⟩ := h
  refine ⟨?_,g⟩
  rcases Grid.axes a with rfl|rfl|rfl <;> rcases Grid.axes b with rfl|rfl|rfl <;>
    simp at e f ⊢

/-- The small children are recorded by multiplicities in the order of pool 2. -/
inductive Groups : List RT → List RT → Word → Prop
  | nil : Groups [] [] []
  | cons {t p k l s} (tail : Groups p l s) :
      Groups (t::p) (List.replicate k t ++ l) ((false,k)::s)

variable {p l m : List RT}

theorem Groups.len (h : Groups p l u) : u.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

theorem Groups.weight (h : Groups p l u) : mass u = l.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [mass] at ih ⊢; omega

theorem groups_exist (h : l ⊆ p) : ∃ m w, l.Perm m ∧ Groups p m w := by
  classical
  induction p generalizing l with
  | nil =>
    have e : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ hm => List.not_mem_nil (h hm))
    subst l; exact ⟨[],[],.refl _,.nil⟩
  | cons t p ih =>
    let test := fun y => decide (y = t)
    let eqs := l.filter test
    let rest := l.filter (fun x => !test x)
    have sub : rest ⊆ p := by
      intro x hx
      obtain ⟨hl,ne⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (h hl)).resolve_left (by simpa [test] using ne)
    have same : eqs = List.replicate eqs.length t := by
      have all (x) (hx : x ∈ eqs) : x = t := by simpa [test] using (List.mem_filter.mp hx).2
      clear sub
      generalize eqs = e at all ⊢
      induction e with
      | nil => rfl
      | cons x xs ih' =>
        have h0 := all x (by simp)
        rw [List.length_cons,List.replicate_succ,h0,← ih' (fun y hy => all y (List.mem_cons_of_mem _ hy))]
    obtain ⟨m,w,pm,gm⟩ := ih sub
    have perm : l.Perm (eqs++m) :=
      (List.filter_append_perm test l).symm.trans (pm.append_left eqs)
    rw [same] at perm
    exact ⟨_,_,perm,.cons gm⟩

theorem prepend_matches {x : RT} {i j : Nat} (h : Matches Emb l m) (lt : i ≤ j) :
    Matches Emb (List.replicate i x++l) (List.replicate j x++m) := by
  induction j generalizing i with
  | zero => rw [show i = 0 by omega]; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => exact .skip _ (ih (by omega : 0 ≤ j))
    | succ i =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (.refl _) (ih (by omega))

theorem Groups.compare (h : Groups p l u) (k : Groups p m v)
    (e : Reads (u++w) (v++z)) : Reads w z ∧
    ∀ xs ys, Matches Emb xs ys → Matches Emb (l++xs) (m++ys) := by
  induction h generalizing m v with
  | nil => cases k; exact ⟨e,fun _ _ h => h⟩
  | cons _ ih =>
    cases k with
    | cons k =>
      rw [List.cons_append,List.cons_append,Reads] at e
      obtain ⟨rest,cont⟩ := ih k e.2.2
      refine ⟨rest,?_⟩
      intro xs ys hs
      rw [List.append_assoc,List.append_assoc]
      exact prepend_matches (cont xs ys hs) e.2.1

def Unary (c : Color) (x : RT) := ∃ y, x = up c y

/- Maximal same-color unary runs are single coordinates. Only the
original non-unary vertices can use the node constructor. -/
mutual
inductive TreeWord : RT → Word → Prop
  | run {c k t s} (stop : ¬ Unary c t) (child : TreeWord t s) :
      TreeWord (wrap c (k+1) t) ((true,k+1)::(markColor c++s))
  | node {c l small big a b} (branch : l.length ≠ 1) (perm : l.Perm (small++big))
      (groups : Groups (pool 2) small a) (heavy : ∀ y ∈ big, 3 ≤ sz y)
      (tail : ForestWord big b) :
      TreeWord (RT.node c l) ((false,0)::(markColor c++(a++b)))
inductive ForestWord : List RT → Word → Prop
  | nil : ForestWord [] [(false,0)]
  | cons {t l a b} (first : TreeWord t a) (tail : ForestWord l b) :
      ForestWord (t::l) ((true,0)::(a++b))
end

theorem forest_add (a b : List RT) : forestSize (a++b) = forestSize a+forestSize b := by
  simp [forest_sum]

mutual
theorem TreeWord.weight {t : RT} {u : Word} (h : TreeWord t u) : mass u ≤ sz t := by
  cases h with
  | run stop child =>
    have ih := child.weight
    rw [size_wrap]
    simp [mass,markColor] at ih ⊢; omega
  | @node c l small big a b _ perm groups _ tail =>
    have ih := tail.weight
    have eq := groups.weight
    have := length_le_size small
    rw [perm_size c perm,sz,forest_add]
    simp [mass,markColor] at eq ih ⊢; omega
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
theorem ForestWord.weight {l : List RT} {u : Word} (h : ForestWord l u) :
    mass u ≤ forestSize l := by
  cases h with
  | nil => exact Nat.le_refl _
  | @cons t l a b first tail =>
    have a' := first.weight; have b' := tail.weight
    simp [mass,forestSize] at a' b' ⊢; omega
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

mutual
theorem TreeWord.compare {x y : RT} {u v w z : Word} (h : TreeWord x u) (k : TreeWord y v)
    (e : Reads (u++w) (v++z)) : Emb x y ∧ Reads w z := by
  cases h with
  | run _ child =>
    cases k with
    | node => simp [Reads] at e
    | run _ child' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨rfl,rest⟩ := color_eq e.2.2
      obtain ⟨he,read⟩ := child.compare child' rest
      exact ⟨Comb.wrap_mono e.2.1 he,read⟩
  | node _ perm groups _ tail =>
    cases k with
    | run => simp [Reads] at e
    | node _ perm' groups' _ tail' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨rfl,rest⟩ := color_eq e.2.2
      obtain ⟨next,pre⟩ := groups.compare groups' rest
      obtain ⟨hs,read⟩ := tail.compare tail' next
      exact ⟨(perm_emb _ perm).trans ((root_emb (pre _ _ hs)).trans (perm_emb _ perm'.symm)),read⟩
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
theorem ForestWord.compare {l m : List RT} {u v w z : Word}
    (h : ForestWord l u) (k : ForestWord m v) (e : Reads (u++w) (v++z)) :
    Matches Emb l m ∧ Reads w z := by
  cases h with
  | nil =>
    cases k with
    | nil => exact ⟨.nil _,e.2.2⟩
    | cons => simp [Reads] at e
  | cons first tail =>
    cases k with
    | nil => simp [Reads] at e
    | cons first' tail' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨he,next⟩ := first.compare first' e.2.2
      obtain ⟨ht,read⟩ := tail.compare tail' next
      exact ⟨.cons he ht,read⟩
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

end Tree3.Book
end

-- Tree3/WordBound.lean
section
namespace Tree3.Book

open RT Binary Comb Brush
variable {s : Nat} {x y : RT} {c : Color}

theorem Forks.lift {n : Nat} (h : Forks n x) (e : Emb x y) : Forks n y := by
  cases h with
  | stop => exact .stop _
  | step he rest => exact .step (he.trans e) rest

theorem Changes.lift {n : Nat} (h : Changes c n x) (e : Emb x y) : Changes c n y := by
  cases h with
  | stop he => exact .stop (he.trans e)
  | step ne he rest => exact .step ne (he.trans e) rest

private theorem direction {l : List RT} (h : l.length ≠ 1) (mem : x ∈ l) (c : Color) :
    ∃ d, Emb (branch c d x) (node c l) := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have i' : ∃ i : Fin l.length, i ≠ j := by
    by_cases z : j.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e.symm)⟩
  obtain ⟨i,ne⟩ := i'
  let f : Fin 2 → Fin l.length := fun k => if k = 0 then i else j
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨color (l.get i),.root f ?_ ?_⟩
  · intro a b
    rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> simp [f,ne,Ne.symm ne]
  · intro k
    rcases two k with rfl|rfl
    · change Emb (leaf (color (l.get i))) (l.get i)
      cases l.get i; exact leaf_node _ _
    · exact .refl _

private theorem strip (c : Color) (x : RT) : ∃ n t, x = wrap c n t ∧ ¬ Unary c t := by
  by_cases h : Unary c x
  · obtain ⟨t,rfl⟩ := h
    obtain ⟨k,y,eq,stop⟩ := strip c t
    exact ⟨k+1,y,congrArg (up c) eq,stop⟩
  · exact ⟨0,x,rfl,h⟩
termination_by sz x
decreasing_by subst_vars; simp [up,sz,forestSize]

private theorem forest_words {l : List RT} {n : Nat}
    (h : ∀ t ∈ l, ∃ w, TreeWord t w ∧ w.length ≤ n) :
    ∃ w, ForestWord l w ∧ w.length ≤ 1+l.length*(1+n) := by
  induction l with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons x l ih =>
    obtain ⟨a,ha,ea⟩ := h x (by simp)
    obtain ⟨b,hb,eb⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    refine ⟨_,.cons ha hb,?_⟩
    rw [List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

def Available (s h : Nat) (x : RT) :=
  FewLarge s x ∧ (∀ c n, Changes c n x → n ≤ 2) ∧
  ∃ f z : Nat, (∀ n, Forks n x → n ≤ f) ∧ (∀ n, Changes (color x) n x → n ≤ z) ∧
    4*f+z ≤ h ∧ (∀ c, Unary c x → 4*f+z+1 ≤ h)

private theorem inherit (e : Emb y x) (bd : FewLarge s x)
    (ch : ∀ c n, Changes c n x → n ≤ 2) :
    FewLarge s y ∧ (∀ c n, Changes c n y → n ≤ 2) :=
  ⟨fun _ _ h => bd _ _ (h.trans e),fun c n h => ch c n (Changes.lift h e)⟩

private theorem strip_bound {k h : Nat} (av : Available s h (wrap c (k+1) x))
    (stop : ¬ Unary c x) : ∃ j, j < h ∧ Available s j x := by
  obtain ⟨bd,ch,f,z,hf,hz,_,extra⟩ := av
  have high := extra c ⟨wrap c k x,rfl⟩
  have sub := sub_wrap c (k+1) x
  obtain ⟨b,d⟩ := inherit sub bd ch
  have ff : ∀ n, Forks n x → n ≤ f := fun n hn => hf _ (Forks.lift hn sub)
  change ∀ n, Changes c n (wrap c (k+1) x) → n ≤ z at hz
  refine ⟨h-1,by omega,b,d,?_⟩
  by_cases same : c = color x
  · refine ⟨f,z,ff,fun n hn => hz n (by have e := Changes.lift hn sub; rw [← same] at e; exact e),by omega,?_⟩
    rintro d ⟨y,ey⟩
    have dc : color x = d := by rw [ey]; rfl
    rw [← dc,← same] at ey
    exact False.elim (stop ⟨_,ey⟩)
  · have e : Emb (up c x) (wrap c (k+1) x) := up_iff.mpr (sub_wrap _ _ _)
    have next (n) (hn : Changes (color x) n x) : n+1 ≤ z := hz _ (.step same e hn)
    have zero : Changes (color x) 0 x := by
      cases x; exact .stop (leaf_node _ _)
    have := next 0 zero
    exact ⟨f,z-1,ff,fun n h => by have := next n h; omega,by omega,fun _ _ => by omega⟩

private theorem child_bound {l : List RT} {h : Nat}
    (av : Available s h (node c l)) (many : l.length ≠ 1) (hy : y ∈ l) :
    ∃ j, j < h ∧ Available s j y := by
  obtain ⟨bd,ch,f,z,hf,_,le,_⟩ := av
  obtain ⟨d,e⟩ := direction many hy c
  obtain ⟨a,b⟩ := inherit ((pair_r _ _ _).trans e) bd ch
  have lift (n) (hn : Forks n y) : n+1 ≤ f := hf _ (.step e hn)
  have := lift _ (.stop _)
  exact ⟨h-1,by omega,a,b,f-1,2,fun n hn => by have := lift n hn; omega,
    b _,by omega,fun _ _ => by omega⟩

private theorem length_step (s h m : Nat) (hs : 1 ≤ s) (hm : m ≤ 471*s) :
    16 + m*(1+(1000*s)^h) ≤ (1000*s)^(h+1) := by
  let a := (1000*s)^h
  have pos : 1 ≤ a := Nat.pow_pos (by omega)
  have h1 := Nat.mul_le_mul (show m ≤ 471*s from hm) (show 1+a ≤ 2*a by omega)
  rw [show 471*s*(2*a) = 942*(s*a) by grind] at h1
  have h2 := Nat.mul_le_mul hs pos
  rw [Nat.pow_succ',Nat.mul_assoc 1000]
  change 16 + m*(1+a) ≤ 1000*(s*a)
  omega

theorem word_exists (s h : Nat) (hs : 1 ≤ s) (x : RT) (av : Available s h x) :
    ∃ w, TreeWord x w ∧ w.length ≤ (1000*s)^(h+1) := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    cases x with
    | node c l =>
      by_cases unary : l.length = 1
      · obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp unary
        obtain ⟨k,y,rfl,stop⟩ := strip c t
        obtain ⟨j,hj,sub⟩ := strip_bound (c := c) (k := k) av stop
        obtain ⟨w,hw,ew⟩ := ih j hj y sub
        have bound := Nat.le_trans ew (Nat.pow_le_pow_right (show 0 < 1000*s by omega) hj)
        have b := length_step s h 1 hs (by omega)
        exact ⟨_,.run stop hw,by simp only [List.length_cons,List.length_append,
          show (markColor c).length = 2 from rfl]; omega⟩
      · let big := Arms.largeChildren l
        let small := l.filter (fun t => !(decide (3 ≤ sz t)))
        have eq : l.Perm (small++big) :=
          (List.filter_append_perm _ _).symm.trans List.perm_append_comm
        have heavy : ∀ t ∈ big, 3 ≤ sz t := by
          intro t ht; exact of_decide_eq_true (List.mem_filter.mp ht).2
        have smallsub : small ⊆ pool 2 := by
          intro t ht
          have := (List.mem_filter.mp ht).2
          simp at this; exact mem_pool (by omega)
        obtain ⟨m,a,pm,ga⟩ := groups_exist smallsub
        obtain ⟨w,hw,ew⟩ := forest_words (l := big) (n := (1000*s)^h) (by
          intro t ht
          have mem : t ∈ l := (List.mem_filter.mp ht).1
          obtain ⟨j,hj,sub⟩ := child_bound av unary mem
          obtain ⟨v,hv,ev⟩ := ih _ hj t sub
          exact ⟨_,hv,Nat.le_trans ev (Nat.pow_le_pow_right (by omega) hj)⟩)
        have lim : big.length ≤ 471*s := av.1 c l (.refl _)
        have b := length_step _ h _ hs lim
        refine ⟨_,.node unary (eq.trans (pm.append_right _)) ga heavy hw,?_⟩
        simp only [List.length_cons,List.length_append,ga.len,show (pool 2).length = 12 by decide,
          show (markColor c).length = 2 from rfl]
        omega

def dim (s : Nat) := (1000*s)^(200*s)

theorem word_bounded (hs : 10^16 ≤ s) (h : Bounded s x) :
    ∃ w, TreeWord x w ∧ w.length ≤ dim s := by
  obtain ⟨w,hw,le⟩ := word_exists s (200*s-1) (by omega) x
    ⟨h.degree,h.changes,27*s+18,2,h.forks,h.changes _,by omega,fun _ _ => by omega⟩
  rw [show 200*s-1+1 = 200*s by omega] at le
  exact ⟨_,hw,le⟩
end Tree3.Book
end

-- Tree3/WordCode.lean
section

namespace Tree3.Book
open RT Comb Records Grid

def atCell (w : Word) (i : Nat) := w.getD i (false,0)
def padded : Nat → Word → Word
  | 0,_ => []
  | n+1,[] => (false,0)::padded n []
  | n+1,x::l => x::padded n l

private theorem pad_suffix {n : Nat} {w : Word} (h : w.length ≤ n) :
    ∃ t, padded n w = w++t := by
  induction n generalizing w with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]; exact ⟨[],rfl⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨_,rfl⟩
    | cons x l =>
      obtain ⟨t,eq⟩ := ih (by simpa using h)
      exact ⟨t,by rw [padded,eq]; rfl⟩

private theorem pad_cons (n : Nat) (w : Word) :
    padded (n+1) w = atCell w 0 :: padded n w.tail := by cases w <;> rfl

private theorem tail_at (w : Word) (i : Nat) : atCell w.tail i = atCell w (i+1) := by
  cases w <;> rfl

private theorem padded_reads {w v : Word} {n : Nat}
    (h : ∀ j : Fin n, (atCell w j.val).1 = (atCell v j.val).1 ∧
        (atCell w j.val).2 ≤ (atCell v j.val).2) :
    Reads (padded n w) (padded n v) := by
  induction n generalizing w v with
  | zero => trivial
  | succ n ih =>
    rw [pad_cons,pad_cons]
    refine ⟨(h 0).1,(h 0).2,ih ?_⟩
    intro j
    rw [tail_at,tail_at]; exact h j.succ

private theorem total (w : Word) (d : Nat) :
    ((List.finRange d).map (fun i => (atCell w i.val).2)).sum ≤ mass w := by
  induction d generalizing w with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons]
    have h := ih w.tail
    simp only [tail_at] at h
    have e : mass w = (atCell w 0).2 + mass w.tail := by
      cases w with
      | nil => rfl
      | cons x w => simp [mass,atCell]
    rw [e]
    exact Nat.add_le_add_left h _

private theorem one_cost (w : Word) (j : Nat) : (atCell w j).2 ≤ mass w := by
  induction w generalizing j with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    cases j with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact Nat.le_trans (ih j) (Nat.le_add_left _ _)

def code (d : Nat) (f : RT → Word) : Code d :=
  ⟨fun x i => (atCell (f x) i.val).1,fun x i => (atCell (f x) i.val).2⟩

theorem good_code {f : RT → Word} {d : Nat} {P : Class}
    (h : ∀ x, P x → TreeWord x (f x) ∧ (f x).length ≤ d) :
    (code d f).Valid P ∧ (code d f).Budget P := by
  refine ⟨⟨fun t ht j => Nat.le_trans (one_cost _ _) (h _ ht).1.weight,?_⟩,
    fun t ht => Nat.le_trans (total _ _) (h _ ht).1.weight⟩
  intro x hx y hy bit val
  obtain ⟨a,ea⟩ := pad_suffix (h x hx).2
  obtain ⟨b,eb⟩ := pad_suffix (h y hy).2
  have he : Reads (padded d (f x)) (padded d (f y)) :=
    padded_reads fun j => ⟨congrFun bit j,val j⟩
  rw [ea,eb] at he
  exact ((h x hx).1.compare (h y hy).1 he).1

theorem dim_bounds {s : Nat} (hs : 10^16 ≤ s) :
    54 ≤ dim s ∧ dim s ≤ 2^(10000*s*s) := by
  unfold dim
  constructor
  · have a := Nat.pow_le_pow_right (show 0 < 1000*s by omega) (show 1 ≤ 200*s by omega)
    rw [Nat.pow_one] at a; omega
  · have hb : 1000*s ≤ 2^(2*s) := by
      have a := exp_mono (show s+10 ≤ 2*s by omega)
      have : s < 2^s := Nat.lt_two_pow_self
      rw [Nat.pow_add] at a; omega
    apply Nat.le_trans (Nat.pow_le_pow_left hb (200*s))
    rw [← Nat.pow_mul]
    apply exp_mono
    rw [show 2*s*(200*s) = 400*(s*s) by grind,Nat.mul_assoc]
    omega

def bigCount (i : Nat) (w : Word) : Nat := (w.filter (fun a => decide (100*i ≤ a.2))).length

theorem count_add (i : Nat) (a b : Word) : bigCount i (a++b) = bigCount i a + bigCount i b := by
  simp [bigCount,List.filter_append]

private theorem count_aux {w : Word} {i : Nat} (hi : 0 < i)
    {js : List Nat} (dist : js.Nodup) (large : ∀ j ∈ js, 100*i ≤ (atCell w j).2) :
    js.length ≤ bigCount i w := by
  classical
  induction w generalizing js with
  | nil =>
    have e : js = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      have : 100*i ≤ 0 := large _ hj
      omega
    simp [e]
  | cons a w ih =>
    by_cases zero : 0 ∈ js
    · obtain ⟨l,m,rfl⟩ := List.append_of_mem zero
      have g : 100*i ≤ a.2 := large 0 (by simp)
      have d' : (0::(l++m)).Nodup := List.perm_middle.nodup_iff.mp dist
      obtain ⟨no,d⟩ := List.nodup_cons.mp d'
      have prop (j) (hj : j ∈ l++m) : 0 < j ∧ 100*i ≤ (atCell w j.pred).2 := by
        have ne : j ≠ 0 := fun e => no (e ▸ hj)
        have h := large j (List.perm_middle.symm.subset (List.mem_cons_of_mem _ hj))
        cases j with
        | zero => contradiction
        | succ j => exact ⟨Nat.succ_pos _,h⟩
      have h := ih (js := (l++m).map Nat.pred) (by
        rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ d
        intro x y hx hy ne
        have := (prop x hx).1; have := (prop y hy).1
        simp only [Nat.pred_eq_sub_one]; omega) (by
          intro j hj; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj; exact (prop _ hk).2)
      rw [List.length_map,List.length_append] at h
      simp [bigCount,g] at h ⊢; omega
    · have prop (j) (hj : j ∈ js) : 0 < j ∧ 100*i ≤ (atCell w j.pred).2 := by
        have ne : j ≠ 0 := fun e => zero (e ▸ hj)
        cases j with
        | zero => contradiction
        | succ j => exact ⟨Nat.succ_pos _,large _ hj⟩
      have h := ih (js := js.map Nat.pred) (by
        rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ dist
        intro x y hx hy ne
        have := (prop _ hx).1; have := (prop _ hy).1
        simp only [Nat.pred_eq_sub_one]; omega) (by
          intro j hj; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj; exact (prop _ hk).2)
      rw [List.length_map] at h
      simp only [bigCount,List.filter_cons] at h ⊢
      split <;> simp <;> omega

theorem count2 {d i : Nat} {f : RT → Word} {t : RT} (hi : 0 < i)
    (h : Many2 (Large (code d f) i t)) : 2 ≤ bigCount i (f t) := by
  obtain ⟨a,b,ha,hb,ne⟩ := h
  have n : a.val ≠ b.val := fun e => ne (Fin.ext e)
  apply count_aux (js := [a.val,b.val]) hi (by simp [n])
  intro k hk; simp at hk
  rcases hk with rfl|rfl
  · exact ha
  · exact hb

theorem count3 {d i : Nat} {f : RT → Word} {t : RT} (hi : 0 < i)
    (h : Many3 (Large (code d f) i t)) : 3 ≤ bigCount i (f t) := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := h
  apply count_aux (js := [a.val,b.val,c.val]) hi (by simp [Fin.val_inj,ab,ac,bc])
  intro k hk; simp at hk
  rcases hk with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
end Tree3.Book
end

-- Tree3/Inside.lean
section

namespace Tree3.Book
open RT Comb Records Grid

variable {i : Nat} {t : RT} {w : Word} {c d : Color}

theorem small_count (h : mass w < 100*i) : bigCount i w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show mass (a::w) = a.2 + mass w by rfl] at h
    have small : ¬ 100*i ≤ a.2 := by omega
    simp [bigCount,small] at ih ⊢
    exact ih (by omega)

theorem count_cell (b : Bool) (k i : Nat) (w : Word) :
    bigCount i ((b,k)::w) = (if 100*i ≤ k then 1 else 0) + bigCount i w := by
  by_cases h : 100*i ≤ k <;> simp [bigCount,h,Nat.add_comm]

theorem world_color {l : List RT} (h : World c (node d l)) : c = d := by
  obtain ⟨_,fig⟩ := h
  cases fig <;> rfl

theorem world_leaf (h : World c t) : Emb (leaf c) t := by
  cases t with
  | node d l => rw [world_color h]; exact leaf_node _ _

private theorem binary_branch {l m : List RT} (h : World c (node c l))
    (ne : l.length ≠ 1) (mem : t ∈ l) (big : 3 ≤ sz t)
    (pm : l.Perm (m++[t])) : Emb (fork c t) (node c l) := by
  have _ := pm.length_eq
  obtain ⟨_,fig⟩ := h
  cases fig with
  | tip => contradiction
  | stem => exact False.elim (ne rfl)
  | left ht =>
    simp at mem
    rcases mem with rfl|rfl
    · exact False.elim (by contradiction)
    · exact .refl _
  | right ht =>
    simp at mem
    rcases mem with rfl|rfl
    · exact swap_emb _ _ _
    · exact False.elim (by contradiction)

def full (c : Color) (i : Nat) : Nat → RT
  | 0 => line c i
  | k+1 => wrap c i (fork c (full c i k))

theorem rich_aux {i : Nat} {t : RT} {w : Word} {c : Color} (hi : 10^16 ≤ i) (tw : TreeWord t w) (hw : World c t)
    (j : Nat) (hj : j < bigCount i w) :
    Emb (full c i j) t ∧ (¬ Unary c t → Emb (fork c (full c i j)) t) := by
  cases tw with
  | @run d k y s stop child =>
    have eq := world_color (l := [wrap d k y]) hw
    subst d
    have sub := sub_wrap c (k+1) y
    have wh := world_down hw sub
    have cm : bigCount i (markColor c) = 0 :=
      small_count (by change 0 < 100*i; omega)
    rw [count_cell,count_add,cm,Nat.zero_add] at hj
    refine ⟨?_,fun bad => False.elim (bad ⟨_,rfl⟩)⟩
    split at hj
    · cases j with
      | zero => exact Comb.wrap_mono (by omega : i ≤ k+1) (world_leaf wh)
      | succ j =>
        have hit := (rich_aux hi child wh j (by omega)).2 stop
        exact Comb.wrap_mono (by omega : i ≤ k+1) hit
    · exact (rich_aux hi child wh j (by omega)).1.trans sub
  | @node d l small big a b ne perm groups heavy tail =>
    have eq := world_color hw
    subst d
    have len : l.length ≤ 2 := by
      obtain ⟨_,fig⟩ := hw
      cases fig <;> simp
    have plen := perm.length_eq
    rw [List.length_append] at plen
    have cm : bigCount i (markColor c) = 0 :=
      small_count (by change 0 < 100*i; omega)
    have ca : bigCount i a = 0 := small_count (by rw [groups.weight]; omega)
    rw [count_cell,count_add,count_add,cm,ca,if_neg (by omega)] at hj
    simp only [Nat.zero_add] at hj
    cases tail with
    | nil => rw [small_count (by change 0 < 100*i; omega)] at hj; omega
    | @cons y r u v first rest =>
      have er : r = [] := by
        apply Classical.byContradiction
        intro no
        have pos := List.length_pos_iff.mpr no
        rw [List.length_cons] at plen
        have es := List.eq_nil_of_length_eq_zero (by omega : small.length = 0)
        rw [es,List.nil_append] at perm
        have lf : leaf c ∈ l := by
          obtain ⟨_,fig⟩ := hw
          have ll : l.length = 2 := by omega
          cases fig <;> simp at ll ⊢
        have := heavy _ (perm.subset lf)
        contradiction
      subst r
      cases rest
      rw [count_cell,count_add,small_count (w := [(false,0)]) (by change 0 < 100*i; omega),
        if_neg (by omega),Nat.zero_add,Nat.add_zero] at hj
      have mem := perm.symm.subset (List.mem_append_right small (by simp : y ∈ [y]))
      have hit := (rich_aux hi first (world_down hw (.down mem (.refl _))) j hj).1
      have e := (fork_mono hit).trans (binary_branch hw ne mem (heavy y (by simp)) perm)
      exact ⟨(sub_fork _ _).trans e,fun _ => e⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_append,List.length_cons]; omega

theorem inside (hi : 10^16 ≤ i) (tw : TreeWord t w) (hw : World c t)
    (h : 3 ≤ bigCount i w) : ∀ z, K c z → sz z ≤ i → Emb z t := by
  intro z hz le
  obtain ⟨a,e,va⟩ := K_extend hz
  have hit : Emb (two c (fun _ => i)) t := (rich_aux hi tw hw 2 h).1
  apply e.trans
  refine (two_iff.mpr ?_).trans hit
  intro j
  unfold vol at va
  rcases axes j with rfl|rfl|rfl <;> dsimp <;> omega

end Tree3.Book
end

-- Tree3/Local.lean
section

namespace Tree3
open Comb Records Book

/-- Two local extraction statements. Their types contain no reference to
TREE, longest sequences, tower heights or decimal numerals. -/
def ExtractPair : Prop :=
  ∀ (c : Color) (i : Nat) (t : RT) (w : Word),
    10^16 ≤ i → TreeWord t w → Outside c t → 2 ≤ bigCount i w →
      ∃ f, Family i (Outside c) t f

def ExtractTriple : Prop :=
  ∀ (c : Color) (i : Nat) (t : RT) (w : Word),
    10^16 ≤ i → TreeWord t w → ¬ World c t → 3 ≤ bigCount i w →
      TripleAt i (fun z => ¬ World c z) t

theorem skeleton_of_local (pairs : ExtractPair) (triples : ExtractTriple) : SkeletonGoal := by
  intro s l res c
  classical
  have hs := res.large
  have hx (x : RT) : ∃ w, x ∈ l → TreeWord x w ∧ w.length ≤ dim s := by
    by_cases h : x ∈ l
    · obtain ⟨w,hw⟩ := word_bounded hs (res.bounded x h)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨[],fun hx => False.elim (h hx)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp hx
  obtain ⟨valid,bud⟩ := good_code (f := f) (P := fun t => t ∈ l) (d := dim s) hf
  obtain ⟨low,high⟩ := dim_bounds hs
  refine ⟨dim s,code (dim s) f,low,high,valid,bud,?_,?_,?_⟩
  · intro t ht out cnt
    exact triples c s _ _ hs (hf _ ht).1 out (count3 (by omega) cnt)
  · intro t ht hw i hi cnt
    exact inside (by omega) (hf _ ht).1 hw (count3 (by omega) cnt)
  · intro t ht out i hi cnt
    exact pairs c i _ _ (by omega) (hf _ ht).1 out (count2 (by omega) cnt)

theorem shape_of_local (pairs : ExtractPair) (triples : ExtractTriple) : ShapeGoal :=
  shape_of_skeleton (skeleton_of_local pairs triples)

theorem digits_of_local (pairs : ExtractPair) (triples : ExtractTriple) :
    TREE3 % (10^100) =
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  digits_of_skeleton (skeleton_of_local pairs triples)

theorem final_of_local (pairs : ExtractPair) (triples : ExtractTriple) : FinalGoal :=
  final_of_skeleton (skeleton_of_local pairs triples)

end Tree3
end

-- Tree3/Measure.lean
section
namespace Tree3.Measure
open RT Comb

def bit (P : Prop) [Decidable P] : Nat := if P then 1 else 0
theorem bit_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    bit P ≤ bit Q := by unfold bit; split <;> split <;> simp_all

def pay (k n : Nat) := bit (0 < n) + bit (100*(k+1) ≤ n)
theorem pay_le (k n) : pay k n ≤ 2 := by unfold pay bit; split <;> split <;> omega
@[simp] theorem pay0 (k) : pay k 0 = 0 := by simp [pay,bit]
theorem pay_mono {m n} (k) (h : m ≤ n) : pay k m ≤ pay k n :=
  Nat.add_le_add (bit_mono (by omega)) (bit_mono (by omega))

theorem pay_add (k m n) : pay k (m+n) ≤ pay k m + pay k n := by
  by_cases a : m = 0
  · simp [a]
  by_cases b : n = 0
  · simp [b]
  have := pay_le k (m+n)
  have aux (x) (h : x ≠ 0) : 1 ≤ pay k x := by
    unfold pay bit; split <;> split <;> omega
  have := aux m a; have := aux n b; omega

/-- A run costs one, plus a bonus for crossing the threshold.
Two units at a branching vertex allow a source chain to skip that vertex. -/
def lines (k : Nat) (c : Color) (n : Nat) : RT → Nat
  | node _ [] => pay k n
  | node d [x] =>
      (if c = d then 0 else pay k n) + lines k d (if c = d then n+1 else 1) x
  | node _ (x::y::l) => pay k n + 2 +
      ((x::y::l).attach.map (fun t => lines k 0 0 t.val)).sum
termination_by t => sz t
decreasing_by
  · simp [sz,forestSize]
  · exact child_lt (y := node _ (_::_::_)) (Subtype.property _)

variable {a b : RT} {c d : Color} {l m : List RT} {n p k : Nat}

theorem lines_end (k c n d) : lines k c n (leaf d) = pay k n := by rw [leaf,lines]
theorem lines_up (k c n d a) : lines k c n (up d a) =
    (if c = d then 0 else pay k n) + lines k d (if c = d then n+1 else 1) a := by rw [up,lines]
theorem lines_branch (k c n d) (h : 2 ≤ l.length) :
    lines k c n (node d l) = pay k n + 2 + (l.map (lines k 0 0)).sum := by
  match l with
  | [] | [_] => simp at h
  | _::_::_ => simp [lines]

theorem lines_zero (k c a) : lines k c 0 a = lines k 0 0 a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines,lines]
    | [_] => simp [lines]
    | _::_::_ => rw [lines,lines]

theorem prefix_mono (k c) (a : RT) {n p : Nat} (h : n ≤ p) :
    lines k c n a ≤ lines k c p a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines,lines]; exact pay_mono _ h
    | [t] =>
      rw [lines,lines]
      by_cases e : c = d
      · simp only [e,if_true]; exact Nat.add_le_add_left (prefix_mono k d t (Nat.succ_le_succ h)) _
      · simp only [e,if_false]; exact Nat.add_le_add_right (pay_mono _ h) _
    | _::_::_ => rw [lines,lines]; have := pay_mono k h; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem prefix_bound (k c) (a : RT) (n p : Nat) :
    lines k c (n+p) a ≤ pay k n + lines k c p a := by
  cases a with
  | node d l =>
    have := pay_add k n p
    match l with
    | [] => rw [lines,lines]; omega
    | [t] =>
      rw [lines,lines]
      by_cases e : c = d
      · simp only [e,if_true,Nat.zero_add,Nat.add_assoc]
        exact prefix_bound k d t n (p+1)
      · simp only [e,if_false]; omega
    | _::_::_ => rw [lines,lines]; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem prefix_hi (k c n a) : lines k c n a ≤ pay k n + lines k 0 0 a := by
  simpa only [Nat.add_zero,lines_zero k c a] using prefix_bound k c a n 0

theorem prefix_lo (k c n a) : lines k 0 0 a ≤ lines k c n a := by
  rw [←lines_zero k c]; exact prefix_mono _ _ _ (Nat.zero_le n)

theorem child_sum {α : Type} (f : α → Nat) {x : α} {l : List α} (mem : x ∈ l) :
    f x ≤ (l.map f).sum := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]; omega

theorem skip (k c n) (mem : a ∈ kids b) : lines k c n a ≤ lines k c n b := by
  cases b with
  | node d l =>
    change a ∈ l at mem
    match l with
    | [] => contradiction
    | [t] =>
      simp at mem; subst t
      rw [lines]
      by_cases e : c = d
      · subst d; simp only [if_true,Nat.zero_add]; exact prefix_mono _ _ _ (by omega)
      · simp only [e,if_false]
        exact Nat.le_trans (prefix_hi _ _ _ _) (Nat.add_le_add_left (prefix_lo _ _ _ _) _)
    | _::_::_ =>
      rw [lines_branch _ _ _ _ (by simp)]
      have := child_sum (lines k 0 0) mem
      have := prefix_hi k c n a; omega

theorem pay_min (k c n) (a : RT) : pay k n ≤ lines k c n a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines]; omega
    | [x] =>
      rw [lines]
      split
      · rw [Nat.zero_add]; exact Nat.le_trans (pay_mono _ (Nat.le_succ n)) (pay_min k d (n+1) x)
      · omega
    | _::_::_ => rw [lines]; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem lines_mono (h : Emb a b) (k c n) : lines k c n a ≤ lines k c n b := by
  induction h generalizing c n with
  | down mem _ ih => exact Nat.le_trans (ih c n) (skip k c n mem)
  | @root d l m f inj sub ih =>
    have len := slot_length f inj
    have tot := slot_sum (l := l) (t := m) (w := lines k 0 0) (v := lines k 0 0)
      f inj (fun j => ih j 0 0)
    match l with
    | [] =>
      rw [lines]
      exact pay_min _ _ _ _
    | [x] =>
      rw [lines]
      match m with
      | [] => simp at len
      | [y] =>
        rw [lines]
        have h := ih 0 d (if c = d then n+1 else 1)
        rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at h
        exact Nat.add_le_add_left h _
      | y::z::ys =>
        rw [lines_branch _ _ _ _ (by simp)]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at tot ⊢
        split
        · have := prefix_hi k d (n+1) x; have := pay_le k (n+1); omega
        · have := prefix_hi k d 1 x; have := pay_le k 1; omega
    | x::y::xs =>
      rw [lines_branch _ _ _ _ (by simp),lines_branch _ _ _ _ (by simp at len; omega)]
      omega

end Tree3.Measure
end

-- Tree3/Counts.lean
section
namespace Tree3.Measure
open RT Comb
open Classical
noncomputable section

def tally (P : RT → Prop) (l : List RT) := (l.map (fun x => bit (P x))).sum
theorem tally_le (P : RT → Prop) (l : List RT) : tally P l ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    unfold tally bit at *
    rw [List.map_cons,List.sum_cons,List.length_cons]; split <;> omega

theorem tally_mono {P : RT → Prop} {l m : List RT}
    (mono : ∀ x y, Emb x y → P x → P y) (e : Matches Emb l m) :
    tally P l ≤ tally P m := by
  obtain ⟨f,h,sub⟩ := e
  exact slot_sum f h (fun j => bit_mono (mono _ _ (sub j)))

def more (r : Nat) (l : List RT) := tally (fun x => r < sz x) l / 100
def incl (r : Nat) (a : RT) (l : List RT) := tally (fun x => r < sz x ∨ x = a) l / 100
def test (r k : Nat) (l : List RT) (a : RT) :=
  if sz a = r then bit (more r l + k < incl r a l) else 0
def bonus (r k : Nat) (l : List RT) (p : List RT) := (p.map (test r k l)).sum
def gain (r k : Nat) (l : List RT) := 12*more r l + bonus r k l (pool 2)

theorem gain_small (r k) {l : List RT} (h : l.length < 100) : gain r k l = 0 := by
  have t (a : RT) : test r k l a = 0 := by
    have := tally_le (fun x => r < sz x ∨ x = a) l
    have z : incl r a l = 0 := Nat.div_eq_of_lt (by omega)
    simp [test,z,bit]
  have b (p) : bonus r k l p = 0 := by
    induction p with
    | nil => rfl
    | cons a p ih => simp [bonus,t] at ih ⊢; exact ih
  have s : more r l = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (tally_le _ _) h)
  rw [gain,s,b]

theorem tiny_eq {x y : RT} (e : Emb x y) (eq : sz x = sz y) (h : sz x ≤ 2) :
    x = y := by
  cases e with
  | down hy he => have := child_lt hy; have := he.size_le; omega
  | @root c l m f inj sub =>
    have := length_le_size l; have := length_le_size m
    simp only [sz] at h eq
    match l,m with
    | [],[] => rfl
    | [],a::_ | a::_,[] =>
      have := sz_pos a; simp [forestSize] at eq; omega
    | a::b::t,_ | _,a::b::t => simp only [List.length_cons] at *; omega
    | [a],[b] =>
      have e := sub 0
      rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at e
      change Emb a b at e
      simp [forestSize] at h eq
      cases e with
      | down hy he => have := sz_pos a; have := child_lt hy; have := he.size_le; omega
      | @root d p q _ _ _ =>
        have := length_le_size p; have := length_le_size q
        simp only [sz] at h eq
        rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0),
          List.eq_nil_of_length_eq_zero (by omega : q.length = 0)]

theorem gain_mono {l m : List RT} {r : Nat} (hr : r ≤ 2)
    (k) (e : Matches Emb l m) : gain r k l ≤ gain r k m := by
  have hi : more r l ≤ more r m := Nat.div_le_div_right
    (tally_mono (fun _ _ h hh => Nat.lt_of_lt_of_le hh h.size_le) e)
  have each (a : RT) : more r l + test r k l a ≤ more r m + test r k m a := by
    unfold test
    split
    next szr =>
      have h : incl r a l ≤ incl r a m := by
        apply Nat.div_le_div_right
        apply tally_mono _ e
        intro x y ex hx
        have := ex.size_le
        rcases hx with h|rfl
        · exact .inl (by omega)
        · by_cases lt : r < sz y
          · exact .inl lt
          · exact .inr (tiny_eq ex (by omega) (by omega)).symm
      unfold bit; split <;> split <;> omega
    · omega
  have aux (p : List RT) :
      p.length*more r l + bonus r k l p ≤ p.length*more r m + bonus r k m p := by
    induction p with
    | nil => simp [bonus]
    | cons a p ih =>
      have := each a
      simp only [bonus,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons] at ih ⊢
      omega
  exact aux (pool 2)

def total (r k : Nat) : RT → Nat
  | node _ l => gain r k l + (l.attach.map (fun t => total r k t.val)).sum
termination_by x => sz x
decreasing_by exact child_lt (y := node _ _) (Subtype.property _)

theorem total_node (r k c l) : total r k (node c l) =
    gain r k l + (l.map (total r k)).sum := by simp [total]

theorem total_mono {r : Nat} {a b : RT} (hr : r ≤ 2) (k) (e : Emb a b) :
    total r k a ≤ total r k b := by
  induction e with
  | @down x y z h e ih =>
    cases z with
    | node c l =>
      rw [total_node]
      exact Nat.le_trans ih (Nat.le_trans (child_sum _ h) (Nat.le_add_left _ _))
  | @root c l m f inj sub ih =>
    rw [total_node,total_node]
    exact Nat.add_le_add (gain_mono hr _ ⟨f,inj,sub⟩) (slot_sum f inj ih)

theorem total_wrap (r k c n t) : total r k (wrap c n t) = total r k t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrap,up,total_node,gain_small _ _ (by simp),List.map_singleton,List.sum_singleton,
      Nat.zero_add,ih]

end
end Tree3.Measure
end

-- Tree3/Values.lean
section

namespace Tree3.Measure
open RT Comb

abbrev Nums := List Nat
def units (a : Nums) := a.sum + a.length
def hits (a : Nums) (k : Nat) := (a.map (fun x => bit (k ≤ x))).sum

@[simp] theorem units_nil : units [] = 0 := rfl
@[simp] theorem hits_nil (k) : hits [] k = 0 := rfl
@[simp] theorem units_cons (x a) : units (x::a) = (x+1) + units a := by
  simp [units]; omega
@[simp] theorem hits_cons (x a k) : hits (x::a) k = bit (k ≤ x) + hits a k := rfl
@[simp] theorem units_add (a b) : units (a++b) = units a + units b := by
  simp [units]; omega
@[simp] theorem hits_add (a b k) : hits (a++b) k = hits a k + hits b k := by simp [hits]

structure Dim where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq

structure Vec where
  x : Nums
  y : Nums
  z : Nums

def Dim.n (d : Dim) := d.x+d.y+d.z
def Vec.dim (v : Vec) : Dim := ⟨v.x.length,v.y.length,v.z.length⟩
def Vec.cost (v : Vec) := 200*units v.x + 100*units v.y + 100*units v.z
def Vec.high (v : Vec) (k : Nat) := hits v.x k
def Vec.low (v : Vec) (k : Nat) := 12*units v.x + hits v.y k
def Vec.path (v : Vec) (k : Nat) := 100*units v.x + hits v.z k
instance : Add Dim := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Add Vec := ⟨fun a b => ⟨a.x++b.x,a.y++b.y,a.z++b.z⟩⟩
instance : OfNat Vec 0 := ⟨⟨[],[],[]⟩⟩
instance : OfNat Dim 0 := ⟨⟨0,0,0⟩⟩

@[simp] theorem Dim.add_n (a b : Dim) : (a+b).n = a.n+b.n := by
  change (a.x+b.x)+(a.y+b.y)+(a.z+b.z) = _
  unfold Dim.n; omega
@[simp] theorem Vec.add_cost (a b : Vec) : (a+b).cost = a.cost+b.cost := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).cost = _
  simp [Vec.cost]; omega
@[simp] theorem Vec.add_high (a b : Vec) (k) : (a+b).high k = a.high k+b.high k :=
  hits_add _ _ k
@[simp] theorem Vec.add_low (a b : Vec) (k) : (a+b).low k = a.low k+b.low k := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).low k = _
  simp [Vec.low]; omega
@[simp] theorem Vec.add_path (a b : Vec) (k) : (a+b).path k = a.path k+b.path k := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).path k = _
  simp [Vec.path]; omega

theorem Vec.split {v : Vec} {d e : Dim} (h : v.dim = d+e) :
    ∃ a b : Vec, v = a+b ∧ a.dim = d ∧ b.dim = e := by
  cases v with
  | mk x y z =>
    change Dim.mk _ _ _ = Dim.mk (d.x+e.x) (d.y+e.y) (d.z+e.z) at h
    simp only [Dim.mk.injEq] at h
    refine ⟨⟨x.take d.x,y.take d.y,z.take d.z⟩,⟨x.drop d.x,y.drop d.y,z.drop d.z⟩,?_,?_,?_⟩
    · simp [HAdd.hAdd,Add.add]
    · simp [Vec.dim,h.1,h.2.1,h.2.2]
    · simp [Vec.dim,h.1,h.2.1,h.2.2]

theorem Vec.zero {v : Vec} (e : v.dim = 0) : v = 0 := by
  cases v
  change Dim.mk _ _ _ = Dim.mk 0 0 0 at e
  simp at e
  obtain ⟨rfl,rfl,rfl⟩ := e; rfl

/-- The fixed top segment may coalesce with short incoming segments.
A distinct incoming color is separated even for an unbounded prefix. -/
structure Score (v : Vec) (b base : Nat) (head : Option Color) (t : RT) : Prop where
  size : sz t ≤ b + v.cost
  hi : ∀ k, total 2 k t = v.high k
  lo : ∀ k, total 1 k t = v.low k
  unary : ∀ k c n, (n+b < 100 ∨ head ≠ some c) →
    lines k c n t = base + v.path k + (if head = some c then 0 else pay k n)

variable {t : RT} {v : Vec} {b u : Nat} {h : Option Color}

theorem Score.relax {B : Nat} (s : Score v b u h t) (le : b ≤ B) :
    Score v B u h t :=
  ⟨by have := s.size; omega,s.hi,s.lo,fun k c n h' => s.unary k c n (h'.imp_left (by omega))⟩

theorem Score.blank (s : Score v b u h t) (small : b < 100) (k) :
    lines k 0 0 t = u + v.path k := by
  simp [s.unary k 0 0 (.inl (by omega))]

theorem lines_wrap (c d : Color) (k n m) (t : RT) :
    lines k c n (wrap d (m+1) t) =
    (if c = d then 0 else pay k n) +
      lines k d ((if c = d then n else 0) + (m+1)) t := by
  induction m generalizing c n with
  | zero => rw [wrap,lines_up,wrap]; split <;> simp
  | succ m ih =>
    rw [wrap,lines_up,ih]
    split <;> simp [Nat.add_assoc,show 1 + (m+1) = m+2 by omega]

theorem Score.fixed (s : Score v b u h t) (c : Color) {m : Nat} (pos : 0 < m)
    (small : b+m < 100) :
    Score v (b+m) (u + if h = some c then 0 else 1) (some c) (wrap c m t) := by
  refine ⟨by rw [size_wrap]; have := s.size; omega,fun k => by rw [total_wrap,s.hi],
    fun k => by rw [total_wrap,s.lo],?_⟩
  intro k d n hn
  cases m with
  | zero => omega
  | succ m =>
    rw [lines_wrap]
    have bound : ((if d = c then n else 0) + (m+1)) + b < 100 := by
      split
      · next e => subst d; simp at hn; omega
      · omega
    rw [s.unary _ _ _ (.inl bound)]
    have e : pay k ((if d = c then n else 0) + (m+1)) = 1 := by
      generalize (if d = c then n else 0) = q at bound ⊢
      unfold pay bit; (repeat first | omega | split)
    rw [e]
    by_cases eq : d = c <;> simp [eq,Ne.symm] <;> split <;> omega

def Vec.run (m : Nat) (v : Vec) : Vec := ⟨v.x,v.y,m::v.z⟩
theorem Score.active (s : Score v b u h t) (c : Color) (m : Nat) (sep : h ≠ some c) :
    Score (v.run m) b (u+1) (some c) (wrap c (100*(m+1)) t) := by
  refine ⟨?_,fun k => by rw [total_wrap,s.hi]; rfl,fun k => by rw [total_wrap,s.lo]; rfl,?_⟩
  · rw [size_wrap]
    have := s.size
    simp [Vec.run,Vec.cost] at this ⊢; omega
  intro k d n hn
  rw [show 100*(m+1) = 100*m+99+1 by omega,lines_wrap,s.unary _ _ _ (.inr sep),if_neg sep]
  have bound : (if d = c then n else 0) < 100 := by
    split
    · next e => subst d; simp at hn; omega
    · omega
  have e : pay k ((if d = c then n else 0) + (100*m+99+1)) = 1+bit (k ≤ m) := by
    generalize (if d = c then n else 0) = q at bound ⊢
    unfold pay bit; (repeat first | omega | split)
  rw [e]
  by_cases eq : d = c <;> simp [eq,Ne.symm,Vec.run,Vec.path] <;> omega

end Tree3.Measure
end

-- Tree3/Split.lean
section
namespace Tree3
open Binary Comb RT Book

variable {l m f g a b : List RT} {r : RT → RT → Prop}

theorem Matches.len (e : Matches r a b) : a.length ≤ b.length := by
  obtain ⟨f,inj,_⟩ := e; exact slot_length f inj

theorem Matches.append (h : Matches r l m) (k : Matches r a b) : Matches r (l++a) (m++b) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := k
  let w (i : Fin (l++a).length) : Fin (m++b).length :=
    if hi : i.val < l.length then ⟨(u ⟨i.val,hi⟩).val,by simp; omega⟩
    else ⟨m.length + (v ⟨i.val-l.length,by have := i.isLt; simp at this; omega⟩).val,by simp⟩
  refine ⟨w,?_,?_⟩
  · intro i j eq
    have he := congrArg Fin.val eq
    simp only [w] at he
    split at he <;> split at he <;> dsimp only at he
    · have h1 := congrArg Fin.val (hu (Fin.ext he)); exact Fin.ext h1
    · omega
    · omega
    · have hv' := congrArg Fin.val (hv (Fin.ext (Nat.add_left_cancel he)))
      simp at hv'; exact Fin.ext (by omega)
  · intro i
    simp only [w,List.get_eq_getElem]
    split <;> dsimp only
    next hi =>
      rw [List.getElem_append_left hi,List.getElem_append_left (by omega)]
      exact eu _
    next hi =>
      have lt := i.isLt; simp at lt
      rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
      simpa using ev ⟨i.val-l.length,by omega⟩

private def Chooses (f l : List RT) (p : Fin l.length → Prop) :=
  ∃ g : Fin f.length → Fin l.length, Function.Injective g ∧
    ∀ i, p (g i) ∧ Emb (f.get i) (l.get (g i))

private theorem choose_cons {p : Fin l.length → Prop} {x : RT}
    (j : Fin l.length) (hj : p j) (e : Emb x (l.get j))
    (h : Chooses f l (fun i => p i ∧ i ≠ j)) : Chooses (x::f) l p := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨Fin.cases j g,?_,?_⟩
  · intro i k
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact fun _ => rfl
      | succ k => exact fun he => False.elim ((h k).1.2 he.symm)
    | succ i =>
      induction k using Fin.cases with
      | zero => exact fun he => False.elim ((h i).1.2 he)
      | succ k => exact fun he => congrArg Fin.succ (hg he)
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨hj,e⟩
    | succ i => exact ⟨(h i).1.1,(h i).2⟩

private theorem partition_slots {p q : Fin l.length → Prop}
    (h : Chooses f l (fun i => p i ∨ q i)) :
    ∃ a b, f.Perm (a++b) ∧ Chooses a l p ∧ Chooses b l q := by
  induction f generalizing p q with
  | nil =>
    have empty (s) : Chooses [] l s := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact ⟨[],[],.refl _,empty _,empty _⟩
  | cons x f ih =>
    obtain ⟨g,hg,h⟩ := h
    have ne (i : Fin f.length) : g i.succ ≠ g 0 := fun e => Fin.succ_ne_zero i (hg e)
    rcases (h 0).1 with hp|hq
    · obtain ⟨a,b,pm,ca,cb⟩ := ih (p := fun i => p i ∧ i ≠ g 0) (q := q)
        ⟨fun i => g i.succ,fun _ _ e => Fin.succ_inj.mp (hg e),
         fun i => ⟨((h i.succ).1).imp_left (fun h => ⟨h,ne i⟩),(h i.succ).2⟩⟩
      exact ⟨x::a,b,pm.cons _,choose_cons _ hp (h 0).2 ca,cb⟩
    · obtain ⟨a,b,pm,ca,cb⟩ := ih (p := p) (q := fun i => q i ∧ i ≠ g 0)
        ⟨fun i => g i.succ,fun _ _ e => Fin.succ_inj.mp (hg e),
         fun i => ⟨((h i.succ).1).imp_right (fun h => ⟨h,ne i⟩),(h i.succ).2⟩⟩
      exact ⟨a,x::b,(pm.cons _).trans List.perm_middle.symm,ca,choose_cons _ hq (h 0).2 cb⟩

theorem Matches.divide (e : Matches Emb f (l++m)) :
    ∃ a b, f.Perm (a++b) ∧ Matches Emb a l ∧ Matches Emb b m := by
  obtain ⟨g,hg,h⟩ := e
  obtain ⟨a,b,pm,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := partition_slots (f := f) (l := l++m)
    (p := fun i => i.val < l.length) (q := fun i => l.length ≤ i.val)
    ⟨g,hg,fun i => ⟨Nat.lt_or_ge _ _,h i⟩⟩
  have bnd (i) := (eu i).1
  have low (j) : l.length ≤ (v j).val := (ev j).1
  have high (j) : (v j).val-l.length < m.length := by
    have := (v j).isLt; simp at this; have := low j; omega
  refine ⟨a,b,pm,⟨fun i => ⟨_,bnd i⟩,fun _ _ he => by have h1 := congrArg Fin.val he; exact hu (Fin.ext h1),?_⟩,
    ⟨fun j => ⟨_,high j⟩,?_,?_⟩⟩
  · intro i
    have := (eu i).2
    rw [List.get_eq_getElem (l := l++m),List.getElem_append_left (bnd i)] at this
    exact this
  · intro i j eq
    have := congrArg Fin.val eq
    simp at this; have := low i; have := low j
    exact hv (Fin.ext (by omega))
  · intro j
    have := (ev j).2
    rw [List.get_eq_getElem (l := l++m),List.getElem_append_right (low j)] at this
    exact this

theorem perm_forest (p : f.Perm (a++b)) : forestSize f = forestSize a + forestSize b := by
  have e := perm_size 0 p
  rw [sz,sz,forest_add] at e; omega

theorem Matches.whole (h : Matches Emb f g) (k : Matches Emb g m) : Matches Emb f m :=
  Matches.trans (r := Emb) (fun _ _ _ => Emb.trans) h k

theorem Matches.single {x : RT} (h : Matches Emb f [x]) :
    f = [] ∨ ∃ y, f = [y] ∧ Emb y x := by
  have le := h.len
  match f with
  | [] => exact .inl rfl
  | [y] =>
    obtain ⟨p,_,ep⟩ := h
    have e := ep 0
    rw [show p 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at e
    exact .inr ⟨_,rfl,e⟩
  | _::_::_ => simp at le

end Tree3
end

-- Tree3/Moving.lean
section
namespace Tree3.Measure
open RT Comb Classical
noncomputable section

theorem pool_distinct : (pool 2).Nodup := by
  let key (x : RT) := (color x,(kids x).map color)
  have h : ((pool 2).map key).Nodup := by unfold key; decide
  rw [List.Nodup,List.pairwise_map] at h
  exact h.imp (by intro a b he e; exact he (congrArg key e))

theorem pool_small : ∀ t ∈ pool 2, sz t ≤ 2 := by decide

theorem times (f : RT → Nat) (n : Nat) (a : RT) :
    ((List.replicate n a).map f).sum = n * f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

def Vec.put (a : RT) (n : Nat) (v : Vec) : Vec :=
  if sz a = 2 then ⟨n::v.x,v.y,v.z⟩ else ⟨v.x,n::v.y,v.z⟩

inductive Moving : List RT → Vec → List RT → Prop
  | nil : Moving [] 0 []
  | skip {a p v l} (h : Moving p v l) : Moving (a::p) v l
  | use {a p v l} (n : Nat) (ha : sz a ≤ 2) (h : Moving p v l) :
      Moving (a::p) (v.put a n) (List.replicate (100*(n+1)) a ++ l)

variable {p l s : List RT} {v : Vec} {a : RT}

theorem Moving.part (h : Moving p v l) : l ⊆ p := by
  induction h with
  | nil => exact List.Subset.refl _
  | skip _ ih => exact fun _ he => List.mem_cons_of_mem _ (ih he)
  | use _ _ _ ih =>
    intro x hx
    simp only [List.mem_append,List.mem_replicate] at hx
    exact List.mem_cons.mpr (hx.imp And.right (fun e => ih e))

theorem Moving.bulk (h : Moving p v l) (P : RT → Prop) : ∃ m, tally P l = 100*m := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨(n+1)*bit (P a)+m,?_⟩
    unfold tally at *
    rw [List.map_append,List.sum_append,times,hm,Nat.mul_add 100 _ m,Nat.mul_assoc]

theorem Moving.round (h : Moving p v l) (small : s.length < 100) (P : RT → Prop) :
    tally P (l++s)/100 = tally P l/100 := by
  obtain ⟨m,hm⟩ := h.bulk P
  have := tally_le P s
  rw [show tally P (l++s) = tally P l + tally P s by simp [tally],hm]; omega

def exactTest (r k : Nat) (l : List RT) (a : RT) :=
  if sz a = r then bit (k < tally (· = a) l/100) else 0

theorem Moving.reduce (h : Moving p v l) (small : s.length < 100) (r k : Nat) :
    test r k (l++s) = exactTest r k l := by
  funext a
  unfold test exactTest
  split
  next eq =>
    have aux : tally (fun x => r < sz x ∨ x = a) l =
        tally (fun x => r < sz x) l + tally (· = a) l := by
      clear h
      induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]
        by_cases e : t = a
        · subst t; simp [eq,bit]; omega
        · simp [e,bit,Nat.add_assoc]
    obtain ⟨m,hm⟩ := h.bulk (fun x => r < sz x)
    unfold more incl
    rw [h.round small,h.round small,aux,hm]
    unfold bit; split <;> split <;> omega
  · rfl

theorem no_tally {a : RT} (ne : a ∉ l) : tally (· = a) l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp at ne
    simp [tally,bit,Ne.symm ne.1] at ih ⊢
    exact ih ne.2

theorem Moving.hist (h : Moving p v l) (nd : p.Nodup) (k : Nat) :
    (p.map (exactTest 2 k l)).sum = hits v.x k ∧
    (p.map (exactTest 1 k l)).sum = hits v.y k := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @skip a p v l h ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have nz := no_tally (l := l) (a := a) (fun ha => ne (h.part ha))
    have e (r) : exactTest r k l a = 0 := by simp [exactTest,nz,bit]
    simp only [List.map_cons,List.sum_cons,e,Nat.zero_add]
    exact ih nd
  | @use a p v l n ha h ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,y⟩ := ih nd
    let u := List.replicate (100*(n+1)) a ++ l
    have eq (r) : p.map (exactTest r k u) = p.map (exactTest r k l) := by
      apply List.map_inj_left.mpr
      intro b hb
      have nb : a ≠ b := fun e => ne (e.symm ▸ hb)
      have e : tally (· = b) u = tally (· = b) l := by
        unfold u tally
        rw [List.map_append,List.sum_append,times]; simp [bit,nb]
      rw [exactTest,exactTest,e]
    have nz := no_tally (l := l) (a := a) (fun ha => ne (h.part ha))
    have ea : tally (· = a) u = 100*(n+1) := by
      unfold u tally
      rw [List.map_append,List.sum_append,times]
      unfold tally at nz
      simp [bit] at nz ⊢; omega
    have e (r) : exactTest r k u a = if sz a = r then bit (k ≤ n) else 0 := by
      rw [exactTest,ea]; split
      · unfold bit; split <;> split <;> omega
      · rfl
    unfold u at e eq
    simp only [List.map_cons,List.sum_cons,e,eq,x,y]
    have := sz_pos a
    rcases (show sz a = 1 ∨ sz a = 2 by omega) with he|he <;> simp [he,Vec.put]

theorem Moving.large (h : Moving p v l) :
    tally (fun x => 2 < sz x) l = 0 ∧
    tally (fun x => 1 < sz x) l = 100*units v.x := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n ha h ih =>
    unfold tally at *
    rw [List.map_append,List.sum_append,times,List.map_append,List.sum_append,times]
    have := sz_pos a
    rcases (show sz a = 1 ∨ sz a = 2 by omega) with he|he <;>
      simp [bit,he,Vec.put] at ih ⊢ <;> omega

theorem Moving.gains (h : Moving (pool 2) v l) (small : s.length < 100) (k : Nat) :
    gain 2 k (l++s) = v.high k ∧ gain 1 k (l++s) = v.low k := by
  obtain ⟨x,y⟩ := h.hist pool_distinct k
  obtain ⟨ex,ey⟩ := h.large
  unfold gain bonus more Vec.high Vec.low
  rw [h.reduce small,h.reduce small,x,y,h.round small,h.round small,ex,ey]; omega
end
end Tree3.Measure
end

-- Tree3/Combine.lean
section
namespace Tree3.Measure
open RT Comb Book

structure Scores (v : Vec) (b u : Nat) (l : List RT) : Prop where
  size : forestSize l ≤ b + v.cost
  hi : ∀ k, (l.map (total 2 k)).sum = v.high k
  lo : ∀ k, (l.map (total 1 k)).sum = v.low k
  unary : ∀ k, (l.map (lines k 0 0)).sum = u + v.path k

variable {x : RT} {v w : Vec} {b u e d : Nat} {hh : Option Color} {l s p : List RT}

theorem Scores.nil : Scores 0 0 0 [] := ⟨Nat.le_refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Score.singleton (h : Score v b u hh x) (sm : b < 100) : Scores v b u [x] := by
  refine ⟨by rw [forestSize,forestSize,Nat.add_zero]; exact h.size,?_,?_,?_⟩
  · simp [h.hi]
  · simp [h.lo]
  · simp [h.blank sm]

theorem Scores.add (a : Scores v b u l) (z : Scores w e d s) :
    Scores (v+w) (b+e) (u+d) (l++s) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [forest_add,Vec.add_cost]; have := a.size; have := z.size; omega
  · simp [a.hi,z.hi]
  · simp [a.lo,z.lo]
  · intro k; simp [a.unary,z.unary]; omega

theorem Score.leaf (c) : Score 0 1 0 none (Comb.leaf c) := by
  refine ⟨Nat.le_refl _,?_,?_,?_⟩
  · intro k; rw [Comb.leaf,total_node,gain_small _ _ (by simp)]; rfl
  · intro k; rw [Comb.leaf,total_node,gain_small _ _ (by simp)]; rfl
  · intro k d n _; rw [lines_end]; simp; rfl

theorem tiny_score (h : sz x ≤ 2) :
    (∀ r k, total r k x = 0) ∧ ∀ k, lines k 0 0 x = sz x - 1 := by
  cases x with
  | node c l =>
    have := length_le_size l
    rw [sz] at h
    match l with
    | [] =>
      exact ⟨fun r k => by rw [total_node,gain_small _ _ (by simp)]; rfl,
        fun k => by rw [lines,pay0]; rfl⟩
    | [a] =>
      cases a with
      | node d s =>
        have := length_le_size s
        simp only [forestSize,sz] at h
        rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0)]
        refine ⟨fun r k => ?_,fun k => ?_⟩
        · simp only [total_node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            gain_small _ _ (by simp : [node d []].length < 100),
            gain_small _ _ (by simp : ([] : List RT).length < 100)]; rfl
        · rw [lines,lines]
          have e : pay k 1 = 1 := by unfold pay bit; split <;> split <;> omega
          simp [e,sz,forestSize]
    | _::_::_ => simp only [List.length_cons] at *; omega

theorem tiny_list (h : ∀ x ∈ l, sz x ≤ 2) : ∃ u, Scores 0 (forestSize l) u l := by
  induction l with
  | nil => exact ⟨0,.nil⟩
  | cons a l ih =>
    obtain ⟨u,ih⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    obtain ⟨zero,one⟩ := tiny_score (h a (by simp))
    refine ⟨sz a - 1 + u,by
      refine ⟨Nat.le_refl _,?_,?_,?_⟩
      · simp [zero,ih.hi]
      · simp [zero,ih.lo]
      · intro k; rw [List.map_cons,List.sum_cons,one,ih.unary,Nat.add_assoc]⟩

theorem Moving.scores (h : Moving p v l) : forestSize l ≤ v.cost ∧ ∀ k, (l.map (lines k 0 0)).sum = v.path k := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n ha _ ih =>
    obtain ⟨_,one⟩ := tiny_score ha
    have := sz_pos a
    have cases' : sz a = 1 ∨ sz a = 2 := by omega
    constructor
    · rw [forest_add,forest_sum (List.replicate _ _),times]
      have h := ih.1
      rcases cases' with he|he <;> simp [Vec.cost,Vec.put,he] at h ⊢ <;> omega
    · intro k
      rw [List.map_append,List.sum_append,times,one,ih.2]
      rcases cases' with he|he <;> simp [Vec.path,Vec.put,he] <;> omega

theorem Moving.zero (h : Moving p v l) :
    (∀ r k, (l.map (total r k)).sum = 0) := by
  induction h with
  | nil => exact fun _ _ => rfl
  | skip _ ih => exact ih
  | use n ha _ ih =>
    intro r k
    rw [List.map_append,List.sum_append,times,(tiny_score ha).1,ih,Nat.mul_zero]

theorem Moving.branch (h : Moving (pool 2) v l) (g : Scores w b u s)
    (small : s.length < 100) (large : 2 ≤ (l++s).length) (c) :
    Score (v+w) (b+1) (u+2) none (node c (l++s)) := by
  have joined := h.scores
  refine ⟨?_,?_,?_,?_⟩
  · rw [sz,forest_add,Vec.add_cost]; have := g.size; omega
  · intro k
    rw [total_node,(h.gains small k).1,List.map_append,List.sum_append,h.zero,
      Nat.zero_add,g.hi,Vec.add_high]
  · intro k
    rw [total_node,(h.gains small k).2,List.map_append,List.sum_append,h.zero,
      Nat.zero_add,g.lo,Vec.add_low]
  · intro k d n _
    rw [lines_branch _ _ _ _ large,List.map_append,List.sum_append,joined.2,g.unary,Vec.add_path]; simp; omega

end Tree3.Measure
end

-- Tree3/Reserve.lean
section
namespace Tree3.Measure
open Book RT Binary Comb

/-- The moving copies can be shortened in place, regardless of the other children. -/
def Room (i : Nat) (l f s : List RT) :=
  ∀ (c : Color) (p q y z : List RT), Matches (Fits i) y z →
    Fits i (node c (p++l++(q++f++y))) (node c (p++q++s++z))

variable {p l f a b : List RT} {v : Vec} {i : Nat}

theorem Matches.fitted (h : Tree3.Matches Emb a b) : Tree3.Matches (Fits i) a b := by
  obtain ⟨g,hg,e⟩ := h; exact ⟨g,hg,fun j => .of_emb (e j)⟩

theorem room_empty (e : Tree3.Matches Emb f l) : Room i [] f l := by
  intro c p q y z he
  simp only [List.append_nil,List.append_assoc]
  have r (w) : Tree3.Matches (Fits i) w w := .refl (fun _ => .of_emb (.refl _)) _
  exact Fits.root ((r p).append ((r q).append ((Matches.fitted e).append he)))

def Dim.put (t : RT) (d : Dim) : Dim :=
  if sz t = 2 then ⟨d.x+1,d.y,d.z⟩ else ⟨d.x,d.y+1,d.z⟩

theorem Dim.put_n (t : RT) (d) : (Dim.put t d).n = d.n + 1 := by
  unfold Dim.put; split <;> simp [Dim.n] <;> omega

theorem Vec.unput {t : RT} {d : Dim} (h : v.dim = d.put t) :
    ∃ j w, v = Vec.put t j w ∧ w.dim = d := by
  cases v with
  | mk x y z =>
    by_cases eq : sz t = 2
    · cases x with
      | nil => simp [Vec.dim,Dim.put,eq] at h
      | cons j x =>
        refine ⟨j,⟨x,y,z⟩,by simp [Vec.put,eq],?_⟩
        cases d; simp [Vec.dim,Dim.put,eq] at h ⊢; exact h
    · cases y with
      | nil => simp [Vec.dim,Dim.put,eq] at h
      | cons j y =>
        refine ⟨j,⟨x,y,z⟩,by simp [Vec.put,eq],?_⟩
        cases d; simp [Vec.dim,Dim.put,eq] at h ⊢; exact h

theorem room_add {t : RT} {k j : Nat} (h : Room i l b p)
    (e : Tree3.Matches Emb a (List.replicate k t)) (le : i+a.length ≤ k) :
    Room i (List.replicate j t ++ l) (a++b) (List.replicate k t ++ p) := by
  intro c u q y z he
  have first : Tree3.Matches Emb (List.replicate i t ++ a) (List.replicate k t) := by
    have all (x) (hx : x ∈ List.replicate i t ++ a) : Emb x t := by
      rcases List.mem_append.mp hx with hx|hx
      · rw [(List.mem_replicate.mp hx).2]; exact .refl _
      · obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨g,_,sub⟩ := e
        have k := sub m
        rw [List.get_eq_getElem (l := List.replicate _ _),List.getElem_replicate] at k
        exact k
    have len : (List.replicate i t ++ a).length ≤ (List.replicate k t).length := by simpa using le
    refine ⟨fun j => j.castLE len,fun _ _ eq => Fin.ext (by simpa using congrArg Fin.val eq),?_⟩
    intro j
    rw [List.get_eq_getElem (l := List.replicate _ _),List.getElem_replicate]
    exact all _ (List.get_mem _ _)
  have step := Fits.repeat_middle i j c t u (l++(q++(a++b)++y))
  have mid := h c (u++List.replicate i t) (q++a) y z he
  have fin : Tree3.Matches Emb (u++List.replicate i t++(q++a)++p++z)
      (u++q++(List.replicate k t++p)++z) := by
    have pm := (List.perm_append_comm (l₁ := List.replicate i t) (l₂ := q)).append_right a
    rw [List.append_assoc,List.append_assoc] at pm
    have start := (perm_matches pm).whole ((Tree3.Matches.refl Emb.refl q).append first)
    have end' := ((Tree3.Matches.refl Emb.refl u).append start).append
      (Tree3.Matches.refl Emb.refl (p++z))
    simp only [List.append_assoc] at end' ⊢; exact end'
  simp only [List.append_assoc] at step mid fin ⊢
  exact step.trans (mid.trans (Fits.of_emb (root_emb fin)))

theorem fits_perm {l m f g : List RT} (h : Room i l f m) (pm : f.Perm g) :
    Room i l g m := by
  intro c p q y z e
  exact (Fits.of_emb (perm_emb _ ((((pm.symm.append_left q).append_right y)).append_left _))).trans
    (h c p q y z e)

theorem group_plan {w : Word} (h : Groups p l w) (sub : p ⊆ pool 2)
    (hi : 10^16 ≤ i) {n : Nat} (cnt : n ≤ bigCount i w)
    (req : Tree3.Matches Emb f l) (small : f.length < 100) :
    ∃ d : Dim, d.n = n ∧ ∀ v : Vec, v.dim = d →
      ∃ m, Moving p v m ∧ Room i m f l ∧ (n = 0 ∧ m = [] ∨ 100 ≤ m.length) := by
  induction h generalizing f n with
  | nil =>
    have en : n = 0 := Nat.eq_zero_of_le_zero cnt
    refine ⟨0,en.symm,?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨[],.nil,room_empty req,.inl ⟨en,rfl⟩⟩
  | @cons t p k l w h ih =>
    obtain ⟨a,b,pm,ea,eb⟩ := req.divide
    have len := pm.length_eq
    rw [List.length_append] at len
    have hs : p ⊆ pool 2 := fun _ hx => sub (List.mem_cons_of_mem _ hx)
    rw [count_cell] at cnt
    by_cases short : n ≤ bigCount i w
    · obtain ⟨d,ed,make⟩ := ih hs short eb (by omega)
      refine ⟨d,ed,?_⟩
      intro v ev
      obtain ⟨m,mov,room,alt⟩ := make v ev
      have free : Room i m (a++b) (List.replicate k t ++ l) := by
        intro c u q y z e
        have mid := room c u (q++a) y z e
        have fin := ((Tree3.Matches.refl Emb.refl (u++q)).append ea).append
          (Tree3.Matches.refl Emb.refl (l++z))
        simp only [List.append_assoc] at mid fin ⊢
        exact mid.trans (Fits.of_emb (root_emb fin))
      exact ⟨_,.skip mov,fits_perm free pm.symm,alt⟩
    · have big : 100*i ≤ k := by split at cnt <;> omega
      obtain ⟨d,ed,make⟩ := ih hs (n := n-1) (by split at cnt <;> omega) eb (by omega)
      refine ⟨d.put t,by rw [Dim.put_n]; omega,?_⟩
      intro v ev
      obtain ⟨j,v,rfl,ew⟩ := Vec.unput ev
      obtain ⟨m,mov,room,_⟩ := make v ew
      exact ⟨_,.use j (pool_small _ (sub List.mem_cons_self)) mov,
        fits_perm (room_add room ea (by omega)) pm.symm,.inr
          (by rw [List.length_append,List.length_replicate]; omega)⟩

end Tree3.Measure
end

-- Tree3/Plans.lean
section
namespace Tree3.Measure
open RT Comb Book Binary

def weight (n : Nat) (f : List RT) (q : Bool := false) :=
  12*n + 3*forestSize f + if q then 8 else 0

def Guard (q : Bool) (t : RT) (h : Option Color) :=
  q = true → ∀ c, ¬ Unary c t → h ≠ some c

def Plan (i : Nat) (t : RT) (n : Nat) (f : List RT) (q : Bool) :=
  ∃ (d : Dim) (b u : Nat) (h : Option Color),
    d.n = n ∧ b+1 ≤ max 2 (weight n f q) ∧ Guard q t h ∧
    ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Matches Emb f [x] ∧ Fits i x t

def Front (b : Nat) (h : Option Color) (l : List RT) :=
  ∀ x, l = [x] → ∀ k c n, n+b < 100 ∨ h ≠ some c →
    lines k c n x = lines k 0 0 x + (if h = some c then 0 else pay k n)

def Bundle (i : Nat) (l : List RT) (n : Nat) (f : List RT) :=
  ∃ (d : Dim) (b u r : Nat) (h : Option Color),
    d.n = n ∧ b+r ≤ weight n f ∧ (n > 0 → r > 0) ∧
    ∀ v : Vec, v.dim = d →
    ∃ s, s.length = r ∧ Scores v b u s ∧ Front b h s ∧ Matches Emb f s ∧ Matches (Fits i) s l

variable {v : Vec} {b u i n : Nat} {h : Option Color} {l f g : List RT}
  {x t : RT} {c : Color} {q : Bool}

theorem Front.single (e : Score v b u h x) (sm : b < 100) : Front b h [x] := by
  intro y hy k c n hn
  simp at hy; subst y
  rw [e.blank sm]; exact e.unary _ _ _ hn

theorem Front.score (e : Scores v b u [x]) (g : Front b h [x]) : Score v b u h x := by
  obtain ⟨s,hi,lo,p⟩ := e
  simp only [forestSize,Nat.add_zero,List.map_singleton,List.sum_singleton] at s hi lo p
  exact ⟨s,hi,lo,fun k c n hn => by rw [g x rfl k c n hn,p]⟩

theorem Front.add {s : List RT} {a : Nat} {j : Option Color}
    (y : Front a j l) (z : Front b h s) :
    Front (a+b) (if l.length = 0 then h else j) (l++s) := by
  intro x e k c n hn
  cases l with
  | nil =>
    simp only [List.nil_append] at e
    simp only [List.length_nil,if_true] at hn ⊢
    exact z _ e _ _ _ (hn.imp_left (by omega))
  | cons t l =>
    simp at e; obtain ⟨rfl,rfl,rfl⟩ := e
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at hn ⊢
    exact y _ rfl _ _ _ (hn.imp_left (by omega))

theorem nothing (i : Nat) (x : RT) (q) : Plan i x 0 [] q := by
  cases x with
  | node c l =>
    refine ⟨0,1,0,none,rfl,by omega,by simp [Guard],?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨_,Score.leaf c,.nil _,Fits.of_emb (leaf_node _ _)⟩

theorem empty_bundle (i) (l) : Bundle i l 0 [] := by
  refine ⟨0,0,0,0,none,rfl,by omega,by omega,?_⟩
  intro v ev; rw [Vec.zero ev]
  exact ⟨[],rfl,.nil,by simp [Front],.nil _,.nil _⟩

theorem sub_match {t x : RT} (e : Matches Emb f [x]) (a : Emb x t) : Matches Emb f [t] :=
  e.whole (.cons a (.nil _))

theorem single_match (e : Emb x t) : Matches Emb [x] [t] := .cons e (.nil _)

theorem list_congr {a b s : List RT} (pm : f.Perm (a++b))
    (e : Matches Emb a l) (k : Matches Emb b s) : Matches Emb f (l++s) :=
  (perm_matches pm).whole (e.append k)

theorem bundle_cons {a b : List RT} {m : Nat}
    (pm : f.Perm (a++b)) (e : Plan i t n a false) (g : Bundle i l m b)
    (pos : 0 < weight n a) (sm : weight n a ≤ 90) :
    Bundle i (t::l) (n+m) f := by
  obtain ⟨d,B,u,h,ed,bd,_,make⟩ := e
  obtain ⟨D,C,w,r,j,eD,bc,ne,build⟩ := g
  have big : 2 ≤ weight n a := by unfold weight at *; simp at *; omega
  refine ⟨d+D,B+C,u+w,1+r,h,by rw [Dim.add_n,ed,eD],?_,by omega,?_⟩
  · rw [Nat.max_eq_right big] at bd
    unfold weight at *
    rw [perm_forest pm]
    simp only [Bool.false_eq_true,if_false] at bd bc ⊢; omega
  intro v ev
  obtain ⟨v,z,rfl,hv,hz⟩ := Vec.split ev
  obtain ⟨x,sx,ex,fx⟩ := make v hv
  obtain ⟨s,es,ss,fr,gs,ls⟩ := build z hz
  have small : B < 100 := by omega
  exact ⟨x::s,by rw [List.length_cons,es,Nat.add_comm],(sx.singleton small).add ss,
    (Front.single sx small).add fr,list_congr pm ex gs,.cons fx ls⟩

theorem pull_up (c : Color) (x : RT) (k : Nat)
    (req : Matches Emb f [wrap c k x]) :
    ∃ (j : Nat) (g : List RT), j ≤ k ∧ forestSize g + j ≤ forestSize f ∧
      Matches Emb g [x] ∧ ∀ y, Matches Emb g [y] → Matches Emb f [wrap c j y] := by
  induction k generalizing f with
  | zero => exact ⟨0,f,by omega,by omega,req,fun _ h => h⟩
  | succ k ih =>
    rcases req.single with rfl|⟨a,rfl,e⟩
    · exact ⟨0,[],by omega,by omega,.nil _,fun _ _ => .nil _⟩
    cases a with
    | node d l =>
      rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,mat⟩
      · rw [List.mem_singleton] at hy; subst y
        obtain ⟨j,g,hj,hs,hg,h⟩ := ih (single_match he)
        exact ⟨j,g,by omega,hs,hg,h⟩
      · obtain ⟨j,g,hj,hs,hg,h⟩ := ih mat
        refine ⟨j+1,g,by omega,by simp [forestSize,sz]; omega,hg,?_⟩
        exact fun y ey => single_match (root_emb (h y ey))

theorem guard_run (q : Bool) (c : Color) (k : Nat) (t : RT) :
    Guard q (wrap c (k+1) t) (some c) := by
  intro _ d no eq
  have := Option.some.inj eq; subst d; exact no ⟨_,rfl⟩

theorem plan_run {k : Nat} {w : Word} (hi : 10^16 ≤ i) (stop : ¬ Unary c t)
    (req : Matches Emb f [wrap c (k+1) t]) (sm : weight n f q ≤ 90)
    (cnt : n ≤ (if 100*i ≤ k+1 then 1 else 0) + bigCount i w)
    (ih : ∀ (m : Nat) (g : List RT) (e : Bool), Matches Emb g [t] →
      weight m g e ≤ 90 → m ≤ bigCount i w → Plan i t m g e) :
    Plan i (wrap c (k+1) t) n f q := by
  obtain ⟨j,g,le,szg,mg,restore⟩ := pull_up _ _ _ req
  by_cases enough : n ≤ bigCount i w
  · obtain ⟨d,b,u,h,ed,bd,_,make⟩ := ih n g false mg
      (by unfold weight at *; split at sm <;> simp <;> omega) enough
    by_cases drop : j = 0 ∧ q = false
    · obtain ⟨rfl,rfl⟩ := drop
      refine ⟨d,b,u,h,ed,by unfold weight at *; simp at bd ⊢; omega,by simp [Guard],?_⟩
      intro v ev
      obtain ⟨x,sx,ex,fx⟩ := make v ev
      exact ⟨_,sx,restore x ex,fx.trans (Fits.of_emb (sub_wrap _ _ _))⟩
    · let a := max j 1
      have ba : b+a+1 ≤ max 2 (weight n f q) := by
        unfold weight at bd ⊢
        unfold a
        cases q <;> simp at drop bd ⊢ <;> omega
      refine ⟨d,b+a,u+(if h = some c then 0 else 1),some c,ed,ba,guard_run _ _ _ _,?_⟩
      intro v ev
      obtain ⟨x,sx,ex,fx⟩ := make v ev
      exact ⟨_,sx.fixed c (by unfold a; omega : 0 < a) (by omega),
        sub_match (restore x ex) (Comb.wrap_mono (Nat.le_max_left j 1) (.refl _)),
        (fx.wrap_mono a).trans (Fits.of_emb (Comb.wrap_mono (by unfold a; omega) (.refl _)))⟩
  · have long : 100*i ≤ k+1 := by split at cnt <;> omega
    obtain ⟨⟨a,b,r⟩,B,u,h,ed,bd,guard,make⟩ := ih (n-1) g true mg
      (by unfold weight at *; simp; split at sm <;> omega) (by split at cnt <;> omega)
    refine ⟨⟨a,b,r+1⟩,B,u+1,some c,?_,?_,guard_run _ _ _ _,?_⟩
    · simp [Dim.n] at ed ⊢; omega
    · unfold weight at bd ⊢; simp at bd; split <;> omega
    rintro ⟨x,y,z⟩ ev
    cases z with
    | nil => simp [Vec.dim] at ev
    | cons m z =>
      simp [Vec.dim] at ev
      obtain ⟨t',st,et,ft⟩ := make ⟨x,y,z⟩ (by simpa [Vec.dim] using ev)
      have hj : j ≤ 100*(m+1) := by unfold weight at sm; split at sm <;> omega
      exact ⟨_,st.active c m (guard rfl c stop),
        sub_match (restore _ et) (Comb.wrap_mono hj (.refl _)),
        (ft.wrap_mono _).trans ((Fits.wrap_cut i _ c t).trans
          (Fits.of_emb (Comb.wrap_mono (by omega) (.refl _))))⟩

end Tree3.Measure
end

-- Tree3/Request.lean
section

namespace Tree3.Measure
open RT Comb Book Binary
variable {v : Vec} {l f g : List RT} {x : RT} {n : Nat} {q : Bool} {c : Color}

theorem take_two (e : Matches Emb f l) (many : 2 ≤ l.length) :
    ∃ g, Matches Emb f g ∧ Matches Emb g l ∧ 2 ≤ g.length ∧
         forestSize g ≤ forestSize f + 2 := by
  match f with
  | [] =>
    match l with
    | [] | [_] => simp at many
    | node a _ :: node b _ :: _ =>
      exact ⟨[leaf a,leaf b],.nil _,.cons (leaf_node _ _) (.cons (leaf_node _ _) (.nil _)),
        Nat.le_refl _,Nat.le_refl _⟩
  | [x] =>
    obtain ⟨g,_,sub⟩ := e
    let j := g 0
    let i : Fin l.length := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : i ≠ j := by
      intro he; have h := congrArg Fin.val he; unfold i at h; split at h <;> simp at h <;> omega
    let y := leaf (color (l.get i))
    have ey : Emb y (l.get i) := by unfold y; cases l.get i; exact leaf_node _ _
    let w : Fin 2 → Fin l.length := fun k => if k = 0 then i else j
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    refine ⟨[y,x],.skip _ (.refl Emb.refl _),⟨w,?_,?_⟩,Nat.le_refl _,?_⟩
    · intro a b
      rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> simp [w,ne,Ne.symm ne]
    · intro k
      rcases two k with rfl|rfl
      · exact ey
      · exact sub 0
    · simp [forestSize,y,leaf,sz]; omega
  | a::b::m => exact ⟨_,.refl Emb.refl _,e,by simp,by omega⟩

def Lift (c : Color) (f g : List RT) :=
  ∀ s, Matches Emb g s → Matches Emb f [node c s]

theorem lift_down (e : Matches Emb f [node c l]) :
    (Matches Emb f l ∧ Lift c f f) ∨
    ∃ g, Matches Emb g l ∧ forestSize g + 1 ≤ forestSize f ∧ Lift c f g := by
  rcases e.single with rfl|⟨y,rfl,he⟩
  · exact .inl ⟨.nil _,fun _ _ => .nil _⟩
  cases y with
  | node d m =>
    rcases Emb.node_iff.mp he with ⟨t,ht,et⟩|⟨rfl,em⟩
    · have aux {s : List RT} : Matches Emb [node d m] s → Matches Emb [node d m] [node c s] := by
        rintro ⟨p,_,h⟩
        exact single_match (.down (List.get_mem _ (p 0)) (h 0))
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      exact .inl ⟨⟨fun _ => j,fun a b _ => (show ∀ a b : Fin 1, a = b by decide) a b,fun k => by
        rw [show k = 0 from (show ∀ i : Fin 1, i = 0 by decide) k]; exact et⟩,fun _ => aux⟩
    · exact .inr ⟨m,em,by simp [forestSize,sz],fun _ h => single_match (root_emb h)⟩

theorem prepare (e : Matches Emb f [node c l]) (ne : l.length ≠ 1) (n : Nat) (q : Bool) :
    ∃ g, Matches Emb g l ∧ Lift c f g ∧ weight n g ≤ weight n f q ∧
      (q = true → l = [] ∨ 2 ≤ g.length) ∧ (g = f ∨ weight n g + 2 ≤ weight n f q) := by
  cases q with
  | false =>
    rcases lift_down e with ⟨m,h⟩|⟨g,m,s,h⟩
    · exact ⟨f,m,h,Nat.le_refl _,by simp,.inl rfl⟩
    · exact ⟨g,m,h,by simp [weight]; omega,by simp,.inr (by simp [weight]; omega)⟩
  | true =>
    have base : ∃ g, Matches Emb g l ∧ forestSize g ≤ forestSize f ∧ Lift c f g := by
      rcases lift_down e with ⟨m,h⟩|⟨g,m,s,h⟩
      · exact ⟨f,m,Nat.le_refl _,h⟩
      · exact ⟨g,m,by omega,h⟩
    obtain ⟨g,m,s,h⟩ := base
    by_cases nil : l = []
    · exact ⟨g,m,h,by simp [weight]; omega,fun _ => .inl nil,.inr (by simp [weight]; omega)⟩
    have pos := List.length_pos_iff.mpr nil
    obtain ⟨a,ga,al,len,sz⟩ := take_two m (by omega)
    exact ⟨a,al,fun _ k => h _ (ga.whole k),by simp [weight]; omega,fun _ => .inr len,
      .inr (by simp [weight]; omega)⟩

theorem tiny_front (h : ∀ x ∈ l, sz x ≤ 2) : ∃ a, Front (forestSize l) a l := by
  by_cases len : l.length = 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    have hx := h x (by simp)
    cases x with
    | node c r =>
      have := length_le_size r
      rw [sz] at hx
      match r with
      | [] => exact ⟨none,Front.single (Score.leaf c) (by change 1 < 100; decide)⟩
      | [y] =>
        cases y with
        | node d p =>
          have := length_le_size p
          simp [forestSize,sz] at hx
          rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
          exact ⟨some c,Front.single ((Score.leaf d).fixed c (by decide : 0 < 1) (by decide))
             (by change 2 < 100; decide)⟩
      | _::_::_ => simp at *; omega
  · exact ⟨none,by intro x eq; simp [eq] at len⟩

theorem Moving.empty (h : Moving l v f) (z : v.dim.n = 0) : f = [] := by
  induction h with
  | nil => rfl
  | skip _ ih => exact ih z
  | use _ _ _ _ => unfold Vec.put at z; split at z <;> simp [Vec.dim,Dim.n] at z <;> omega

theorem Scores.prepend {s : List RT} {v : Vec} {b u a : Nat} (h : Scores 0 (forestSize f) a f)
    (g : Scores v b u s) : Scores v (forestSize f+b) (a+u) (f++s) := h.add g

end Tree3.Measure
end

-- Tree3/Daughters.lean
section
namespace Tree3.Measure
open RT Binary Comb Book

def Daughters (i : Nat) (t : RT) (c : Color) (n : Nat) (g : List RT) :=
  ∃ (d : Dim) (b u r : Nat) (h : Option Color), d.n = n ∧
    b+r ≤ weight n g ∧ (n > 0 → r > 0) ∧ g.length ≤ r ∧
    ∀ v : Vec, v.dim = d → ∃ l, Fits i (node c l) t ∧ Matches Emb g l ∧
      (r ≤ 1 → l.length = r ∧ Scores v b u l ∧ Front b h l) ∧
      (2 ≤ r → Score v (b+1) (u+2) none (node c l))

variable {i n : Nat} {t : RT} {g f l : List RT} {c : Color} {q : Bool}

theorem Vec.nonempty (d : Dim) : ∃ v : Vec, v.dim = d :=
  ⟨⟨List.replicate d.x 0,List.replicate d.y 0,List.replicate d.z 0⟩,by simp [Vec.dim]⟩

theorem Vec.void {v : Vec} (h : v.dim.n = 0) : v = 0 := by
  apply Vec.zero
  change Dim.mk _ _ _ = Dim.mk 0 0 0
  simp only [Dim.n,Vec.dim] at h
  simp only [Dim.mk.injEq]; omega

theorem combine {small big : List RT} {a : Word} {k m : Nat}
    (pm : l.Perm (small++big)) (gs : Groups (pool 2) small a)
    (hi : 10^16 ≤ i) (cnt : k ≤ bigCount i a)
    (req : Matches Emb g (small++big)) (bound : weight (k+m) g ≤ 90)
    (ih : ∀ f, Matches Emb f big → weight m f ≤ 90 → Bundle i big m f) :
    Daughters i (node c l) c (k+m) g := by
  obtain ⟨p,z,perm,ps,zb⟩ := req.divide
  have decomp := perm_forest perm
  have len := perm.length_eq
  rw [List.length_append] at len
  have lp := length_le_size p
  have cost : weight (k+m) g = 12*k+3*forestSize p+weight m z := by
    simp [weight,decomp]; omega
  obtain ⟨d,ed,make⟩ := group_plan gs (List.Subset.refl _) hi cnt ps (by omega)
  obtain ⟨e,b,u,r,h,ee,br,pos,build⟩ := ih _ zb (by omega)
  have rz : z.length ≤ r := by
    obtain ⟨v,ev⟩ := Vec.nonempty e
    obtain ⟨s,es,_,_,zs,_⟩ := build v ev
    exact es ▸ zs.len
  have smallsub : ∀ x ∈ p, sz x ≤ 2 := by
    have sub {p l : List RT} {w} (h : Groups p l w) : l ⊆ p := by
      induction h with
      | nil => exact fun _ hm => hm
      | cons _ ih =>
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp h).2)
        · exact List.mem_cons_of_mem _ (ih h)
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨f,_,sub'⟩ := ps
    exact Nat.le_trans (sub' j).size_le (pool_small _ (sub gs (List.get_mem _ _)))
  obtain ⟨w,pw⟩ := tiny_list smallsub
  obtain ⟨a,pa⟩ := tiny_front smallsub
  let R := (if k = 0 then 0 else 2) + p.length + r
  have rb : forestSize p+b+R ≤ weight (k+m) g := by unfold R; split <;> omega
  refine ⟨d+e,forestSize p+b,w+u,R,if p.length = 0 then h else a,by rw [Dim.add_n,ed,ee],
    rb,by unfold R; split <;> omega,by unfold R; omega,?_⟩
  intro v ev
  obtain ⟨v,y,rfl,dv,dy⟩ := Vec.split ev
  obtain ⟨s,mov,room,alt⟩ := make v dv
  obtain ⟨o,eo,oo,fr,zo,ob⟩ := build y dy
  have ms : Matches Emb g (s++(p++o)) := by
    have start := list_congr perm (Matches.refl Emb.refl p) zo
    simpa using ((Matches.nil (r := Emb) s).append start)
  refine ⟨s++(p++o),?_,ms,?_,?_⟩
  · have h' := room c [] [] o big ob
    simp only [List.nil_append] at h'
    exact h'.trans (Fits.of_emb (perm_emb _ pm.symm))
  · intro le
    have ez : k = 0 := by unfold R at le; split at le <;> omega
    have empty := mov.empty (by rw [dv,ed,ez])
    have vz := Vec.void (by rw [dv,ed,ez] : v.dim.n = 0)
    rw [empty,List.nil_append,vz]
    exact ⟨by simp [R,ez,eo],pw.add oo,pa.add fr⟩
  · intro le
    have short : (p++o).length < 100 := by rw [List.length_append,eo]; omega
    have big' : 2 ≤ (s++(p++o)).length := by
      rw [List.length_append,List.length_append,eo]
      unfold R at le; rcases alt with ⟨ez,_⟩|lng
      · simp [ez] at le; omega
      · omega
    exact mov.branch (pw.prepend oo) short big' _

theorem assemble (hi : 10^16 ≤ i) (sm : weight n f q ≤ 90)
    (e : Daughters i (node c l) c n g) (lift : Lift c f g)
    (le : weight n g ≤ weight n f q) (pad : q = true → l = [] ∨ 2 ≤ g.length)
    (budget : g = f ∨ weight n g + 2 ≤ weight n f q) :
    Plan i (node c l) n f q := by
  obtain ⟨d,b,u,r,h,ed,bd,pos,lg,make⟩ := e
  by_cases br : 2 ≤ r
  · refine ⟨d,b+1,u+2,none,ed,by omega,by simp [Guard],?_⟩
    intro v ev; obtain ⟨a,fit,ga,_,sc⟩ := make v ev
    exact ⟨_,sc br,lift _ ga,fit⟩
  by_cases empty : r = 0
  · have eq : g = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst g
    refine ⟨0,1,0,none,by change 0 = n; omega,by omega,by simp [Guard],?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨_,Score.leaf _,lift [] (.nil _),Fits.of_emb (leaf_node _ _)⟩
  have one : ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Matches Emb g [x] ∧
      Fits i (up c x) (node c l) := by
    intro v ev
    obtain ⟨a,fit,ga,sc,_⟩ := make v ev
    obtain ⟨ea,sa,fr⟩ := sc (by omega)
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    exact ⟨x,fr.score sa,ga,fit⟩
  have off : q = false := by
    cases q with
    | false => rfl
    | true =>
      rcases pad rfl with rfl|hh
      · obtain ⟨v,hv⟩ := Vec.nonempty d
        obtain ⟨x,_,_,fit⟩ := one _ hv
        cases x with
        | node a m =>
          have he := fit (up c (leaf a)) (by change 2 ≤ i; omega) (up_iff.mpr (leaf_node _ _))
          have h' : 2 ≤ 1 := he.size_le; omega
      · omega
  subst q
  rcases budget with rfl|diff
  · refine ⟨d,b,u,h,ed,by omega,by simp [Guard],?_⟩
    intro v ev
    obtain ⟨x,sx,ex,fx⟩ := one v ev
    exact ⟨_,sx,ex,(Fits.of_emb (sub_up _ _)).trans fx⟩
  · refine ⟨d,b+1,u+(if h = some c then 0 else 1),some c,ed,by omega,by simp [Guard],?_⟩
    intro v ev
    obtain ⟨x,sx,ex,fx⟩ := one _ ev
    exact ⟨_,sx.fixed c (by decide : 0 < 1) (by omega),lift _ ex,fx⟩

end Tree3.Measure
end

-- Tree3/Harvest.lean
section
namespace Tree3.Measure
open RT Comb Book Binary

theorem zero_weight {n : Nat} {f : List RT} (e : ¬0 < weight n f) : n = 0 ∧ f = [] := by
  have := length_le_size f
  simp [weight] at e
  exact ⟨by omega,List.eq_nil_of_length_eq_zero (by omega)⟩

mutual
theorem harvest {i : Nat} (hi : 10^16 ≤ i) {x : RT} {w : Word} (tw : TreeWord x w)
    (n : Nat) (f : List RT) (q : Bool) (req : Matches Emb f [x])
    (sm : weight n f q ≤ 90) (cnt : n ≤ bigCount i w) : Plan i x n f q := by
  cases tw with
  | @run c k t s stop child =>
    rw [count_cell,count_add,small_count (w := markColor c) (by change 0 < 100*i; omega),
      Nat.zero_add] at cnt
    exact plan_run hi stop req sm cnt (harvest hi child)
  | @node c l small big a b ne pm gs heavy tail =>
    rw [count_cell,count_add,small_count (w := markColor c) (by change 0 < 100*i; omega),
      count_add,if_neg (by omega),Nat.zero_add,Nat.zero_add] at cnt
    obtain ⟨g,eg,lift,le,pad,budget⟩ := prepare req ne n q
    let k := min n (bigCount i a)
    let m := n-k
    have eq : k+m = n := by unfold m k; omega
    have e := combine (c := c) (k := k) (m := m) pm gs hi (Nat.min_le_right _ _)
      (eg.whole (perm_matches pm)) (by rw [eq]; omega)
      (fun f h s => harvest_forest hi tail m f h s (by unfold m k; omega))
    rw [eq] at e
    exact assemble hi sm e lift le pad budget
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega

theorem harvest_forest {i : Nat} (hi : 10^16 ≤ i) {l : List RT} {w : Word}
    (fw : ForestWord l w) (n : Nat) (f : List RT) (req : Matches Emb f l)
    (sm : weight n f ≤ 90) (cnt : n ≤ bigCount i w) : Bundle i l n f := by
  cases fw with
  | nil =>
    rw [small_count (by change 0 < 100*i; omega)] at cnt
    have := req.len
    rw [List.eq_nil_of_length_eq_zero (by simpa using this : f.length = 0),
        show n = 0 by omega]
    exact empty_bundle _ _
  | @cons t l a b first tail =>
    rw [count_cell,count_add,if_neg (by omega),Nat.zero_add] at cnt
    obtain ⟨p,z,pm,pt,zl⟩ := Matches.divide (l := [t]) req
    let k := min n (bigCount i a)
    let m := n-k
    have eq : k+m = n := by unfold m k; omega
    have decomp : weight k p + weight m z = weight n f := by
      simp [weight,perm_forest pm]; omega
    have rest := harvest_forest hi tail m z zl (by omega) (by unfold m k; omega)
    by_cases pos : 0 < weight k p
    · have one := harvest hi first k p false pt (by omega) (Nat.min_le_right _ _)
      rw [← eq]
      exact bundle_cons pm one rest pos (by omega)
    · obtain ⟨ek,rfl⟩ := zero_weight pos
      rw [List.nil_append] at pm
      obtain ⟨d,B,u,r,h,ed,bd,ne,make⟩ := rest
      refine ⟨d,B,u,r,h,by omega,by omega,by omega,?_⟩
      intro v ev
      obtain ⟨s,es,sc,fr,ex,fx⟩ := make _ ev
      exact ⟨_,es,sc,fr,(perm_matches pm).whole ex,.skip _ fx⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

theorem keep {i : Nat} (hi : 10^16 ≤ i) {t a : RT} {w : Word}
    (tw : TreeWord t w) (e : Emb a t) (small : sz a ≤ 7)
    {n : Nat} (lo : n ≤ 3) (cnt : n ≤ bigCount i w) :
    ∃ (d : Dim) (b u : Nat) (h : Option Color), d.n = n ∧ b < 100 ∧
    ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Emb a x ∧ Fits i x t := by
  have sm : weight n [a] false ≤ 90 := by simp [weight,forestSize]; omega
  obtain ⟨d,b,u,h,ed,bd,_,make⟩ := harvest hi tw n [a] false (single_match e) sm cnt
  refine ⟨d,b,u,h,ed,by omega,?_⟩
  intro v ev
  obtain ⟨x,sx,ex,fx⟩ := make _ ev
  rcases ex.single with bad|⟨y,eq,ey⟩
  · contradiction
  · simp at eq; subst y; exact ⟨_,sx,ey,fx⟩

end Tree3.Measure
end

-- Tree3/Assign.lean
section

namespace Tree3.Measure
open RT Comb Book Grid

def Vec.flat (v : Vec) := v.x ++ (v.y ++ v.z)
def assign (d : Dim) (l : Nums) : Vec :=
  ⟨l.take d.x,(l.drop d.x).take d.y,(l.drop d.x).drop d.y⟩

theorem flat_assign (d : Dim) (l : Nums) : (assign d l).flat = l := by simp only [Vec.flat,assign,List.take_append_drop]

theorem dim_assign {d : Dim} {l : Nums} (h : l.length = d.n) :
    (assign d l).dim = d := by
  simp only [assign,Vec.dim,List.length_take,List.length_drop]
  cases d; simp only [Dim.n] at h
  simp only [Dim.mk.injEq]; omega

theorem flat_cost (v : Vec) : v.cost ≤ 200*units v.flat := by
  simp [Vec.cost,Vec.flat]; omega

/-- At the first drop all the following source coordinates are above the
chosen threshold. Thus a block whose histogram is dominated must end
before the first drop, and must equal the corresponding target block. -/
def Drop (l m : Nums) := ∃ p a b s t, l = p++a::s ∧ m = p++b::t ∧
  b < a ∧ ∀ y ∈ s, a ≤ y

private theorem all_hit (l : Nums) (k : Nat) (h : ∀ a ∈ l, k ≤ a) : hits l k = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h _ (List.mem_cons_self)
    rw [hits_cons,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [bit,ha,Nat.add_comm]

private theorem hits_le (l : Nums) (k : Nat) : hits l k ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [hits_cons,List.length_cons]; unfold bit; split <;> omega

theorem Drop.block {l m u v : Nums} (h : Drop (l++u) (m++v)) (eq : l.length = m.length)
    (hi : ∀ k, hits l k ≤ hits m k) : l = m ∧ Drop u v := by
  induction l generalizing m with
  | nil =>
    have em : m = [] := List.eq_nil_of_length_eq_zero eq.symm
    subst m
    exact ⟨rfl,h⟩
  | cons a l ih =>
    cases m with
    | nil => simp at eq
    | cons b m =>
      obtain ⟨p,x,y,s,t,e,f,lt,all⟩ := h
      simp only [List.length_cons,Nat.succ.injEq] at eq
      cases p with
      | nil =>
        simp at e f
        obtain ⟨rfl,rfl⟩ := e; obtain ⟨rfl,rfl⟩ := f
        have z := hi a
        rw [hits_cons,hits_cons,all_hit l a (fun w hw => all w (List.mem_append_left _ hw))] at z
        have := hits_le m a
        simp [bit,Nat.not_le_of_gt lt] at z; omega
      | cons c p =>
        simp at e f
        obtain ⟨rfl,e⟩ := e
        obtain ⟨rfl,f⟩ := f
        obtain ⟨rfl,d⟩ := ih ⟨p,x,y,s,t,e,f,lt,all⟩ eq
          (fun k => by simpa using hi k)
        exact ⟨rfl,d⟩

theorem score_order {a b : RT} {x y : Vec} {B u : Nat} {h : Option Color}
    (sx : Score x B u h a) (sy : Score y B u h b) (sm : B < 100) (eq : x.dim = y.dim)
    (low : Drop x.flat y.flat) : ¬ Emb a b := by
  intro e
  simp only [Vec.dim,Dim.mk.injEq] at eq
  obtain ⟨ex,d⟩ := low.block eq.1 (fun k => by
    have := total_mono (by decide : 2 ≤ 2) k e
    rw [sx.hi,sy.hi] at this; exact this)
  obtain ⟨_,d'⟩ := d.block eq.2.1 (fun k => by
    have := total_mono (by decide : 1 ≤ 2) k e
    rw [sx.lo,sy.lo,Vec.low,Vec.low,ex] at this; omega)
  have last : Drop (x.z++[]) (y.z++[]) := by simpa using d'
  obtain ⟨_,p,_,_,_,bad,_⟩ := (last.block eq.2.2 (fun k => by
    have := lines_mono e k 0 0
    rw [sx.blank sm,sy.blank sm,Vec.path,Vec.path,ex] at this; omega)).2
  have := congrArg List.length bad
  simp at this

/-- Instances of a fixed template, with parameters ordered by type. -/
theorem realize {i n : Nat} (hi : 10^16 ≤ i) {t a : RT} {w : Word}
    (tw : TreeWord t w) (e : Emb a t) (small : sz a ≤ 7)
    (lo : n ≤ 3) (cnt : n ≤ bigCount i w) :
    ∃ f : Nums → RT,
      (∀ p, p.length = n → Emb a (f p) ∧ Fits i (f p) t ∧ sz (f p) ≤ 100+200*units p) ∧
      ∀ p q, p.length = n → q.length = n → Drop p q → ¬ Emb (f p) (f q) := by
  obtain ⟨d,B,u,h,ed,bd,make⟩ := keep hi tw e small lo cnt
  have gen (p : Nums) : ∃ x, p.length = n →
      Score (assign d p) B u h x ∧ Emb a x ∧ Fits i x t := by
    by_cases hp : p.length = n
    · obtain ⟨x,hx⟩ := make (assign d p) (dim_assign (hp.trans ed.symm))
      exact ⟨_,fun _ => hx⟩
    · exact ⟨t,fun he => False.elim (hp he)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp gen
  refine ⟨f,?_,?_⟩
  · intro p hp
    obtain ⟨sp,ep,fp⟩ := hf _ hp
    have cost := flat_cost (assign d p)
    rw [flat_assign] at cost
    have := sp.size
    exact ⟨ep,fp,by omega⟩
  · intro p q hp hq drop
    exact score_order (hf _ hp).1 (hf _ hq).1 bd
      ((dim_assign (hp.trans ed.symm)).trans (dim_assign (hq.trans ed.symm)).symm)
      (by simpa only [flat_assign] using drop)

end Tree3.Measure
end

-- Tree3/Extract.lean
section

namespace Tree3
open RT Comb Measure Book Grid

theorem short_outside {t : RT} {c : Color} (e : Outside c t) :
    ∃ a, Emb a t ∧ sz a ≤ 7 ∧ Outside c a := by
  by_cases sm : sz t ≤ 7
  · exact ⟨_,.refl _,sm,e⟩
  obtain ⟨a,ea,at',sa⟩ := outside_trim e (Nat.le_refl 7) (by omega)
  exact ⟨a,at',by omega,ea⟩

private theorem leaf_or_edge {c : Color} {t : RT} (h : World c t) :
    t = leaf c ∨ Emb (up c (leaf c)) t := by
  obtain ⟨d,h⟩ := h
  cases h with
  | tip => exact .inl rfl
  | stem t => exact .inr (up_iff.mpr (world_leaf ⟨_,t⟩))
  | left => exact .inr (root_emb (Matches.cons (.refl _) (.nil _)))
  | right => exact .inr (root_emb (Matches.skip _ (.refl Emb.refl _)))

private theorem force_world {c : Color} (t : RT)
    (good : ∀ a, Emb a t → sz a ≤ 5 → World c a) : World c t := by
  cases t with
  | node d l =>
    have eq : c = d := world_color (good _ (leaf_node d l) (by change 1 ≤ 5; decide))
    subst d
    have branches (x) (hx : x ∈ l) : World c x :=
      force_world x (fun a h s => good a (.down hx h) s)
    match l with
    | [] => exact ⟨0,.tip⟩
    | [x] =>
      obtain ⟨d,h⟩ := branches x (by simp)
      exact ⟨d,.stem h⟩
    | [x,y] =>
      have ex := branches x (by simp)
      have ey := branches y (by simp)
      rcases leaf_or_edge ex with rfl|h
      · obtain ⟨d,e⟩ := ey; exact ⟨d+1,.left e⟩
      rcases leaf_or_edge ey with rfl|g
      · obtain ⟨d,e⟩ := ex; exact ⟨d+1,.right e⟩
      obtain ⟨_,bad⟩ := good _ (root_emb (Matches.cons h (Matches.cons g (.nil _)))) (Nat.le_refl 5)
      cases bad
    | x::y::z::l =>
      have hx := world_leaf (branches x (by simp))
      have hy := world_leaf (branches y (by simp))
      have hz := world_leaf (branches z (by simp))
      obtain ⟨_,bad⟩ := good _ (root_emb (Matches.cons hx (.cons hy (.cons hz (.nil _)))))
        (by change 4 ≤ 5; decide)
      cases bad
termination_by sz t
decreasing_by subst_vars; exact child_lt (y := node _ _) (by assumption)

theorem short_world {t : RT} {c : Color} (e : ¬ World c t) :
    ∃ a, Emb a t ∧ sz a ≤ 5 ∧ ¬ World c a := by
  apply Classical.byContradiction
  intro no
  apply e
  exact force_world t (fun a h s => Classical.byContradiction (fun bad => no ⟨a,h,s,bad⟩))

private def duo (p : Pair) : Nums := [p.1,p.1+p.2]
private def trio (j : Nat) (p : Pair) : Nums := [j,j+p.1,j+p.1+p.2]

private theorem duo_drop {p q : Pair} (h : q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) :
    Drop (duo p) (duo q) := by
  rcases h with h|⟨e,h⟩
  · exact ⟨[],_,_,_,_,rfl,rfl,h,by simp⟩
  · exact ⟨[p.1],p.1+p.2,q.1+q.2,[],[],rfl,by simp [duo,e],by omega,by simp⟩

private theorem trio_drop (j : Nat) {p q : Pair} (h : q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) :
    Drop (trio j p) (trio j q) := by
  rcases h with h|⟨e,h⟩
  · exact ⟨[j],j+p.1,j+q.1,[j+p.1+p.2],[j+q.1+q.2],rfl,rfl,by omega,by simp⟩
  · exact ⟨[j,j+p.1],j+p.1+p.2,j+q.1+q.2,[],[],rfl,by simp [trio,e],by omega,by simp⟩

theorem extract_pair : ExtractPair := by
  intro c i t w hi tw out cnt
  obtain ⟨a,ea,sa,oa⟩ := short_outside out
  obtain ⟨f,hf,no⟩ := realize hi tw ea sa (by decide : 2 ≤ 3) cnt
  refine ⟨fun p => f (duo p),?_,?_,?_,?_⟩
  · intro p y ky e; exact oa _ ky ((hf (duo p) rfl).1.trans e)
  · intro p; have h := (hf (duo p) rfl).2.2
    simp only [duo,units_cons,units_nil] at h ⊢; omega
  · exact fun p q h => no _ _ rfl rfl (duo_drop h)
  · intro p; exact (hf (duo p) rfl).2.1

theorem extract_triple : ExtractTriple := by
  intro c i t w hi tw out cnt
  obtain ⟨a,ea,sa,oa⟩ := short_world out
  obtain ⟨f,hf,no⟩ := realize hi tw ea (by omega) (by decide : 3 ≤ 3) cnt
  have fam (j : Nat) (hj : j ≤ 1) :
      Family i (fun z => ¬ World c z) t (fun p => f (trio j p)) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p h; exact oa (world_down h (hf (trio j p) rfl).1)
    · intro p; have h := (hf (trio j p) rfl).2.2
      simp only [trio,units_cons,units_nil] at h ⊢; omega
    · exact fun p q h => no _ _ rfl rfl (trio_drop j h)
    · intro p; exact (hf (trio j p) rfl).2.1
  refine ⟨_,_,fam 1 (by decide),fam 0 (by decide),?_⟩
  intro p q
  exact no (trio 1 p) (trio 0 q) rfl rfl
    ⟨[],1,0,[1+p.1,1+p.1+p.2],[0+q.1,0+q.1+q.2],rfl,rfl,by decide,
     by intro x hx; simp at hx; omega⟩

end Tree3
end

-- Tree3/Result.lean
section

namespace Tree3

theorem skeleton : SkeletonGoal :=
  skeleton_of_local extract_pair extract_triple

theorem shape (N : Nat) (h : IsTREE3 N) : ∃ m, 110 ≤ m ∧ N + 1 = 4 * tower m :=
  shape_of_skeleton skeleton N h

theorem tree3_mod :
    TREE3 % (10^100) =
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  digits_of_local extract_pair extract_triple

theorem final_result : ∃ N, IsTREE3 N ∧ N % (10^100) = C :=
  final_of_skeleton skeleton

theorem mod_of_maximum {N : Nat} (h : IsTREE3 N) : N % (10^100) = C := by
  obtain ⟨m,hm,e⟩ := shape N h
  exact decimal hm e

end Tree3
end

-- Tree3/Vertex.lean
section

namespace Tree3
open RT
abbrev Dir (t : RT) := Fin (kids t).length
abbrev below {t : RT} (i : Dir t) := (kids t).get i

/-- A vertex is a valid path of child slots. Equal sibling trees occupy
distinct directions. The empty path is the root. -/
inductive V : RT → Type where
  | root (t : RT) : V t
  | go {t : RT} (i : Dir t) (x : V (below (t := t) i)) : V t

namespace V
variable {s t u : RT}

def label {t : RT} : V t → Color
  | .root t => color t
  | .go _ x => label x

def lca {t : RT} : V t → V t → V t
  | .root _, _ => .root _
  | .go _ _, .root _ => .root _
  | .go i x, .go j y =>
    if h : j = i then .go i (lca x (h ▸ y)) else .root _

@[simp] theorem lca_root (x : V t) : lca (.root t) x = .root t := by cases x <;> rfl
@[simp] theorem root_lca (x : V t) : lca x (.root t) = .root t := by cases x <;> rfl
@[simp] theorem lca_same {i : Dir t} (x y : V (below (t := t) i)) :
    lca (go (t := t) i x) (go i y) = go i (lca x y) := by simp [lca]
theorem lca_diff {i j : Dir t} (e : i ≠ j) (x : V (below (t := t) i))
    (y : V (below (t := t) j)) : lca (go (t := t) i x) (go j y) = root t := by
  simp [lca,Ne.symm e]

@[simp] theorem label_go {i : Dir t} (x : V (below (t := t) i)) :
    label (go (t := t) i x) = label x := rfl

theorem go_inj {i : Dir t} : Function.Injective (go (t := t) i) := by
  intro x y e; cases e; rfl

structure Preserves (f : V s → V t) : Prop where
  inj : Function.Injective f
  tag : ∀ x, label (f x) = label x
  meet : ∀ x y, lca (f x) (f y) = f (lca x y)

def Copies (s t : RT) := ∃ f : V s → V t, Preserves f

theorem lift {i : Dir t} (h : Copies s (below (t := t) i)) : Copies s t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x => go i (f x),fun _ _ e => hf.inj (go_inj e),hf.tag,?_⟩
  intro x y; rw [lca_same,hf.meet]

def join (d : Dir s → Dir t)
    (f : ∀ i : Dir s, V (below (t := s) i) → V (below (t := t) (d i))) : V s → V t
  | root _ => root _
  | go i x => go (d i) (f i x)

theorem join_ok {d : Dir s → Dir t} (eq : color s = color t) (inj : Function.Injective d)
    {f : ∀ i : Dir s, V (below (t := s) i) → V (below (t := t) (d i))}
    (h : ∀ i, Preserves (f i)) : Preserves (join (s := s) (t := t) d f) := by
  constructor
  · intro x y e
    cases x <;> cases y <;> simp only [join] at e
    · rfl
    · contradiction
    · contradiction
    · rename_i i a j b
      have dij := (go.inj e).1
      have := inj dij; subst j
      rw [(h i).inj (go_inj e)]
  · intro x
    cases x with
    | root => exact eq.symm
    | go i a => exact (h i).tag a
  · intro x y
    cases x with
    | root => simp [join]
    | go i a =>
      cases y with
      | root => simp [join]
      | go j b =>
        by_cases e : i = j
        · subst j; simp only [join,lca_same,(h i).meet]
        · rw [join,join,lca_diff (fun he => e (inj he)),lca_diff e,join]

theorem of_emb (h : Emb s t) : Copies s t := by
  induction h with
  | @down x y z mem _ ih =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact lift (i := i) ih
  | @root c l m f inj _ ih =>
    obtain ⟨g,hg⟩ := Classical.skolem.mp ih
    exact ⟨_,join_ok (s := node c l) (t := node c m) (d := f) rfl inj (f := g) hg⟩

theorem same_subtree {i : Dir t} {x : V (below (t := t) i)} {y : V t}
    (e : lca (go (t := t) i x) y = go i x) : ∃ z, y = go (t := t) i z := by
  cases y with
  | root => contradiction
  | go j b =>
    by_cases ne : i = j
    · subst j; exact ⟨_,rfl⟩
    · rw [lca_diff ne] at e; contradiction

theorem factor {i : Dir t} {f : V s → V t} (hf : Preserves f)
    {x : V (below (t := t) i)} (e : f (root s) = go (t := t) i x) :
    Copies s (below (t := t) i) := by
  have sub (a : V s) : ∃ z, f a = go (t := t) i z := by
    apply same_subtree (x := x)
    rw [← e,hf.meet,lca_root]
  obtain ⟨g,hg⟩ := Classical.skolem.mp sub
  refine ⟨g,?_,?_,?_⟩
  · intro a b he
    apply hf.inj; rw [hg,hg,he]
  · intro a
    have h := hf.tag a; rwa [hg,label_go] at h
  · intro a b
    have h := hf.meet a b
    rw [hg,hg,hg,lca_same] at h; exact go_inj h

theorem to_emb {s t : RT} (h : Copies s t) : Emb s t := by
  obtain ⟨f,hf⟩ := h
  cases e : f (root s) with
  | go j x =>
    exact .down (List.get_mem (kids t) j) (to_emb (factor hf e))
  | root =>
    have eq : color s = color t := by
      have tag := hf.tag (root s); rw [e] at tag; exact tag.symm
    have sub (i : Dir s) : ∃ j : Dir t, ∃ y,
        f (go i (root _)) = go (t := t) j y := by
      cases h : f (go i (root _)) with
      | root => have := hf.inj (h.trans e.symm); contradiction
      | go j y => exact ⟨j,y,rfl⟩
    obtain ⟨d,hd⟩ := Classical.skolem.mp sub
    have inj : Function.Injective d := by
      intro i j he
      apply Classical.byContradiction; intro ne
      obtain ⟨a,ea⟩ := hd i; obtain ⟨b,eb⟩ := hd j
      have h := hf.meet (go i (root _)) (go j (root _))
      rw [lca_diff ne,e,ea,eb] at h
      generalize d i = r at he a h
      generalize d j = p at he b h
      subst p; rw [lca_same] at h; contradiction
    have ch (i : Dir s) : Emb (below (t := s) i) (below (t := t) (d i)) := by
      have hh : Preserves (fun z => f (go (t := s) i z)) :=
        ⟨fun _ _ e => go_inj (hf.inj e),fun z => hf.tag _,fun x y => by rw [hf.meet,lca_same]⟩
      obtain ⟨y,ey⟩ := hd i
      exact to_emb (factor (i := d i) hh ey)
    cases s; cases t
    exact Emb.node_iff.mpr (.inr ⟨eq,d,inj,ch⟩)
termination_by sz t
decreasing_by all_goals exact child_lt (List.get_mem _ _)

theorem emb_iff : Emb s t ↔ Copies s t := ⟨of_emb,to_emb⟩
end V
end Tree3
end

-- Tree3/Ancestor.lean
section

namespace Tree3.V
variable {s t : RT}

/-- The root-to-vertex prefix order, including the vertex itself. -/
inductive Anc : {t : RT} → V t → V t → Prop
  | top {t : RT} (b : V t) : Anc (root t) b
  | step {t : RT} {i : Dir t} {x y : V (below (t := t) i)} (h : Anc x y) :
      Anc (go (t := t) i x) (go i y)

variable {x y z : V t}

theorem Anc.refl (x : V t) : Anc x x := by
  induction x with
  | root => exact .top _
  | go _ _ ih => exact .step ih

theorem Anc.trans (h : Anc x y) (g : Anc y z) : Anc x z := by
  induction h with
  | top => exact .top _
  | step _ ih => cases g; exact .step (ih (by assumption))

theorem Anc.antisymm (h : Anc x y) (g : Anc y x) : x = y := by
  induction h with
  | top => cases g; rfl
  | step _ ih => cases g; rw [ih (by assumption)]

theorem lca_common (x y : V t) : Anc (lca x y) x ∧ Anc (lca x y) y := by
  induction x with
  | root => rw [lca_root]; exact ⟨.top _,.top _⟩
  | go i a ih =>
    cases y with
    | root => rw [root_lca]; exact ⟨.top _,.top _⟩
    | go j b =>
      by_cases e : i = j
      · subst j; rw [lca_same]
        exact ⟨.step (ih b).1,.step (ih b).2⟩
      · rw [lca_diff e]; exact ⟨.top _,.top _⟩

theorem lca_greatest (h : Anc z x) (k : Anc z y) : Anc z (lca x y) := by
  induction h with
  | top => exact .top _
  | step _ ih => cases k; rw [lca_same]; exact .step (ih (by assumption))

theorem anc_iff : Anc x y ↔ lca x y = x := by
  constructor
  · intro h
    exact (lca_common _ _).1.antisymm (lca_greatest (.refl x) h)
  · intro eq
    have h := (lca_common x y).2; rwa [eq] at h

/-- The image is nonempty and LCA-closed. The labelled prefix order on
the selected vertices is isomorphic to the one on the source. -/
def Induced (s t : RT) :=
  ∃ (S : V t → Prop) (f : V s → V t), (∃ x, S x) ∧
    (∀ x y, S x → S y → S (lca x y)) ∧
    Function.Injective f ∧ (∀ y, S y ↔ ∃ x, f x = y) ∧
    (∀ x, label (f x) = label x) ∧ (∀ x y, Anc x y ↔ Anc (f x) (f y))

theorem copies_iff_induced : Copies s t ↔ Induced s t := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun y => ∃ x, f x = y,f,⟨_,root _,rfl⟩,?_,h.inj,fun _ => Iff.rfl,h.tag,?_⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,(h.meet x y).symm⟩
    · intro x y
      rw [anc_iff,anc_iff,h.meet]
      exact ⟨congrArg _,fun e => h.inj e⟩
  · rintro ⟨S,f,_,closed,inj,im,tag,ord⟩
    refine ⟨f,inj,tag,?_⟩
    intro x y
    obtain ⟨z,hz⟩ := (im _).mp (closed _ _ ((im _).mpr ⟨x,rfl⟩) ((im _).mpr ⟨y,rfl⟩))
    apply Anc.antisymm
    · obtain ⟨hx,hy⟩ := lca_common (f x) (f y)
      rw [← hz] at hx hy ⊢
      exact (ord _ _).mp (lca_greatest ((ord _ _).mpr hx) ((ord _ _).mpr hy))
    · obtain ⟨hx,hy⟩ := lca_common x y
      exact lca_greatest ((ord _ _).mp hx) ((ord _ _).mp hy)

theorem emb_iff_induced : Emb s t ↔ Induced s t := emb_iff.trans copies_iff_induced

end Tree3.V
end

-- Tree3/Card.lean
section
namespace Tree3.V
open RT

def vertices (t : RT) : List (V t) :=
  root t :: (List.finRange (kids t).length).flatMap (fun i =>
    (vertices (below (t := t) i)).map (go (t := t) i))
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

private theorem forest_slots (l : List RT) :
    ((List.finRange l.length).map (fun i => sz (l.get i))).sum = forestSize l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show List.finRange (x::l).length = 0 :: (List.finRange l.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,forestSize]
    exact congrArg (sz x + ·) ih

theorem size_vertices (t : RT) : (vertices t).length = sz t := by
  have sub (r : List (Dir t)) :
      (r.flatMap (fun i => (vertices (below (t := t) i)).map (go (t := t) i))).length =
      (r.map (fun i => sz (below (t := t) i))).sum := by
    induction r with
    | nil => rfl
    | cons i r ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.map_cons,List.sum_cons,
        size_vertices (below (t := t) i)]
  rw [vertices,List.length_cons,sub]
  have e := forest_slots (kids t)
  change ((List.finRange (kids t).length).map (fun i => sz ((kids t).get i))).sum + 1 = sz t
  rw [e]; cases t; rfl
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

theorem mem_vertices {t : RT} (x : V t) : x ∈ vertices t := by
  induction x with
  | root => rw [vertices]; exact List.mem_cons_self
  | go i x ih =>
    rw [vertices]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨_,ih,rfl⟩⟩)

theorem nodup_vertices (t : RT) : (vertices t).Nodup := by
  have sub (r : List (Dir t)) (hr : r.Nodup) :
      (r.flatMap (fun i => (vertices (below (t := t) i)).map (go (t := t) i))).Nodup := by
    induction r with
    | nil => exact .nil
    | cons i r ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp hr
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih nd,?_⟩
      · rw [List.Nodup,List.pairwise_map]
        exact (nodup_vertices (below (t := t) i)).imp
          (fun no eq => no (go_inj eq))
      · intro x hx y hy eq
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hy
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
        exact ne ((go.inj eq).1.symm ▸ hj)
  rw [vertices,List.nodup_cons]
  refine ⟨?_,sub _ (List.nodup_finRange _)⟩
  intro h
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hm; contradiction
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

theorem bijective_of_size {s t : RT} (e : Emb s t) (eq : sz s = sz t) :
    ∃ f : V s → V t, Preserves f ∧ Function.Surjective f := by
  obtain ⟨f,hf⟩ := of_emb e
  refine ⟨f,hf,?_⟩
  intro y
  have nd : ((vertices s).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (nodup_vertices s).imp (fun ne h => ne (hf.inj h))
  apply Classical.byContradiction
  intro no
  have ne : y ∉ (vertices s).map f := by
    intro h; obtain ⟨x,_,ex⟩ := List.mem_map.mp h; exact no ⟨_,ex⟩
  have len := (List.nodup_cons.mpr ⟨ne,nd⟩).length_le_of_subset
    (l₂ := vertices t) (fun _ _ => mem_vertices _)
  rw [List.length_cons,List.length_map,size_vertices,size_vertices,eq] at len; omega

end Tree3.V
end

-- Tree3/Specification.lean
section

namespace Tree3
open V

/-- Vertex-level version of the problem, indexed from zero. The quantifier
over f does not fix the image of the root or order the target directions. -/
def VertexReach (n : Nat) : Prop :=
  ∃ x : Fin n → RT,
    (∀ i, (vertices (x i)).length ≤ 1 + i.val) ∧
    ∀ i j, i < j → ¬ ∃ f : V (x i) → V (x j),
      Function.Injective f ∧ (∀ a, label (f a) = label a) ∧
        ∀ a b, lca (f a) (f b) = f (lca a b)

theorem vertex_reach_iff (n : Nat) : VertexReach n ↔ Reach n := by
  constructor
  · rintro ⟨x,len,bad⟩
    let y := fun i => if h : i < n then x ⟨i,h⟩ else RT.node 0 []
    refine ⟨y,?_,?_⟩
    · intro i hi
      simpa only [y,dif_pos hi,size_vertices] using len ⟨i,hi⟩
    · intro i j ij hj e
      have hi := Nat.lt_trans ij hj
      simp only [y,dif_pos hi,dif_pos hj] at e
      obtain ⟨f,hf⟩ := of_emb e
      exact bad ⟨i,hi⟩ ⟨j,hj⟩ ij ⟨f,hf.inj,hf.tag,hf.meet⟩
  · rintro ⟨x,len,bad⟩
    refine ⟨fun i => x i.val,fun i => by rw [size_vertices]; exact len _ i.isLt,?_⟩
    rintro i j ij ⟨f,inj,tag,meet⟩
    exact bad _ _ ij j.isLt (to_emb ⟨f,inj,tag,meet⟩)

/-- The maximum exists and has the claimed decimal ending, in the
vertex-level formulation. -/
theorem vertex_result :
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      N % 10^100 =
      7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n h => tree3_spec.2 n ((vertex_reach_iff _).mp h),tree3_mod⟩

end Tree3
end

-- Tree3/Mersenne.lean
section

/-! TREE(3) is a Mersenne number with an even exponent. -/
namespace Tree3

/-- Read the exponent directly from the tower shape. -/
theorem tree3_mersenne_shape :
    ∃ h : Nat, 109 ≤ h ∧ TREE3 = 2 ^ (tower h + 2) - 1 := by
  obtain ⟨m,hm,e⟩ := shape TREE3 tree3_spec
  cases m with
  | zero => omega
  | succ h =>
    refine ⟨h,by omega,?_⟩
    rw [tower] at e
    rw [Nat.pow_add, Nat.mul_comm]
    change TREE3 = 4 * 2 ^ tower h - 1
    omega

/-- In particular the exponent is even and greater than two. -/
theorem tree3_mersenne :
    ∃ p : Nat, 2 < p ∧ 2 ∣ p ∧ TREE3 = 2 ^ p - 1 := by
  obtain ⟨h,hh,e⟩ := tree3_mersenne_shape
  refine ⟨tower h + 2,by have := tower_gt h; omega,?_,e⟩
  cases h with
  | zero => omega
  | succ i =>
    have pos : 0 < tower i := Nat.lt_of_le_of_lt (Nat.zero_le _) (tower_gt i)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [tower,hj,Nat.pow_succ]
    exact ⟨2^j + 1,by omega⟩

private theorem four_pow (k : Nat) : ∃ a : Nat, 4^k = 3*a + 1 ∧ k ≤ a := by
  induction k with
  | zero => exact ⟨0,rfl,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨a,e,le⟩ := ih
    rw [Nat.pow_succ,e]
    exact ⟨4*a+1,by omega,by omega⟩

/-- A proper factor, obtained without using the decimal residue. -/
theorem tree3_composite : ∃ q : Nat, 1 < q ∧ TREE3 = 3*q := by
  obtain ⟨p,hp,⟨k,rfl⟩,e⟩ := tree3_mersenne
  rw [Nat.pow_mul] at e
  change TREE3 = 4^k - 1 at e
  obtain ⟨a,eq,le⟩ := four_pow k
  exact ⟨a,by omega,by omega⟩

end Tree3
end

-- Tree3.lean
section

/-!
Main statements and their dependencies. The proof needs no external packages.
-/
open Tree3
#check Tree3.V.emb_iff
#check Tree3.V.emb_iff_induced
#check Tree3.V.size_vertices
#check Tree3.vertex_reach_iff
#check Tree3.vertex_result
#check Tree3.exists_tree3
#check Tree3.tree3_spec
#check Tree3.decimal
#check Tree3.Comb.K_exact
#check Tree3.Binary.codec_exists
#check Tree3.restricted_suffix
#check Tree3.shape
#check Tree3.tree3_mersenne_shape
#check Tree3.tree3_mersenne
#check Tree3.tree3_composite
#check Tree3.tree3_mod
#check Tree3.final_result
#check Tree3.mod_of_maximum

#print axioms Tree3.kruskal
#print axioms Tree3.exists_tree3
#print axioms Tree3.tree3_spec
#print axioms Tree3.Emb.reverse_equal
#print axioms Tree3.Grid.upper1
#print axioms Tree3.Grid.upper2
#print axioms Tree3.Grid.upper3
#print axioms Tree3.Grid.lower1
#print axioms Tree3.Grid.lower2
#print axioms Tree3.Grid.lower3
#print axioms Tree3.Comb.Q_upper
#print axioms Tree3.Comb.K_exact
#print axioms Tree3.Comb.K_shape
#print axioms Tree3.Comb.outside_trim
#print axioms Tree3.Records.interleave
#print axioms Tree3.Records.no_triple
#print axioms Tree3.Binary.rank_bound
#print axioms Tree3.Binary.table_reflect
#print axioms Tree3.Binary.Spine.reflect
#print axioms Tree3.Binary.codec_exists
#print axioms Tree3.Binary.Codec.copy_reflect
#print axioms Tree3.Binary.early_impossible
#print axioms Tree3.Binary.barred
#print axioms Tree3.restricted_suffix
#print axioms Tree3.seed_of_skeleton
#print axioms Tree3.stage_of_seed
#print axioms Tree3.sparse_of_stage
#print axioms Tree3.frontier_of_sparse
#print axioms Tree3.shape_of_frontier
#print axioms Tree3.certificate
#print axioms Tree3.fixed
#print axioms Tree3.tower_stable
#print axioms Tree3.decimal
#print axioms Tree3.Restrictions.bounded
#print axioms Tree3.Book.word_bounded
#print axioms Tree3.Book.good_code
#print axioms Tree3.Book.inside
#print axioms Tree3.Measure.keep
#print axioms Tree3.Measure.score_order
#print axioms Tree3.extract_pair
#print axioms Tree3.extract_triple
#print axioms Tree3.skeleton
#print axioms Tree3.shape
#print axioms Tree3.tree3_mersenne_shape
#print axioms Tree3.tree3_mersenne
#print axioms Tree3.tree3_composite
#print axioms Tree3.tree3_mod
#print axioms Tree3.final_result
#print axioms Tree3.mod_of_maximum
#print axioms Tree3.V.emb_iff
#print axioms Tree3.V.emb_iff_induced
#print axioms Tree3.V.lca_greatest
#print axioms Tree3.V.nodup_vertices
#print axioms Tree3.V.mem_vertices
#print axioms Tree3.V.size_vertices
#print axioms Tree3.V.bijective_of_size
#print axioms Tree3.vertex_reach_iff
#print axioms Tree3.vertex_result
end

import Tree3.Tree
import Tree3.Grid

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

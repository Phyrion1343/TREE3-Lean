import Phi.Term
namespace Phi
open Tree3 RT Comb Binary Position Classical

variable {a c d : Color} {x y t : RT} {l k : List RT} {i j : Nat} {P Q : RT → Prop}

def Ends (P : RT → Prop) (i : Nat) :=
  ∀ l, Run sz Emb i l → All P l → Done i l

theorem Ends.sub (h : Ends P i) (s : ∀ t, Q t → P t) : Ends Q i :=
  fun _ r ok => h _ r (fun _ m => s _ (ok _ m))

theorem Ends.step (small : i ≤ 10)
    (h : ∀ t, P t → sz t ≤ i → Ends (Tree.cut P t) (i+1)) : Ends P i := by
  rintro (_|⟨x,l⟩) r ok
  · exact trivial_end (by simp; omega)
  · obtain ⟨p,q⟩ := all_cons ok
    obtain ⟨cost,bad,tail⟩ := r.uncons
    exact (h _ p cost _ tail (fun t m => ⟨q _ m,bad _ m⟩)).cons

def Terminals (c : Color) (P : RT → Prop) (x : RT) := P x ∧ color x ≠ c
structure Scene (c a d : Color) (P : RT → Prop) : Prop where
  ne : a ≠ c
  cl : Closed P
  tip : ∀ t, Terminals c P t → Tip a d t

theorem Scene.cut (h : Scene c a d P) (t) : Scene c a d (Tree.cut P t) :=
  ⟨h.ne,h.cl.cut _,fun _ p => h.tip _ ⟨p.1.1,p.2⟩⟩

theorem Scene.alt (h : Scene c a d P) (m : P x) : color x = c ∨ color x = a := by
  by_cases e : color x = c
  · exact .inl e
  obtain ⟨_,rfl,_⟩ := h.tip _ ⟨m,e⟩
  exact .inr rfl

theorem Scene.root (h : Scene c a d P) (m : Terminals c P x) : color x = a :=
  (h.alt m.1).resolve_left m.2

def Sharp (c : Color) (P : RT → Prop) (n : Nat) :=
  ∀ t, Terminals c P t → sz t ≤ n → ∀ y, Terminals c P y → sz t ≤ sz y → Emb t y

theorem Scene.sharp (h : Scene c a d P) : Sharp c P 2 :=
  fun _ p s _ q => tip_compare (h.tip _ p) (h.tip _ q) s

def sizeLabels (h : Sharp c P j) (cap : ∀ t, Terminals c P t → sz t ≤ j) :
    Labels c P j where
  id t := sz t - 1
  bound := fun t m e => by have := cap t ⟨m,e⟩; have := sz_pos t; omega
  back := fun t m e y p v eq => by
    have := sz_pos t
    have := sz_pos y
    exact h t ⟨m,e⟩ (cap t ⟨m,e⟩) y ⟨p,v⟩ (by omega)

theorem Sharp.cut (h : Sharp c P j) (x) : Sharp c (Tree.cut P x) j :=
  fun _ p s _ q => h _ ⟨p.1.1,p.2⟩ s _ ⟨q.1.1,q.2⟩

theorem Sharp.limit (h : Sharp c P j) (m : Terminals c P x) (e : sz x ≤ j)
    (y) (p : Terminals c (Tree.cut P x) y) : sz y < sz x :=
  Nat.lt_of_not_ge (fun le => p.1.2 (h _ m e _ ⟨p.1.1,p.2⟩ le))

theorem high_stop (cls : Closed P) (h : Sharp c P j) (le : j ≤ 3)
    (cap : ∀ t, Terminals c P t → sz t ≤ j)
    (p : 1 ≤ i) (e : i ≤ 10) : Ends P i := by
  have lab := sizeLabels h cap
  have k : Labels c P 3 := ⟨lab.id,fun t m u => Nat.lt_of_lt_of_le (lab.bound t m u) le,lab.back⟩
  exact fun _ r ok => high_end (k.rate (cls.res _)) r ok p e

theorem term_stop (cls : Closed P) (h : Sharp c P j) (le : j ≤ 4)
    (m : Terminals c P x) (e : sz x ≤ j) (p : 1 ≤ i) (q : i ≤ 10) :
    Ends (Tree.cut P x) i := by
  have k : Sharp c (Tree.cut P x) (j-1) := fun _ a b => h.cut _ _ a (by omega)
  exact high_stop (cls.cut _) k (by omega) (fun t v => by
    have := h.limit m e t v; omega) p q

noncomputable def dataSlot (a d : Color) : Slot where
  k := 0
  X := Forest
  P := All (Mono d)
  rank := mf V
  w := 3
  good := (mono_rate d).bag
  E t l m := t = node a l ∧ m = []
  arity := fun p => by rw [p.2]; rfl
  cost := by
    rintro _ l _ ⟨rfl,rfl⟩
    change 1+forestSize l+0 ≤ sz _
    rw [sz]; omega
  down := fun p => by simp [p.2]
  root := by
    rintro _ _ _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ e _
    exact root_emb e

theorem Scene.basic (h : Scene c a d P) : Covers c P [dataSlot a d] 3 := by
  constructor
  · intro s m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,(Small.mf (show Small 3 V from ⟨.high _,high_lt (by decide)⟩)).lt⟩
  · intro t m e
    obtain ⟨l,rfl,p⟩ := h.tip _ ⟨m,e⟩
    exact ⟨_,List.mem_cons_self,l,p,rfl,rfl⟩

def easy (n : Nat) := 1000^n
theorem easy_mono (e : i ≤ j) : easy i ≤ easy j := Nat.pow_le_pow_right (by decide) e

theorem free_small (h : Scene c a d P) (s : Sharp c P j) (m : P x)
    (p : sz x ≤ 6)
    (cap : ∀ t, Emb t x → color t ≠ c → sz t ≤ j ∧ sz t ≤ 3) :
    Reduced Tree (Tree.cut P x) B (easy (sz x)) := by
  induction x using (measure sz).wf.induction with
  | h x ih =>
    by_cases q : color x = c
    · cases x with
      | node b l =>
        change b = c at q
        subst b
        have sub (y) (u : y ∈ l) : Reduced Tree (Tree.cut P y) B (easy (forestSize l)) := by
          have lt := child_lt (y := node c l) u
          obtain ⟨v,w,e,t,k⟩ := ih y lt (h.cl _ m _ (below u)) (by omega)
            (fun _ z => cap _ (z.trans (below u)))
          rw [sz] at lt
          exact ⟨v,w,e,Nat.le_trans t (easy_mono (by omega)),k⟩
        obtain ⟨v,w,e,t,k⟩ := free_residual (h.cl.res _) h.basic sub
        refine ⟨_,_,e,Nat.le_trans t ?_,k⟩
        change (l.length+2)*(4+l.length*(easy (forestSize l)+2)+1) ≤ easy (sz (node c l))
        rw [sz] at p ⊢
        have len := length_le_size l
        have le : l.length ≤ 5 := by omega
        have z : 1 ≤ easy (forestSize l) := Nat.pow_pos (by decide)
        have f := Nat.mul_le_mul (show l.length+2 ≤ 7 by omega)
          (Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul_right (easy (forestSize l)+2) le) 4) 1)
        apply Nat.le_trans f
        unfold easy at *
        rw [Nat.pow_succ]
        omega
    · have e := cap x (.refl _) q
      have low : Sharp c (Tree.cut P x) 2 := (h.cut _).sharp
      have g := sizeLabels low (fun t v => by
        have := s.limit (x := x) ⟨m,q⟩ e.1 t v; omega)
      exact ⟨_,_,high_lt (show 2 < 3 by decide),
        Nat.le_trans (show uw 2 ≤ easy 1 by decide) (easy_mono (sz_pos x)),g.rate (h.cl.cut _ |>.res _)⟩

theorem free_stop (h : Scene c a d P) (s : Sharp c P j) (m : P x)
    (p : sz x ≤ 6)
    (cap : ∀ t, Emb t x → color t ≠ c → sz t ≤ j ∧ sz t ≤ 3)
    (g : 1 ≤ i) (k : i ≤ 10) : Ends (Tree.cut P x) i := by
  obtain ⟨_,w,e,t,r⟩ := free_small h s m p cap
  have u := Nat.le_trans t (easy_mono p)
  have f : easy 6 ≤ 2^100 := by decide
  have g' : w ≤ scale := Nat.le_trans u (Nat.le_trans f (Nat.le_add_left _ _))
  exact fun _ r' v => small_end ⟨_,r,e⟩ (Nat.le_trans g' (Nat.le_mul_of_pos_left _ (by decide))) r' v g k

theorem strict_child (p : Emb t x) (e : color t ≠ color x) : sz t < sz x := by
  cases x; cases t
  rcases Emb.node_iff.mp p with ⟨y,m,v⟩|⟨q,_⟩
  · exact Nat.lt_of_le_of_lt v.size_le (child_lt m)
  · exact (e q).elim
end Phi

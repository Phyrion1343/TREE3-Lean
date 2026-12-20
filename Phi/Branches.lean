import Phi.Boxes
import Phi.ShortForest

namespace Phi.Finite
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c : Color} {P Q : RT → Prop} {L : List RT → Prop} {d n : Nat}
  {t x y : RT} {l m : List RT}

abbrev Kids : Space := ⟨List RT,Matches Emb,fun l => forestSize l+1⟩
def Short (P : RT → Prop) (n : Nat) (l : List RT) := l.length ≤ n ∧ All P l

/-- Zero denotes an unused position. A used position increases all
its coordinates by one, covered by the cost of the parent. -/
theorem Box.kids (h : Box Tree d P) (pos : 1 ≤ d) (n : Nat) :
    Box Kids (n*d) (Short P n) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul]
    apply unit_box
    rintro a ⟨e,_⟩ b _
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0)]
    exact Matches.nil _
  | succ n ih =>
    obtain ⟨R,f,b⟩ := h
    obtain ⟨S,g,a⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    let cat (v w : Vec) i := if i < d then v i+1 else w (i-d)
    refine ⟨fun l z => (l = [] ∧ z = fun _ => 0) ∨
      ∃ x m v w, l = x::m ∧ R x v ∧ S m w ∧ z = cat v w,?_,?_⟩
    · rintro (_|⟨x,m⟩) ⟨j,p⟩
      · exact ⟨_,.inl ⟨rfl,rfl⟩,fun _ _ => Nat.zero_le _⟩
      obtain ⟨v,r,u⟩ := f x (all_cons p).1
      obtain ⟨w,s,l⟩ := g m ⟨Nat.le_of_succ_le_succ j,(all_cons p).2⟩
      refine ⟨_,.inr ⟨_,_,_,_,rfl,r,s,rfl⟩,fun i t => ?_⟩
      change cat _ _ i ≤ forestSize (x::m)+1
      rw [forestSize]
      unfold cat; split
      · have : v i ≤ sz x := u _ (by omega); omega
      · have : w (i-d) ≤ forestSize m+1 := l _ (by omega); omega
    · rintro _ _ _ _ (⟨rfl,rfl⟩|⟨x,m,v,w,rfl,r,s,rfl⟩) e le
      · exact Matches.nil _
      rcases e with ⟨rfl,rfl⟩|⟨y,l,p,q,rfl,t,u,rfl⟩
      · have := le 0 (by omega)
        simp [cat,show 0 < d by omega] at this
      refine Matches.cons (b _ _ _ _ r t ?_) (a _ _ _ _ s u ?_)
      · intro i j
        simpa [cat,j] using le i (by omega)
      · intro i j
        simpa [cat,show ¬ i+d < d by omega] using le (i+d) (by omega)

def Node (c : Color) (L : List RT → Prop) (x : RT) := ∃ l, x = node c l ∧ L l
def Branch (c : Color) (P : RT → Prop) := Node c (Short P 2)

theorem Box.node (h : Box Kids d L) (c) : Box Tree d (Node c L) := by
  apply h.pull (fun t l => t = RT.node c l)
  · rintro _ ⟨l,rfl,a⟩; exact ⟨_,a,rfl,Nat.le_refl _⟩
  · rintro _ _ _ _ rfl rfl u; exact root_emb u

theorem Box.binary (h : Box Tree d P) (p : 1 ≤ d) (c) : Box Tree (2*d) (Branch c P) :=
  (h.kids p 2).node c

theorem Cover.node (h : Cover Forest d n L) (c) : Cover Tree d n (Node c L) := by
  apply h.pull (fun t l => t = RT.node c l)
  · rintro _ ⟨l,rfl,a⟩; exact ⟨_,a,rfl,Nat.le_add_right _ 1⟩
  · rintro _ _ _ _ rfl rfl u; exact root_emb u

def Stem (c : Color) (P : RT → Prop) (t : RT) := ∃ i x, P x ∧ t = wrap c i x

theorem Cover.stem (h : Cover Tree d n P) (c) : Cover Tree (1+d) n (Stem c P) := by
  apply (count.times h).pull (fun x b => x = wrap c b.1 b.2)
  · rintro _ ⟨i,t,p,rfl⟩
    exact ⟨(i,t),⟨trivial,p⟩,rfl,Nat.le_of_eq (size_wrap c i t).symm⟩
  · rintro _ _ _ _ rfl rfl ⟨i,e⟩
    exact wrap_mono i e

theorem stems (h : Box Tree d P) (c) : Box Tree (1+d) (Stem c P) := by
  apply (count.prod h).pull (fun x b => x = wrap c b.1 b.2)
  · rintro _ ⟨i,t,p,rfl⟩
    exact ⟨(i,t),⟨trivial,p⟩,rfl,Nat.le_of_eq (size_wrap c i t).symm⟩
  · rintro _ _ _ _ rfl rfl ⟨i,e⟩
    exact wrap_mono i e

theorem cons_embed (e : l.Perm (x::m)) {v k} (j : v.Perm (y::k))
    (a : Emb x y) (b : Matches Emb m k) : Matches Emb l v :=
  (perm_matches e).whole ((Matches.cons a b).whole (perm_matches j.symm))

def Picked (P : RT → Prop) (L : List RT → Prop) (l : List RT) :=
  ∃ y ts, l.Perm (y::ts) ∧ P y ∧ L ts

theorem picked (h : Box Tree 1 P) (g : Cover Forest d n L) : Cover Forest (1+d) n (Picked P L) := by
  apply (h.times g).pull (X := Forest) (fun l b => l.Perm (b.1::b.2))
  · rintro l ⟨y,k,e,u,v⟩
    exact ⟨(y,k),⟨u,v⟩,e,Nat.le_of_eq (perm_cost e).symm⟩
  · rintro _ _ _ _ e f ⟨a,b⟩
    exact cons_embed e f a b

theorem equal_sizes (h : Phi.Chain P) (a : All (fun x => P x ∧ sz x = n) l)
    (b : All (fun x => P x ∧ sz x = n) m) (le : l.length ≤ m.length) : Matches Emb l m := by
  induction l generalizing m with
  | nil => exact .nil _
  | cons x l ih =>
    cases m with
    | nil => simp at le
    | cons y m =>
      obtain ⟨⟨p,e⟩,r⟩ := all_cons a
      obtain ⟨⟨q,f⟩,s⟩ := all_cons b
      exact .cons (h _ p _ q (by omega)) (ih r s (Nat.le_of_succ_le_succ le))

theorem sizes (h : Phi.Chain P) (n : Nat) :
    Box Forest n (All (fun t => P t ∧ sz t ≤ n)) := by
  induction n with
  | zero =>
    apply unit_box
    rintro (_|⟨x,l⟩) a m _
    · exact .nil _
    · have := (all_cons a).1.2
      have := sz_pos x
      omega
  | succ n ih =>
    rw [Nat.add_comm]
    let q := fun t => P t ∧ sz t = n+1
    apply (count.prod ih).pull (X := Forest)
      (fun l b => ∃ k, l.Perm (k++b.2) ∧ All q k ∧ k.length = b.1)
    · intro l p
      let f (x : RT) := decide (sz x = n+1)
      let k := l.filter f
      let m := l.filter (fun t => !f t)
      have e : l.Perm (k++m) := (List.filter_append_perm _ _).symm
      refine ⟨(k.length,m),⟨trivial,?_⟩,⟨k,e,?_,rfl⟩,?_⟩
      · intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        have := p _ a
        simp [f] at b
        exact ⟨this.1,by omega⟩
      · intro x hx
        obtain ⟨a,b⟩ := List.mem_filter.mp hx
        exact ⟨(p _ a).1,of_decide_eq_true b⟩
      · change k.length + forestSize m ≤ forestSize l
        rw [perm_forest e]
        have := length_le_size k
        omega
    · rintro l b m a ⟨k,e,u,r⟩ ⟨s,f,v,t⟩ ⟨j,w⟩
      have k := equal_sizes h u v (by rw [r,t]; exact j)
      exact (perm_matches e).whole ((k.append w).whole (perm_matches f.symm))

theorem avoid_chain (h : Phi.Chain P) (p : All P l) (e : forestSize l ≤ n+1) :
    Cover Forest n l.length (Forest.cut (All P) l) := by
  induction l generalizing n with
  | nil =>
    refine ⟨[],Nat.le_refl _,by simp,fun m p => (p.2 (Matches.nil _)).elim⟩
  | cons x l ih =>
    obtain ⟨a,b⟩ := all_cons p
    rw [forestSize] at e
    have := sz_pos x
    have t := (sizes h n).one
    have base (m) (p : Forest.cut (All P) (x::l) m)
        (no : ¬ ∃ y ∈ m, sz x ≤ sz y) : All (fun t => P t ∧ sz t ≤ n) m := by
      intro y z
      exact ⟨p.1 _ z,Nat.le_of_not_gt (fun k => no ⟨_,z,by omega⟩)⟩
    cases l with
    | nil =>
      apply t.sub
      intro m k
      apply base m k
      rintro ⟨y,u,j⟩
      obtain ⟨v,r⟩ := pop u
      exact k.2 ((Matches.cons (h _ a _ (k.1 _ u) j) (.nil v)).whole (perm_matches r.symm))
    | cons y l =>
      have w := sz_pos y
      have s : 1 ≤ forestSize (y::l) := by rw [forestSize]; omega
      have z := picked (chain_box Tree P h) (ih b (n := n-1) (by omega))
      rw [show 1+(n-1)=n by omega] at z
      rw [List.length_cons,Nat.add_comm]
      apply (t.join z).sub
      intro m k
      by_cases j : ∃ y ∈ m, sz x ≤ sz y
      · obtain ⟨v,u,j⟩ := j
        obtain ⟨l,r⟩ := pop u
        exact .inr ⟨_,_,r,k.1 _ u,(all_cons (all_perm r k.1)).2,fun a' =>
          k.2 ((Matches.cons (h _ a _ (k.1 _ u) j) a').whole (perm_matches r.symm))⟩
      · exact .inl (base _ k j)

end Phi.Finite

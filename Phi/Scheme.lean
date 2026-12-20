import Phi.Bag
namespace Phi
open Tree3 RT Classical

inductive Along : List RT → List RT → Prop where
  | nil : Along [] []
  | cons {a b : RT} {l m : List RT} (e : Emb a b) (tail : Along l m) : Along (a::l) (b::m)

inductive Hole : Nat → List RT → RT → List RT → Prop where
  | here (x l) : Hole 0 (x::l) x l
  | later {j : Nat} {l m : List RT} {x : RT} (t : RT) (k : Hole j l x m) :
      Hole (j+1) (t::l) x (t::m)

variable {a b t x y : RT} {l m s r : List RT} {j : Nat}
theorem Along.matching (h : Along l m) : Matches Emb l m := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem Hole.info (h : Hole j l x s) :
    x ∈ l ∧ l.length = s.length+1 ∧ forestSize l = sz x + forestSize s ∧ ∀ t ∈ s, t ∈ l := by
  induction h with
  | here => simp [forestSize]; exact fun _ h => .inr h
  | later a k ih =>
    obtain ⟨v,w,z,p⟩ := ih
    refine ⟨List.mem_cons_of_mem _ v,by simp [w],?_,?_⟩
    · rw [forestSize,forestSize,z]; omega
    · intro t m
      exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (p _))

theorem Hole.plug (h : Hole j l x s) (k : Hole j m y r) (e : Emb x y) (g : Along s r) :
    Along l m := by
  induction h generalizing m r with
  | here => cases k; exact .cons e g
  | later _ _ ih =>
    cases k with
    | later _ u => cases g with | cons p q => exact .cons p (ih u e q)

theorem gap (len : l.length = m.length) (h : ¬ Along l m) :
    ∃ j x y s r, Hole j l x s ∧ Hole j m y r ∧ ¬ Emb x y := by
  induction l generalizing m with
  | nil =>
    cases m
    · exact (h .nil).elim
    · contradiction
  | cons a l ih =>
    cases m with
    | nil => contradiction
    | cons b m =>
      by_cases e : Emb a b
      · obtain ⟨i,x,y,s,r,u,v,bad⟩ := ih (by simpa using len) (fun k => h (.cons e k))
        exact ⟨_,_,_,_,_,.later a u,.later b v,bad⟩
      · exact ⟨_,_,_,_,_,.here _ _,.here _ _,e⟩

/-- One constructor with fixed recursive positions and separately ranked data. -/
structure Slot where
  k : Nat
  X : Space
  P : X.α → Prop
  rank : T
  w : Nat
  good : Rate X P rank w
  E : RT → X.α → List RT → Prop
  arity : ∀ {a d l}, E a d l → l.length = k
  cost : ∀ {a d l}, E a d l → 1 + X.cost d + forestSize l ≤ sz a
  down : ∀ {a d l}, E a d l → ∀ t ∈ l, Emb t a
  root : ∀ {a b d f l m}, E a d l → E b f m → X.rel d f → Along l m → Emb a b

def Uses (P : RT → Prop) (t : RT) (s : Slot) :=
  ∃ d l, s.P d ∧ All P l ∧ s.E t d l
def Builds (P : RT → Prop) (L : List Slot) :=
  ∀ t, P t → ∃ s ∈ L, Uses P t s
def MaxK (n : Nat) (L : List Slot) := ∀ s ∈ L, s.k ≤ n
def load : List Slot → Nat
  | [] => 0
  | a::l => 1+a.w+load l

def Slot.restrict (s : Slot) {P r w} (h : Rate s.X P r w) : Slot where
  k := s.k
  X := s.X
  P := P
  rank := r
  w := w
  good := h
  E := s.E
  arity := s.arity
  cost := s.cost
  down := s.down
  root := s.root

noncomputable def Slot.hide (s : Slot) (j : Nat) {P r w} (h : Rate Tree P r w) : Slot where
  k := s.k - 1
  X := s.X.pair Tree
  P := s.X.both Tree s.P P
  rank := pow (s.rank ⊞ r)
  w := 1+s.w+w
  good := s.good.prod h
  E a d l := ∃ v, s.E a d.1 v ∧ Hole j v d.2 l
  arity := by rintro _ _ _ ⟨_,p,q⟩; have := s.arity p; have := q.info.2.1; omega
  cost := by
    rintro _ d _ ⟨_,p,q⟩
    change 1+(s.X.cost d.1 + sz d.2) + _ ≤ _
    have u := s.cost p
    rw [q.info.2.2.1] at u
    omega
  down := by
    rintro _ _ _ ⟨_,p,q⟩ t m
    exact s.down p _ (q.info.2.2.2 _ m)
  root := by
    rintro _ _ _ _ _ _ ⟨_,p,q⟩ ⟨_,u,v⟩ e f
    exact s.root p u e.1 (q.plug v e.2 f)

theorem child_size (f : Slot) {d} (e : f.E t d l) (m : x ∈ l) : sz x < sz t := by
  have h := child_lt (y := node 0 l) m
  have := f.cost e
  rw [sz] at h
  omega

theorem load_add (L M) : load (L++M) = load L + load M := by
  induction L with
  | nil => simp [load]
  | cons s l ih => simp [load,ih,Nat.add_assoc]

theorem load_perm {L M} (e : List.Perm L M) : load L = load M := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp [load,ih]
  | swap => simp only [load]; omega
  | trans _ _ i j => exact i.trans j

end Phi

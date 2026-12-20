import Phi.Term

/-! Finite unions of sets coded by tuples of natural numbers.
Coordinates are compared only within one set. Codes can be multivalued. -/
namespace Phi.Finite
open Tree3 RT Position Classical
open Tree3.Binary hiding mark

abbrev Vec := Nat → Nat
def Fits (d n : Nat) (v : Vec) := ∀ i, i < d → v i ≤ n
def Le (d : Nat) (v w : Vec) := ∀ i, i < d → v i ≤ w i
def Box (X : Space) (d : Nat) (P : X.α → Prop) :=
  ∃ R : X.α → Vec → Prop,
    (∀ x, P x → ∃ v, R x v ∧ Fits d (X.cost x) v) ∧
    ∀ x v y w, R x v → R y w → Le d v w → X.rel x y

def Hit {α : Type} (cs : List (α → Prop)) (t : α) := ∃ C ∈ cs, C t
def Cover (X : Space) (d n : Nat) (P : X.α → Prop) :=
  ∃ cs, cs.length ≤ n ∧ (∀ C ∈ cs, Box X d C) ∧ ∀ x, P x → Hit cs x

variable {X Y : Space} {d e n m : Nat} {P P' : X.α → Prop} {Q : Y.α → Prop}

theorem Fits.up {v : Vec} (h : Fits d n v) (l : n ≤ m) : Fits d m v :=
  fun _ j => Nat.le_trans (h _ j) l

theorem Box.lift (h : Box X d P) (le : d ≤ e) : Box X e P := by
  obtain ⟨R,g,k⟩ := h
  let pad (v : Vec) (i) := if i < d then v i else 0
  refine ⟨fun t v => ∃ u, R t u ∧ v = pad u,?_,?_⟩
  · intro t p
    obtain ⟨v,r,b⟩ := g t p
    refine ⟨_,⟨_,r,rfl⟩,fun i _ => ?_⟩
    unfold pad; split
    · exact b _ (by omega)
    · omega
  · rintro x _ y _ ⟨v,a,rfl⟩ ⟨w,b,rfl⟩ u
    apply k _ _ _ _ a b
    intro i j
    simpa only [pad,if_pos j] using u i (by omega)

theorem Box.one (h : Box X d P) : Cover X d 1 P :=
  ⟨[P],Nat.le_refl _,by simpa using h,fun _ p => ⟨_,List.mem_cons_self,p⟩⟩

theorem Cover.up (h : Cover X d n P) (le : d ≤ e) (k : n ≤ m) : Cover X e m P := by
  obtain ⟨cs,t,g,u⟩ := h
  exact ⟨_,Nat.le_trans t k,fun _ r => (g _ r).lift le,u⟩

theorem Cover.sub (h : Cover X d n P) (p : ∀ t, P' t → P t) : Cover X d n P' := by
  obtain ⟨cs,t,g,u⟩ := h
  exact ⟨_,t,g,fun _ m => u _ (p _ m)⟩

theorem Cover.join (h : Cover X d n P) (g : Cover X d m P') :
    Cover X d (n+m) (fun x => P x ∨ P' x) := by
  obtain ⟨cs,t,c,u⟩ := h
  obtain ⟨bs,l,b,v⟩ := g
  refine ⟨cs++bs,by rw [List.length_append]; omega,fun _ q => (List.mem_append.mp q).elim
    (c _) (b _),?_⟩
  rintro x (p|p)
  · obtain ⟨_,k,j⟩ := u _ p
    exact ⟨_,List.mem_append_left _ k,j⟩
  · obtain ⟨_,k,j⟩ := v _ p
    exact ⟨_,List.mem_append_right _ k,j⟩

theorem Box.pull (h : Box Y d Q) (E : X.α → Y.α → Prop)
    (cov : ∀ x, P x → ∃ y, Q y ∧ E x y ∧ Y.cost y ≤ X.cost x)
    (back : ∀ x y u v, E x y → E u v → Y.rel y v → X.rel x u) : Box X d P := by
  obtain ⟨R,g,k⟩ := h
  refine ⟨fun x v => ∃ y, E x y ∧ R y v,?_,?_⟩
  · intro x px
    obtain ⟨y,q,r,t⟩ := cov x px
    obtain ⟨v,a,b⟩ := g _ q
    exact ⟨_,⟨_,r,a⟩,b.up t⟩
  · rintro _ _ _ _ ⟨_,r,a⟩ ⟨_,s,b⟩ j
    exact back _ _ _ _ r s (k _ _ _ _ a b j)

theorem Cover.pull (h : Cover Y d n Q) (E : X.α → Y.α → Prop)
    (cov : ∀ x, P x → ∃ y, Q y ∧ E x y ∧ Y.cost y ≤ X.cost x)
    (back : ∀ x y u v, E x y → E u v → Y.rel y v → X.rel x u) : Cover X d n P := by
  obtain ⟨cs,t,g,u⟩ := h
  let lift (C : Y.α → Prop) (x : X.α) := ∃ y, C y ∧ E x y ∧ Y.cost y ≤ X.cost x
  refine ⟨cs.map lift,by simpa using t,?_,?_⟩
  · intro b m
    obtain ⟨C,p,rfl⟩ := List.mem_map.mp m
    exact (g _ p).pull E (fun _ => id) back
  · intro x p
    obtain ⟨y,a,b,c⟩ := cov _ p
    obtain ⟨C,m,k⟩ := u y a
    exact ⟨_,List.mem_map_of_mem m,y,k,b,c⟩

theorem Box.prod (h : Box X d P) (k : Box Y e Q) :
    Box (X.pair Y) (d+e) (X.both Y P Q) := by
  obtain ⟨R,g,a⟩ := h
  obtain ⟨S,f,b⟩ := k
  let cat (v w : Vec) i := if i < d then v i else w (i-d)
  refine ⟨fun t z => ∃ v w, R t.1 v ∧ S t.2 w ∧ z = cat v w,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨p,q⟩
    obtain ⟨v,r,u⟩ := g _ p
    obtain ⟨w,s,l⟩ := f _ q
    refine ⟨_,⟨_,_,r,s,rfl⟩,fun i j => ?_⟩
    change cat _ _ i ≤ X.cost x + Y.cost y
    unfold cat; split
    · exact Nat.le_trans (u i (by omega)) (Nat.le_add_right _ _)
    · exact Nat.le_trans (l (i-d) (by omega)) (Nat.le_add_left _ _)
  · rintro x _ y _ ⟨v,w,r,s,rfl⟩ ⟨p,q,t,u,rfl⟩ l
    constructor
    · apply a _ _ _ _ r t
      intro i j
      simpa [cat,j] using l i (by omega)
    · apply b _ _ _ _ s u
      intro i j
      simpa [cat,show ¬ i+d < d by omega] using l (i+d) (by omega)

theorem Box.times (h : Box X d P) (k : Cover Y e n Q) :
    Cover (X.pair Y) (d+e) n (X.both Y P Q) := by
  obtain ⟨cs,t,g,u⟩ := k
  refine ⟨cs.map (X.both Y P),by simpa using t,?_,?_⟩
  · intro b m
    obtain ⟨C,p,rfl⟩ := List.mem_map.mp m
    exact h.prod (g _ p)
  · rintro ⟨x,y⟩ ⟨p,q⟩
    obtain ⟨C,m,k⟩ := u _ q
    exact ⟨_,List.mem_map_of_mem m,p,k⟩

theorem unit_box (X : Space) (P : X.α → Prop)
    (k : ∀ x, P x → ∀ y, P y → X.rel x y) : Box X 0 P :=
  ⟨fun x _ => P x,fun _ p => ⟨fun _ => 0,p,fun _ _ => Nat.zero_le _⟩,
    fun _ _ _ _ p q _ => k _ p _ q⟩

theorem chain_box (X : Space) (P : X.α → Prop)
    (k : ∀ x, P x → ∀ y, P y → X.cost x ≤ X.cost y → X.rel x y) : Box X 1 P := by
  refine ⟨fun x v => P x ∧ v 0 = X.cost x,fun x p =>
    ⟨fun _ => X.cost x,⟨p,rfl⟩,fun _ _ => Nat.le_refl _⟩,?_⟩
  rintro _ _ _ _ ⟨p,r⟩ ⟨q,s⟩ l
  exact k _ p _ q (r ▸ s ▸ l 0 (by decide))

abbrev Count : Space := ⟨Nat,(· ≤ ·),id⟩
theorem count : Box Count 1 (fun _ => True) := chain_box _ _ (fun _ _ _ _ p => p)

/-- After using a d+1 dimensional box, fix one coordinate smaller
than the one just used and forget it. -/
theorem Box.slice {x} (h : Box X (d+1) P) (px : P x) :
    Cover X d ((d+1)*X.cost x) (X.cut P x) := by
  obtain ⟨R,g,k⟩ := h
  obtain ⟨v,t,u⟩ := g _ px
  let A (i j : Nat) (y : X.α) := i < d+1 ∧ ∃ w, R y w ∧ Fits (d+1) (X.cost y) w ∧ w i = j
  let del (i : Nat) (w : Vec) (b : Nat) := if b < i then w b else w (b+1)
  let row (i) := (List.range (X.cost x)).map (A i)
  refine ⟨(List.range (d+1)).flatMap row,?_,?_,?_⟩
  · have aux (l : List Nat) : (l.flatMap row).length = l.length*X.cost x := by
      induction l with
      | nil => simp
      | cons i l ih => rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
          Nat.succ_mul]; simp [row,Nat.add_comm]
    rw [aux,List.length_range]; exact Nat.le_refl _
  · intro C m
    obtain ⟨i,hi,b⟩ := List.mem_flatMap.mp m
    have := List.mem_range.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    refine ⟨fun y z => ∃ w, R y w ∧ w i = j ∧ z = del i w,?_,?_⟩
    · rintro y ⟨_,w,s,l,e⟩
      refine ⟨_,⟨_,s,e,rfl⟩,fun a ha => ?_⟩
      unfold del; split <;> exact l _ (by omega)
    · rintro _ _ _ _ ⟨w,s,e,rfl⟩ ⟨w',s',e',rfl⟩ a
      apply k _ _ _ _ s s'
      intro b hb
      by_cases y : b < i
      · simpa [del,y] using a b (by omega)
      by_cases z : b = i
      · rw [z,e,e']; exact Nat.le_refl _
      simpa [del,show ¬ b-1 < i by omega,show b-1+1=b by omega] using a (b-1) (by omega)
  · rintro y ⟨py,no⟩
    obtain ⟨w,s,l⟩ := g _ py
    have ex : ∃ i, i < d+1 ∧ w i < v i := by
      apply Classical.byContradiction
      intro n
      exact no (k _ _ _ _ t s (fun i m => Nat.le_of_not_gt fun b => n ⟨_,m,b⟩))
    obtain ⟨i,m,lt⟩ := ex
    exact ⟨A i (w i),List.mem_flatMap.mpr ⟨i,List.mem_range.mpr m,
      List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_of_lt_of_le lt (u _ m)),rfl⟩⟩,m,w,s,l,rfl⟩

end Phi.Finite

import Phi.Pivot
namespace Phi
open Tree3 RT Comb Binary Position Classical

variable {a c d : Color} {x y t : RT} {l k : List RT} {i j : Nat} {P : RT → Prop}

def Mono (d : Color) (x : RT) := ∀ t, Emb t x → color t = d
def Closed (P : RT → Prop) := ∀ x, P x → ∀ t, Emb t x → P t
theorem Closed.cut (p : Closed P) (x) : Closed (Tree.cut P x) :=
  fun _ px _ e => ⟨p _ px.1 _ e,fun f => px.2 (Emb.trans f e)⟩
theorem Closed.res (p : Closed P) (c) : Restricted P c :=
  fun _ e _ m => p _ e _ (below m)
theorem mono_closed (d) : Closed (Mono d) := fun _ p _ e _ f => p _ (f.trans e)
theorem Mono.head (m : Mono d x) : color x = d := m x (.refl _)
theorem Mono.tip (m : Mono d x) : Emb (leaf d) x := by
  rw [← m.head]; cases x; exact leaf_node _ _

theorem mono_rate (d) : Rate Tree (Mono d) V 2 :=
  (plainLabels d (fun _ p => Mono.head p)).rate ((mono_closed d).res _)

theorem root_leaf (h : color x = a) : Emb (leaf a) x := by
  rw [← h]; cases x; exact leaf_node _ _

theorem small_leaf (h : sz t ≤ 1) : t = leaf (color t) := by
  cases t with
  | node a l =>
    rw [sz] at h
    have := length_le_size l
    rw [List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)]
    rfl

theorem small_mono (m : Mono d x) (h : sz x ≤ 1) : x = leaf d := by
  rw [small_leaf h,m.head]

theorem one_or_more (h : All (Mono d) l) (p : 1 < sz (node a l)) :
    Emb (up a (leaf d)) (node a l) := by
  cases l with
  | nil => exact ((by decide : ¬ 1 < 1) p).elim
  | cons t l => exact root_emb (.cons (h t List.mem_cons_self).tip (.nil _))

theorem Mono.edge (m : Mono d x) (p : 1 < sz x) : Emb (up d (leaf d)) x := by
  cases x with
  | node a l =>
    have e : a = d := m.head
    subst a
    exact one_or_more ((mono_closed d).res d _ m) p

theorem all_small (p : forestSize l ≤ 1) : l = [] ∨ ∃ a, l = [leaf a] := by
  cases l with
  | nil => exact .inl rfl
  | cons t l =>
    rw [forestSize] at p
    have := sz_pos t; have := length_le_size l
    rw [List.eq_nil_of_length_eq_zero (show l.length = 0 by omega)]
    exact .inr ⟨color t,congrArg (fun v => [v]) (small_leaf (by omega))⟩

theorem node_two (h : All (Mono d) l) (p : sz (node a l) ≤ 2) :
    l = [] ∨ l = [leaf d] := by
  rw [sz] at p
  rcases all_small (l := l) (by omega) with e|⟨b,rfl⟩
  · exact .inl e
  · have e : b = d := (h _ List.mem_cons_self).head
    rw [e]; exact .inr rfl

theorem node_three (h : All (Mono d) l) (p : sz (node a l) ≤ 3) :
    l = [] ∨ l = [leaf d] ∨ l = [up d (leaf d)] ∨ l = [leaf d,leaf d] := by
  cases l with
  | nil => exact .inl rfl
  | cons x l =>
    have m := (all_cons h).1
    rw [sz,forestSize] at p
    have := sz_pos x
    rcases all_small (l := l) (by omega) with rfl|⟨b,rfl⟩
    · cases x with
      | node e k =>
        have q : e = d := m.head
        subst e
        rcases node_two ((mono_closed d).res d _ m) (a := d) (by omega) with rfl|rfl <;>
          simp [up,leaf]
    · have e : b = d := ((all_cons h).2 _ List.mem_cons_self).head
      rw [e,small_mono m (by change sz x + 1 + 1 ≤ 3 at p; omega)]
      simp

def Tip (a d : Color) (t : RT) := ∃ l, t = node a l ∧ All (Mono d) l

theorem tip_compare (p : Tip a d x) (q : Tip a d y) (k : sz x ≤ 2) (e : sz x ≤ sz y) :
    Emb x y := by
  obtain ⟨l,rfl,f⟩ := p
  obtain ⟨m,rfl,g⟩ := q
  rcases node_two f k with rfl|rfl
  · exact leaf_node _ _
  · exact one_or_more g e

def Chain (P : RT → Prop) := ∀ x, P x → ∀ y, P y → sz x ≤ sz y → Emb x y
def TipCut (a d : Color) (t y : RT) := Tip a d y ∧ ¬ Emb t y

theorem star_chain (a d : Color) : Chain (TipCut a d (up a (up d (leaf d)))) := by
  have flat (t) (h : TipCut a d (up a (up d (leaf d))) t) :
      ∃ l, t = node a l ∧ ∀ y ∈ l, y = leaf d := by
    obtain ⟨⟨l,rfl,p⟩,no⟩ := h
    refine ⟨_,rfl,?_⟩
    intro y m
    apply small_mono (p _ m)
    apply Nat.le_of_not_gt
    intro e
    obtain ⟨b,pm⟩ := pop m
    exact no (root_emb ((Matches.cons ((p _ m).edge e) (.nil _)).whole (perm_matches pm.symm)))
  intro x p y q e
  obtain ⟨l,rfl,u⟩ := flat _ p
  obtain ⟨m,rfl,v⟩ := flat _ q
  apply root_emb
  rw [sz,sz] at e
  clear p q
  induction l generalizing m with
  | nil => exact .nil _
  | cons t l ih =>
    have a := u t List.mem_cons_self
    subst t
    cases m with
    | nil =>
      change _ ≤ 0+1 at e
      rw [forestSize] at e
      have := sz_pos (leaf d); omega
    | cons z m =>
      have b := v z List.mem_cons_self
      subst z
      rw [forestSize,forestSize] at e
      exact .cons (.refl _) (ih (fun _ h => u _ (List.mem_cons_of_mem _ h))
        m (fun _ h => v _ (List.mem_cons_of_mem _ h)) (by omega))

theorem thin (p : TipCut a d (node a [leaf d,leaf d]) x) :
    x = leaf a ∨ ∃ t, x = up a t ∧ Mono d t := by
  obtain ⟨⟨l,rfl,u⟩,no⟩ := p
  match l with
  | [] => exact .inl rfl
  | [t] => exact .inr ⟨_,rfl,u _ List.mem_cons_self⟩
  | x::y::l => exact (no (root_emb (.cons (u _ List.mem_cons_self).tip
    (.cons ((all_cons u).2 _ List.mem_cons_self).tip (.nil _))))).elim

theorem Mono.tip_form (m : Mono d t) : Tip d d t := by
  cases t with
  | node a l =>
    have q : a = d := m.head
    subst a
    exact ⟨_,rfl,(mono_closed _).res _ _ m⟩

theorem nofork (m : Mono d t) (p : ¬ Emb (node d [leaf d,leaf d]) t) : Line d t := by
  induction t using (measure sz).wf.induction with
  | h t ih =>
    rcases thin ⟨m.tip_form,p⟩ with rfl|⟨x,rfl,h⟩
    · exact ⟨0,rfl⟩
    · obtain ⟨n,rfl⟩ := ih x (child_lt (y := up d x) List.mem_cons_self)
        h (fun e => p (e.trans (sub_up _ _)))
      exact ⟨n+1,rfl⟩

theorem mono_cut (m : Mono d t) (p : sz t ≤ 3) :
    Chain (fun x => Mono d x ∧ ¬ Emb t x) := by
  obtain ⟨l,rfl,h⟩ := m.tip_form
  rcases node_three h p with rfl|rfl|rfl|rfl
  · rintro x ⟨v,k⟩; exact (k v.tip).elim
  · rintro x ⟨v,k⟩ y ⟨u,_⟩ e
    exact tip_compare v.tip_form u.tip_form (by have := Nat.le_of_not_gt (fun z => k (v.edge z)); omega) e
  · rintro x ⟨v,k⟩ y ⟨u,w⟩ e
    exact star_chain d d _ ⟨v.tip_form,k⟩ _ ⟨u.tip_form,w⟩ e
  · rintro x ⟨v,k⟩ y ⟨u,w⟩ e
    obtain ⟨i,rfl⟩ := nofork v k
    obtain ⟨j,rfl⟩ := nofork u w
    rw [size_line,size_line] at e
    exact line_iff.mpr (by omega)

def Thin (a d : Color) (x : RT) := x = leaf a ∨ ∃ t, x = up a t ∧ Mono d t

theorem Thin.tip (m : Thin a d t) : Tip a d t := by
  rcases m with rfl|⟨x,rfl,p⟩
  · exact ⟨[],rfl,by simp [All]⟩
  · exact ⟨[x],rfl,by simp [All,p]⟩

theorem up_sz (a t) : sz (up a t) = sz t+1 := by simp [up,sz,forestSize]
theorem thin_cut (m : Thin a d t) (p : sz t ≤ 4) :
    Chain (fun x => Thin a d x ∧ ¬ Emb t x) := by
  rcases m with rfl|⟨t,rfl,h⟩
  · rintro x ⟨v,k⟩
    obtain ⟨_,rfl,_⟩ := v.tip
    exact (k (leaf_node _ _)).elim
  · rw [up_sz] at p
    rintro x ⟨v,k⟩ y ⟨u,w⟩ e
    rcases v with rfl|⟨x,rfl,q⟩
    · obtain ⟨_,rfl,_⟩ := u.tip
      exact leaf_node _ _
    rcases u with rfl|⟨y,rfl,r⟩
    · change sz (up a x) ≤ 1 at e
      rw [up_sz] at e; have := sz_pos x; omega
    rw [up_sz,up_sz] at e
    exact up_iff.mpr (mono_cut h (by omega) _ ⟨q,fun s => k (up_iff.mpr s)⟩
      _ ⟨r,fun s => w (up_iff.mpr s)⟩ (by omega))

theorem thin_small (p : Thin a d x) (q : Thin a d y) (s : sz x ≤ 3) (e : sz x ≤ sz y) :
    Emb x y := by
  rcases p with rfl|⟨x,rfl,h⟩
  · obtain ⟨_,rfl,_⟩ := q.tip
    exact leaf_node _ _
  rw [up_sz] at e s
  rcases q with rfl|⟨y,rfl,r⟩
  · change sz x + 1 ≤ 1 at e
    have := sz_pos x; omega
  rw [up_sz] at e
  exact up_iff.mpr (tip_compare h.tip_form r.tip_form (by omega) (by omega))

end Phi

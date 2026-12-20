import Phi.Prefix
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c a : Color} {M t x y v : RT} {A : RT → Prop} {l k m : List RT}

def Crumbs (a : Color) := All (· = leaf a)
def Spare (a : Color) (k : List RT) := k = [] ∨ Crumbs a k
theorem crumbs_rate (a i) : Rated Forest (Crumbs a) (S i) (1+1) := (one_rate (leaf a) _).bag

def Late (c a : Color) (M : RT) (A : RT → Prop) (t : RT) :=
  Stage c M A t ∧ ¬ Emb (Deck c M [leaf a,leaf a]) t

variable (h : Board c a M A)
include h

theorem split_ones (e : All (Piece A M) l) (p : ¬ Matches Emb [leaf a,leaf a] l) :
    All (Mono c) l ∨
    ∃ y k, l.Perm (y::k) ∧ Piece A M y ∧ Emb (leaf a) y ∧ All (Mono c) k := by
  by_cases b : ∃ y ∈ l, Emb (leaf a) y
  · obtain ⟨y,m,u⟩ := b
    obtain ⟨k,q⟩ := pop m
    refine .inr ⟨y,k,q,e _ m,u,?_⟩
    intro t v
    apply h.colored t (e _ (q.symm.subset (List.mem_cons_of_mem _ v)))
    intro f
    obtain ⟨l',pi⟩ := pop v
    exact p ((Matches.cons u (.cons f (.nil _))).whole (perm_matches (q.trans (pi.cons y)).symm))
  · exact .inl (fun y m => h.colored y (e _ m) (fun p => b ⟨_,m,p⟩))

theorem split_mixed (p : Late c a M A t) :
    Quiet c a M t ∨ A t ∨
      ∃ l y k, t = Deck c M l ∧ l.Perm (y::k) ∧ A y ∧
        Emb (leaf a) y ∧ Emb (leaf c) y ∧ All (Mono c) k := by
  rcases p with ⟨m|e|⟨l,rfl,r⟩,bad⟩
  · exact .inr (.inl m)
  · exact .inl (.inl e)
  rcases split_ones h r (fun e => bad (deck_into _ _ e)) with u|⟨y,k,f,s,ay,v⟩
  · exact .inl (.inr (.inl ⟨_,l,rfl,.refl _,u⟩))
  by_cases e : Emb (leaf c) y
  · rcases s with p|p
    · exact .inr (.inr ⟨_,_,_,rfl,f,p,ay,e,v⟩)
    subst y
    exact .inl (.inr (.inr (.inl ⟨_,_,rfl,f.cons _,v⟩)))
  have q := h.white _ s e
  subst y
  exact .inl (.inr (.inr (.inr ⟨_,_,rfl,f.cons _,v⟩)))

theorem seventh_pair (p : A v) (z : sz v ≤ 8) (eq : l.Perm [v,leaf c]) :
    Ends (Tree.cut (Stage c M A) (Deck c M l)) 8 := by
  have low := ((one_rate M 3).sum (reject_rate c M h.high p z)).sum
    ((crumbs_rate a 3).fixed c [M,M])
  intro ls r ok
  refine end_rows (c := c) low ((crumbs_rate a 0).extra M) h.high r ?_
    (by decide) (by decide) (by have := scale_pos; omega)
  intro t m
  obtain ⟨(q|e|⟨k,rfl,g⟩),n⟩ := ok _ m
  · exact .inr (ordinary _ q)
  · exact .inl (.inl (.inl e))
  by_cases b : ∃ y ∈ k, Emb v y
  · obtain ⟨y,m',u⟩ := b
    obtain ⟨s,f⟩ := pop m'
    have w : Crumbs a s := by
      intro x q
      apply h.white _ (g _ (f.symm.subset (List.mem_cons_of_mem _ q)))
      intro e
      exact n ((deck_into _ _ (perm_matches eq)).trans
        (pair_in_deck f u q e))
    rcases g _ m' with e|e
    · exact .inr (deck_row _ _ e f w)
    subst y
    exact .inl (.inr ⟨_,_,rfl,f.cons _,w⟩)
  · exact .inl (.inl (.inr ⟨_,k,rfl,.refl _,reject g (fun _ m e => b ⟨_,m,e⟩)⟩))
where
  pair_in_deck {x y s k} (f : List.Perm k (y::s)) (u : Emb v y) (q : x ∈ s)
      (e : Emb (leaf c) x) : Emb (Deck c M [v,leaf c]) (Deck c M k) := by
    obtain ⟨_,p⟩ := pop q
    exact deck_pair _ _ f u ((Matches.cons e (.nil _)).whole (perm_matches p.symm))

theorem pure_v (e : All (Piece A M) l) (p : ¬ Matches Emb [leaf a,leaf a] l)
    (ne : l ≠ []) : ∃ v k, l.Perm (v::k) ∧ Piece A M v ∧ All (Mono c) k := by
  rcases split_ones h e p with u|⟨y,k,f,s,_,m⟩
  · cases l with
    | nil => contradiction
    | cons t l => exact ⟨_,_,.refl _,e _ List.mem_cons_self,(all_cons u).2⟩
  exact ⟨_,_,f,s,m⟩

omit h in
theorem last_shapes (p : All (Mono c) k) (e : forestSize k ≤ 2) :
    k = [] ∨ k = [leaf c] ∨ k = [up c (leaf c)] ∨ k = [leaf c,leaf c] :=
  node_three (a := c) p (by rw [sz]; omega)

omit h in
theorem fail_forest (q : All (Mono c) k) (p : All (Mono c) m)
    (e : forestSize k ≤ 2) (u : k ≠ [leaf c,leaf c]) (f : ¬ Matches Emb k m) :
    Crumbs c m := by
  rcases last_shapes q e with rfl|rfl|rfl|rfl
  · exact (f (.nil _)).elim
  · intro t v
    obtain ⟨_,b⟩ := pop v
    exact (f ((Matches.cons (p _ v).tip (.nil _)).whole (perm_matches b.symm))).elim
  · intro t v
    apply small_mono (p _ v)
    apply Nat.le_of_not_gt
    intro g
    obtain ⟨_,b⟩ := pop v
    exact f ((Matches.cons ((p _ v).edge g) (.nil _)).whole (perm_matches b.symm))
  · exact (u rfl).elim

omit h in
theorem fail_two (p : All (Mono c) m) (f : ¬ Matches Emb [leaf c,leaf c] m) :
    Either (Mono c) m := by
  match m with
  | [] => exact .inl rfl
  | [x] => exact .inr ⟨_,rfl,p _ List.mem_cons_self⟩
  | x::y::l => exact (f (.cons (p _ List.mem_cons_self).tip
      (.cons ((all_cons p).2 _ List.mem_cons_self).tip (.nil _)))).elim

private theorem last_triple (r : Run sz Emb 9 l)
    (ok : All (Full c M (Quiet c a M) A (Mono c)) l)
    (alt : v = leaf c ∨ v = leaf a)
    (avoid : ∀ t ∈ l, ¬ Emb (Deck c M [v,leaf c,leaf c]) t) : Done 9 l := by
  rcases alt with rfl|rfl
  · have low := (quiet_rate c a M).sub (Q := Capped c a M (triple c)) (fun _ p => p.quiet)
    refine end_full (c := c) (M := M) low h.high (mono_rate c)
      r ?_ (by decide) (by decide) (by have := scale_pos; omega)
      (fun q e => capped_length q e (triple_mono c) (by change 3 ≤ 5; decide)
        (by decide) (by decide))
    intro t mt
    rcases ok _ mt with p|p
    · left
      have bad := avoid _ mt
      rcases p with p|⟨_,_,rfl,f,u⟩|⟨_,_,rfl,f,u⟩|⟨_,_,rfl,f,u⟩
      · exact .inl p
      · exact .inr (.inl ⟨_,_,rfl,f,u,fun q => bad ((deck_into _ _ q).trans (perm_emb _ f.symm))⟩)
      · exact .inr (.inr (.inl ⟨_,_,rfl,f,u,fun q => bad
          ((deck_into _ _ (Matches.skip M q)).trans (perm_emb _ f.symm))⟩))
      · exact .inr (.inr (.inr ⟨_,_,rfl,f,u,fun q => bad
          ((deck_into _ _ (Matches.skip (leaf a) q)).trans (perm_emb _ f.symm))⟩))
    · exact .inr p
  · have low := (quiet_rate c a M).sub (Q := Waiting c M) (fun _ p => p.quiet a)
    refine end_full (c := c) (M := M) low h.high (mono_rate c)
      r ?_ (by decide) (by decide) (by have := scale_pos; omega)
      (fun q e => waiting_length q e h.four)
    intro t mt
    have bad := avoid _ mt
    rcases ok _ mt with p|p
    · rcases p with p|p|⟨_,w,rfl,f,u⟩|⟨_,w,rfl,f,u⟩
      · exact .inl (.inl p)
      · exact .inl (.inr (.inl p))
      · have no : ¬ Matches Emb [leaf c,leaf c] w := fun q =>
          bad ((deck_into _ _ (q.cons h.marked)).trans (perm_emb _ f.symm))
        have miss : ¬ Matches Emb (triple c) w := fun q =>
          no ((Matches.skip (leaf c) (Matches.refl Emb.refl _)).whole q)
        exact .inl (.inr (.inr ⟨_,_,rfl,f,u,miss⟩))
      · have no : ¬ Matches Emb [leaf c,leaf c] w := fun q =>
          bad ((deck_into _ _ (q.cons (.refl _))).trans (perm_emb _ f.symm))
        exact .inr ⟨_,_,h.singleton,.inr ⟨_,rfl,fail_two u no⟩,
          .inr ⟨by simp,_,rfl,f.trans (List.Perm.swap _ _ _)⟩⟩
    · exact .inr p

theorem eighth_deck (g : All (Piece A M) l) (n : ¬ Emb (Deck c M [leaf a,leaf a]) (Deck c M l))
    (cost : sz (Deck c M l) ≤ 8) : Ends (Tree.cut (Late c a M A) (Deck c M l)) 9 := by
  by_cases ne : l = []
  · subst l
    exact (stop_empty (c := c) (M := M) h.high (by decide : 1 ≤ 9) (by decide)).sub
      (fun _ m => ⟨m.1.1,m.2⟩)
  obtain ⟨v,k,p,m,q⟩ := pure_v h g (fun t => n (deck_into _ _ t)) ne
  rw [deck_cost,h.four,perm_cost p,forestSize] at cost
  have small : sz v ≤ 3 := by omega
  have pv := m.resolve_right (by intro e; rw [e,h.four] at small; omega)
  have key {y s w} (e : List.Perm s (y::w)) (f : Emb v y)
      (bad : ¬ Emb (Deck c M l) (Deck c M s)) : ¬ Matches Emb k w :=
    fun r => bad ((deck_into _ _ (perm_matches p)).trans (deck_pair _ _ e f r))
  have len : forestSize k ≤ 2 := by have := sz_pos v; omega
  by_cases b : k = [leaf c,leaf c]
  · subst k
    have u : sz v ≤ 1 := by change 4+(sz v+2)+1 ≤ 8 at cost; omega
    intro ls r ok
    have alt : v = leaf c ∨ v = leaf a := by
      rw [small_leaf u]
      exact (h.alt v m).imp (congrArg leaf) (congrArg leaf)
    refine last_triple h r ?_ alt (fun t mt e => (ok _ mt).2
      ((deck_into _ _ (perm_matches p)).trans e))
    intro t mt
    obtain ⟨pt,bad⟩ := ok _ mt
    rcases split_mixed h pt with s|s|⟨l',y,k',rfl,e,f,ay,cy,m'⟩
    · exact .inl s
    · exact .inr (ordinary _ s)
    have s : Emb v y := by
      rw [small_leaf u]
      rcases h.alt v m with d|d
      · rw [d]; exact cy
      · rw [d]; exact ay
    exact .inr (deck_row _ _ f e (fail_two m' (key e s bad)))
  · have mono : Rated Tree (Mono c) B 2 := ⟨_,mono_rate c,high_lt (by decide)⟩
    have low := ((quiet_rate c a M).up (lt_trans E_small (high_lt (show 1 < 3 by decide)))).sum
      ((avoid_rate h.high pv (by omega)).rows (mono.bag.extra M) c)
    intro ls r ok
    refine end_rows (c := c) low ((crumbs_rate c 0).extra M) h.high r ?_
      (by decide) (by decide) (by have := scale_pos; omega)
    intro t mt
    obtain ⟨pt,bad⟩ := ok _ mt
    rcases split_mixed h pt with s|s|⟨l',y,k',rfl,e,f,_,_,m'⟩
    · exact .inl (.inl s)
    · exact .inr (ordinary _ s)
    by_cases yes : Emb v y
    · exact .inr (deck_row _ _ f e (fail_forest q m' len b (key e yes bad)))
    · exact .inl (.inr (deck_row _ _ (show Tree.cut A v y from ⟨f,yes⟩) e m'))

theorem eighth : Ends (Late c a M A) 8 := by
  apply Ends.step (by decide)
  rintro t ⟨q,bad⟩ cost
  have sub (x) (m : Tree.cut (Late c a M A) t x) : Tree.cut (Stage c M A) t x := ⟨m.1.1,m.2⟩
  rcases q with p|rfl|⟨l,rfl,g⟩
  · exact (stop_plain h.high p cost (by decide : 1 ≤ 9) (by decide)).sub sub
  · exact (stop_mark h.high (by decide : 1 ≤ 9) (by decide)).sub sub
  · exact eighth_deck h g bad cost

theorem seventh_deck (g : All (Piece A M) l) (cost : sz (Deck c M l) ≤ 7) :
    Ends (Tree.cut (Stage c M A) (Deck c M l)) 8 := by
  rw [deck_cost,h.four] at cost
  have valid (t) (m : t ∈ l) : A t ∧ sz t ≤ 8 := by
    have lt := child_lt (x := t) (y := node c l) m
    rw [sz] at lt
    exact ⟨(g _ m).resolve_right (by intro e; rw [e,h.four] at lt; omega),by omega⟩
  have le := length_le_size l
  match l with
  | [] => exact stop_empty h.high (by decide) (by decide)
  | [v] =>
    have q := valid v List.mem_cons_self
    exact stop_reject h.high q.1 q.2 (by decide) (by decide)
      (fun _ _ b _ m f => b (deck_in _ _ m f))
  | [x,y] =>
    have px := valid x List.mem_cons_self
    have py := valid y (by simp)
    simp only [forestSize] at cost
    have := sz_pos x; have := sz_pos y
    have f := small_leaf (t := x) (by omega)
    have w := small_leaf (t := y) (by omega)
    rcases h.alt x (.inl px.1) with u|u
    · rw [u] at f
      exact seventh_pair h py.1 py.2 (by rw [f]; exact List.Perm.swap _ _ _)
    rcases h.alt y (.inl py.1) with v|v
    · rw [v] at w
      exact seventh_pair h px.1 px.2 (by rw [w])
    rw [u] at f; rw [v] at w
    rw [f,w]
    exact eighth h
  | _::_::_::_ => simp only [List.length_cons] at le; omega

theorem seventh : Ends (Stage c M A) 7 := by
  apply Ends.step (by decide)
  rintro t (p|e|⟨l,rfl,g⟩) cost
  · exact stop_plain h.high p (by omega) (by decide) (by decide)
  · subst t
    exact stop_mark h.high (by decide) (by decide)
  · exact seventh_deck h g cost

end Phi

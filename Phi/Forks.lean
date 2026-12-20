import Phi.Branches

/-! Residual classes of one-colour trees. A star with three leaves
forces binary branching. Banning two nontrivial arms as well leaves
a spine of unary nodes and forks with a leaf on one side. -/
namespace Phi.Finite
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c : Color} {x y t u : RT} {l k : List RT} {P : RT → Prop} {n d : Nat}

def star3 (c : Color) := node c [leaf c,leaf c,leaf c]
def both (c : Color) := node c [up c (leaf c),up c (leaf c)]
def Bin (c : Color) (t : RT) := Mono c t ∧ ¬ Emb (star3 c) t
def CombOnly (c : Color) (t : RT) := Bin c t ∧ ¬ Emb (both c) t
def Cut (P : RT → Prop) (x y : RT) := P y ∧ ¬ Emb x y
def Cut2 (c : Color) (x y : RT) := Cut (Bin c) x y

theorem Bin.down (h : Bin c t) (p : Emb y t) : Bin c y :=
  ⟨mono_closed _ _ h.1 y p,fun e => h.2 (e.trans p)⟩
theorem CombOnly.down (h : CombOnly c t) (p : Emb y t) : CombOnly c y :=
  ⟨h.1.down p,fun e => h.2 (e.trans p)⟩

theorem Bin.view (h : Bin c t) : ∃ l, t = node c l ∧ l.length ≤ 2 ∧ All (Bin c) l := by
  obtain ⟨l,rfl,p⟩ := h.1.tip_form
  refine ⟨_,rfl,?_,fun _ m => h.down (below m)⟩
  match l with
  | [] | [_] | [_,_] => simp
  | a::b::u::l =>
    obtain ⟨a',r⟩ := all_cons p
    obtain ⟨b',s⟩ := all_cons r
    exact (h.2 (root_emb (.cons a'.tip (.cons b'.tip (.cons (all_cons s).1.tip (.nil _)))))).elim

theorem Bin.split (h : Bin c t) :
    t = leaf c ∨ (∃ v, t = up c v) ∨ ∃ a b, t = node c [a,b] := by
  obtain ⟨l,rfl,s,_⟩ := h.view
  match l with
  | [] => exact .inl rfl
  | [a] => exact .inr (.inl ⟨_,rfl⟩)
  | [a,b] => exact .inr (.inr ⟨_,_,rfl⟩)
  | _::_::_::_ => simp at s

theorem CombOnly.view (h : CombOnly c t) : t = leaf c ∨
    (∃ v, t = up c v ∧ CombOnly c v) ∨
    ∃ v, CombOnly c v ∧ ∃ l, t = node c l ∧ l.Perm [leaf c,v] := by
  rcases h.1.split with eq|⟨v,rfl⟩|⟨a,b,rfl⟩
  · exact .inl eq
  · exact .inr (.inl ⟨_,rfl,h.down (sub_up _ _)⟩)
  have p : CombOnly c a := h.down (below (by simp))
  have q : CombOnly c b := h.down (below (by simp))
  by_cases i : 1 < sz a
  · by_cases j : 1 < sz b
    · exact (h.2 (root_emb (.cons (p.1.1.edge i) (.cons (q.1.1.edge j) (.nil _))))).elim
    exact .inr (.inr ⟨_,p,_,rfl,by rw [small_mono q.1.1 (by omega)]; exact List.Perm.swap _ _ _⟩)
  exact .inr (.inr ⟨_,q,_,rfl,by rw [small_mono p.1.1 (by omega)]⟩)

def Side (c : Color) (P : RT → Prop) (t : RT) :=
  ∃ v, P v ∧ ∃ l, t = node c l ∧ l.Perm [leaf c,v]

theorem side (h : Cover Tree d n P) (c) : Cover Tree d n (Side c P) := by
  apply h.pull (fun t v => ∃ l, t = node c l ∧ l.Perm [leaf c,v])
  · rintro _ ⟨v,p,l,rfl,a⟩
    refine ⟨_,p,⟨_,rfl,a⟩,?_⟩
    change sz v ≤ sz _
    rw [sz,perm_cost a,forestSize,forestSize]; omega
  · rintro _ _ _ _ ⟨l,rfl,a⟩ ⟨m,rfl,b⟩ e
    exact (perm_emb _ a).trans ((fork_mono e).trans (perm_emb _ b.symm))

theorem unary (h : Cover Tree d n P) (c) : Cover Tree d n (fun t => ∃ x, P x ∧ t = up c x) := by
  apply h.pull (fun t x => t = up c x)
  · rintro _ ⟨v,p,rfl⟩
    exact ⟨_,p,rfl,Nat.le_of_lt (child_lt (y := up c v) List.mem_cons_self)⟩
  · rintro _ _ _ _ rfl rfl e; exact up_iff.mpr e

theorem singleton (t : RT) (d) : Box Tree d (· = t) :=
  (unit_box Tree (· = t) (by rintro _ rfl _ rfl; exact Emb.refl _)).lift (Nat.zero_le _)

theorem line_box (c) : Box Tree 1 (Line c) := by
  apply chain_box
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ s
  change sz _ ≤ sz _ at s
  rw [size_line,size_line] at s
  exact line_iff.mpr (by omega)

theorem avoid_side (h : Cut (CombOnly c) (fork c x) y) :
    Line c y ∨ Stem c (Side c (Cut (CombOnly c) x)) y := by
  induction y using (measure sz).wf.induction with
  | h t ih =>
    rcases h.1.view with rfl|⟨v,rfl,g⟩|⟨v,p,l,rfl,e⟩
    · exact .inl ⟨0,rfl⟩
    · rcases ih v (child_lt (y := up c v) List.mem_cons_self)
        ⟨g,fun a => h.2 (a.trans (sub_up _ _))⟩ with ⟨i,rfl⟩|⟨i,t,k,rfl⟩
      · exact .inl ⟨i+1,rfl⟩
      · exact .inr ⟨i+1,_,k,rfl⟩
    · exact .inr ⟨0,_,⟨v,⟨p,fun a => h.2 ((fork_mono a).trans (perm_emb _ e.symm))⟩,
        l,rfl,e⟩,rfl⟩

/-- A forbidden spine of size at most six gives at most fifteen classes.
The two possible orientations of a fork use a single class. -/
theorem comb_cover (h : CombOnly c x) :
    Cover Tree (sz x / 2) (2^(sz x-3+1)-1) (Cut (CombOnly c) x) := by
  induction x using (measure sz).wf.induction with
  | h x ih =>
    by_cases small : sz x ≤ 3
    · by_cases one : sz x ≤ 1
      · exact ((singleton (leaf c) _).one.up (Nat.le_refl _) (by
          rw [show sz x-3 = 0 by omega]; decide)).sub (fun y p =>
          (p.2 (by rw [small_mono h.1.1 one]; exact p.1.1.1.tip)).elim)
      have u := (chain_box Tree _ (mono_cut h.1.1 small)).one
      exact (u.up (by omega) (by rw [show sz x-3 = 0 by omega]; decide)).sub
        (fun _ p => ⟨p.1.1.1,p.2⟩)
    rcases h.view with rfl|⟨v,rfl,g⟩|⟨v,g,l,rfl,e⟩
    · exact (small (by change 1 ≤ 3; decide)).elim
    · have a := ih v (child_lt (y := up c v) List.mem_cons_self) g
      have b := ((singleton (leaf c) (sz v/2)).one.join (unary a c)).join (side a c)
      rw [up_sz]
      apply (b.up (by omega) (by
        rw [show sz v+1-3+1 = (sz v-3+1)+1 by rw [up_sz] at small; omega,Nat.pow_succ]
        have := Nat.two_pow_pos (sz v-3+1); omega)).sub
      intro y k
      rcases k.1.view with rfl|⟨z,rfl,p⟩|⟨z,p,m,rfl,f⟩
      · exact .inl (.inl rfl)
      · exact .inl (.inr ⟨_,⟨p,fun q => k.2 (up_iff.mpr q)⟩,rfl⟩)
      · exact .inr ⟨_,⟨p,fun q => k.2 ((root_emb
          (Matches.skip (leaf c) (.cons q (.nil _)))).trans (perm_emb _ f.symm))⟩,_,rfl,f⟩
    · have s : sz (node c l) = sz v+2 := by
        rw [sz,perm_cost e,forestSize,forestSize,forestSize,show sz (leaf c) = 1 by rfl]; omega
      have a := ih v (by change sz v < _; omega) g
      have z := (side a c).stem c
      have b := ((line_box c).one.up (Nat.le_add_right _ (sz v/2)) (Nat.le_refl _)).join z
      rw [s] at small ⊢
      apply (b.up (by omega) (by
        have r : 2^(sz v-3+1+1) ≤ 2^(sz v+2-3+1) := pow2 (by omega)
        rw [Nat.pow_succ] at r
        have := Nat.two_pow_pos (sz v-3+1); omega)).sub
      intro y p
      exact avoid_side ⟨p.1,fun k => p.2 ((perm_emb _ e).trans k)⟩

/-- After deleting initial unary vertices, a tree avoiding the fork
with long side x has no child above x. -/
theorem stop_at_branch (h : Cut (Mono c) (fork c x) t)
    (p : Mono c x) (b : sz x ≤ 2) :
    Stem c (TipCut c c (up c (up c (leaf c)))) t := by
  induction t using (measure sz).wf.induction with
  | h t ih =>
    obtain ⟨l,rfl,m⟩ := h.1.tip_form
    by_cases one : l.length = 1
    · obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨i,u,k,rfl⟩ := ih y (child_lt (y := up c y) List.mem_cons_self)
        ⟨m y List.mem_cons_self,fun a => h.2 (a.trans (sub_up _ _))⟩
      exact ⟨i+1,_,k,rfl⟩
    have low (y) (e : y ∈ l) : sz y ≤ 1 := by
      apply Nat.le_of_not_gt
      intro large
      obtain ⟨w,j⟩ := pop e
      have a := tip_compare p.tip_form (m _ e).tip_form b (by omega)
      have s := j.length_eq
      rw [List.length_cons] at s
      exact h.2 (root_emb (spare_slot m (by change 1 < _; omega)
        ((Matches.cons a (.nil w)).whole (perm_matches j.symm))))
    refine ⟨0,_,⟨⟨l,rfl,m⟩,?_⟩,rfl⟩
    intro e
    rcases Emb.node_iff.mp e with ⟨y,k,f⟩|⟨_,f,_,u⟩
    · exact (by decide : ¬ 3 ≤ 1) (Nat.le_trans f.size_le (low _ k))
    · exact (by decide : ¬ 2 ≤ 1)
        (Nat.le_trans (u 0).size_le (low _ (List.get_mem _ _)))

theorem stop_binary (h : Cut (Bin c) (fork c x) t) :
    Stem c (Branch c (Cut (Mono c) x)) t := by
  induction t using (measure sz).wf.induction with
  | h t ih =>
    obtain ⟨l,rfl,s,m⟩ := h.1.view
    by_cases one : l.length = 1
    · obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨i,u,k,rfl⟩ := ih y (child_lt (y := up c y) List.mem_cons_self)
        ⟨m y List.mem_cons_self,fun a => h.2 (a.trans (sub_up _ _))⟩
      exact ⟨i+1,_,k,rfl⟩
    refine ⟨0,_,⟨l,rfl,s,?_⟩,rfl⟩
    intro y e
    refine ⟨(m _ e).1,?_⟩
    intro a
    obtain ⟨w,j⟩ := pop e
    have k := j.length_eq
    rw [List.length_cons] at k
    exact h.2 (root_emb (spare_slot (fun t p => (m _ p).1) (by change 1 < _; omega)
      ((Matches.cons a (.nil w)).whole (perm_matches j.symm))))

theorem up_avoid {R : RT → Prop} (h : Cut (Bin c) (up c x) t)
    (f : ∀ y, Bin c y → R y) : Branch c (Cut R x) t := by
  obtain ⟨l,rfl,s,m⟩ := h.1.view
  refine ⟨_,rfl,s,?_⟩
  intro y e
  obtain ⟨w,j⟩ := pop e
  exact ⟨f _ (m _ e),fun a => h.2 (root_emb ((Matches.cons a (.nil w)).whole
    (perm_matches j.symm)))⟩

theorem side_form {a b : RT} (p : Mono c a) (q : Mono c b) {j}
    (s : sz a + sz b ≤ j+1) (le : sz a ≤ 1 ∨ sz b ≤ 1) :
    ∃ v, Mono c v ∧ sz v ≤ j ∧ Emb (node c [a,b]) (fork c v) := by
  have := sz_pos a; have := sz_pos b
  rcases le with l|l
  · exact ⟨b,q,by omega,by rw [small_mono p l]; exact Emb.refl _⟩
  · exact ⟨a,p,by omega,by rw [small_mono q l]; exact perm_emb _ (List.Perm.swap _ _ _)⟩

theorem bin_four (p : Bin c x) (s : sz x ≤ 4) : Box Tree 2 (Cut (Bin c) x) := by
  rcases p.split with rfl|⟨u,rfl⟩|⟨a,b,rfl⟩
  · exact (unit_box Tree _ (fun _ h => (h.2 h.1.1.tip).elim)).lift (by decide)
  · have q := p.down (sub_up _ _)
    rw [up_sz] at s
    have h := (chain_box Tree _ (mono_cut q.1 (by omega))).binary (by decide) c
    exact h.pull Eq (fun t k => ⟨_,up_avoid k (fun _ z => z.1),rfl,Nat.le_refl _⟩)
      (by rintro _ _ _ _ rfl rfl; exact id)
  · have u := p.down (y := a) (below (by simp))
    have v := p.down (y := b) (below (by simp))
    simp only [sz,forestSize] at s
    obtain ⟨x,m,z,g⟩ := side_form u.1 v.1 (j := 2) (by omega) (by omega)
    have h := stems (chain_box Tree _ (star_chain c c)) c
    exact h.pull Eq (fun t k => ⟨_,stop_at_branch ⟨k.1.1,fun e => k.2 (g.trans e)⟩ m z,
      rfl,Nat.le_refl _⟩) (by rintro _ _ _ _ rfl rfl; exact id)

end Phi.Finite

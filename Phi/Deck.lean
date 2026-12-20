import Phi.Marker
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {a c : Color} {M t y v : RT} {A P : RT → Prop} {l k m : List RT}
  {i j w : Nat} {r : T} {D : List RT → Prop}

def FixedRoot (c : Color) (k : List RT) (D : List RT → Prop) (t : RT) :=
  ∃ l m, t = node c l ∧ l.Perm (k++m) ∧ D m

theorem Rated.fixed (p : Rated Forest D r w) (c k) :
    Rated Tree (FixedRoot c k D) r w := by
  refine p.pull (fun t m => ∃ l, t = node c l ∧ l.Perm (k++m)) ?_ ?_
  · rintro t ⟨l,m,rfl,e,q⟩
    refine ⟨_,q,⟨_,rfl,e⟩,?_⟩
    change forestSize m ≤ sz _
    rw [sz,perm_forest e]; omega
  · rintro _ _ _ _ ⟨l,rfl,e⟩ ⟨m,rfl,f⟩ u
    exact (perm_emb _ e).trans ((root_emb ((Matches.refl Emb.refl k).append u)).trans
      (perm_emb _ f.symm))

theorem one_rate (t : RT) (i) : Rated Tree (· = t) (S i) 1 :=
  trivial_rank (by rintro _ rfl _ rfl; exact Emb.refl _) _

theorem avoid_rate (h : Rate Tree A B 11) (p : A v) (z : sz v ≤ 8) :
    Rated Tree (Tree.cut A v) B scale := by
  obtain ⟨b,w,k,c,q⟩ := h.cut p
  exact ⟨_,q.weaken (Nat.le_trans c (Nat.le_trans
    (overhead_mono (show 11+Tree.cost v ≤ 20 by change 11+sz v ≤ 20; omega))
    (Nat.le_add_right _ _))),k⟩

theorem deck_cost (c M l) : sz (Deck c M l) = sz M + forestSize l + 1 := by
  rw [Deck,sz,forestSize]

theorem deck_into (c M) (p : Matches Emb l k) : Emb (Deck c M l) (Deck c M k) :=
  root_emb (p.cons (.refl _))

theorem deck_in (c M) (m : t ∈ l) (h : Emb v t) :
    Emb (Deck c M [v]) (Deck c M l) := by
  obtain ⟨_,p⟩ := pop m
  exact deck_into _ _ ((Matches.cons h (.nil _)).whole (perm_matches p.symm))

theorem deck_pair (c M) (p : l.Perm (t::k)) (e : Emb y t) (u : Matches Emb m k) :
    Emb (Deck c M (y::m)) (Deck c M l) :=
  deck_into _ _ ((u.cons e).whole (perm_matches p.symm))

theorem deck_row (c M) (h : A t) (p : l.Perm (t::k)) (u : D k) :
    Rows c A (Extra M D) (Deck c M l) :=
  ⟨_,_,h,.inr ⟨_,rfl,u⟩,.inr ⟨by simp,_,rfl,(p.cons M).trans (List.Perm.swap _ _ _)⟩⟩

theorem stop_mark (h : Rate Tree A B 11) (p : 1 ≤ i) (e : i ≤ 10) :
    Ends (Tree.cut (Stage c M A) M) i := by
  intro l r ok
  apply high_end h r _ p e
  intro t m
  obtain ⟨(q|rfl|⟨k,rfl,_⟩),n⟩ := ok _ m
  · exact q
  · exact (n (.refl _)).elim
  · exact (n (below List.mem_cons_self)).elim

theorem stop_empty (h : Rate Tree A B 11) (p : 1 ≤ i) (e : i ≤ 10) :
    Ends (Tree.cut (Stage c M A) (Deck c M [])) i := by
  refine (low_high (one_rate M 3) (by decide) h p e).sub ?_
  rintro t ⟨(q|rfl|⟨k,rfl,_⟩),n⟩
  · exact .inr q
  · exact .inl rfl
  · exact (n (deck_into _ _ (.nil _))).elim

def Reject (A : RT → Prop) (M v : RT) := All (Piece (Tree.cut A v) M)

theorem reject_rate (c M) (h : Rate Tree A B 11) (m : A v) (z : sz v ≤ 8) :
    Rated Tree (FixedRoot c [M] (Reject A M v)) B (1+scale+1+1) :=
  (((avoid_rate h m z).sum (one_rate M 3)).bag).fixed c [M]

theorem reject (h : All (Piece A M) l) (p : ∀ t ∈ l, ¬ Emb v t) : Reject A M v l :=
  fun t m => (h t m).imp_left (fun u => ⟨u,p _ m⟩)

theorem stop_reject (h : Rate Tree A B 11) (m : A v) (z : sz v ≤ 8)
    (p : 1 ≤ i) (e : i ≤ 10)
    (bad : ∀ l, All (Piece A M) l → ¬ Emb t (Deck c M l) → ∀ x ∈ l, ¬ Emb v x) :
    Ends (Tree.cut (Stage c M A) t) i := by
  intro l r ok
  refine end_rows (c := c) ((one_rate M 3).sum (reject_rate c M h m z))
    (nil_rate 0) h r ?_ p e (by have := scale_pos; omega)
  intro x mx
  obtain ⟨(q|q|⟨k,rfl,g⟩),n⟩ := ok x mx
  · exact .inr ⟨x,[],q,rfl,.inl ⟨rfl,rfl⟩⟩
  · exact .inl (.inl q)
  exact .inl (.inr ⟨_,k,rfl,.refl _,reject g (bad _ g n)⟩)

theorem stop_plain (h : Rate Tree A B 11) (m : A v) (z : sz v ≤ 8)
    (p : 1 ≤ i) (e : i ≤ 10) :
    Ends (Tree.cut (Stage c M A) v) i :=
  stop_reject h m z p e (fun _ _ u _ f k => u (Emb.down (List.mem_cons_of_mem _ f) k))

structure Board (c a : Color) (M : RT) (A : RT → Prop) : Prop where
  high : Rate Tree A B 11
  four : sz M = 4
  alt : ∀ t, Piece A M t → color t = c ∨ color t = a
  apart : a ≠ c
  marked : Emb (leaf a) M
  singleton : A (leaf a)
  colored : ∀ t, Piece A M t → ¬ Emb (leaf a) t → Mono c t
  white : ∀ t, Piece A M t → ¬ Emb (leaf c) t → t = leaf a

theorem Marker.board (h : Marker c a P M) : Board c a M (Tree.cut P M) := by
  have k (t) (q : Piece (Tree.cut P M) M t) : P t := by
    rcases q with q|rfl
    · exact q.1
    · exact h.term.1
  have mark := h.tips a (.inl rfl)
  refine ⟨h.rate,h.size,fun _ m => h.scene.alt (k _ m),h.scene.ne,mark,
    ⟨h.scene.cl _ h.term.1 _ mark,?_⟩,?_,?_⟩
  · intro e
    have p := e.size_le
    rw [h.size] at p
    exact (by decide : ¬ 4 ≤ 1) p
  · intro t p e y m
    exact (h.scene.alt (h.scene.cl _ (k _ p) _ m)).resolve_right
      (fun x => e ((root_leaf x).trans m))
  · intro t p e
    have q : Terminals c P t := ⟨k _ p,fun u => e (root_leaf u)⟩
    have v := Nat.le_of_not_gt (fun s => e (tip_color (h.scene.tip _ q) s))
    rw [small_leaf v,h.scene.root q]

end Phi

import Phi.Scene
namespace Phi
open Tree3 RT Comb Binary Position Classical

variable {a c d : Color} {x y t M : RT} {l k : List RT} {i j : Nat} {P Q : RT → Prop}

structure EqualTree (x y : RT) : Prop where
  to : Emb x y
  back : Emb y x

theorem EqualTree.id (x) : EqualTree x x := ⟨.refl _,.refl _⟩
theorem EqualTree.size (p : EqualTree x y) : sz x = sz y := Nat.le_antisymm p.to.size_le p.back.size_le
theorem EqualTree.link (p : EqualTree x y) (g : EqualTree y t) : EqualTree x t :=
  ⟨p.to.trans g.to,g.back.trans p.back⟩
theorem EqualTree.perm (p : l.Perm k) (c) : EqualTree (node c l) (node c k) :=
  ⟨perm_emb _ p,perm_emb _ p.symm⟩

theorem recode (r : Run sz Emb i l)
    (h : ∀ x ∈ l, ∃ y, Q y ∧ EqualTree x y) :
    ∃ m, Run sz Emb i m ∧ m.length = l.length ∧ All Q m ∧
      ∀ y ∈ m, ∃ x ∈ l, EqualTree x y := by
  induction r with
  | nil => exact ⟨[],.nil,rfl,by simp [All]⟩
  | @cons i t l c b _ ih =>
    obtain ⟨y,q,e⟩ := h t List.mem_cons_self
    obtain ⟨k,s,n,p,z⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    refine ⟨y::k,.cons (by rw [← e.size]; exact c) ?_ s,by simp [n],?_,?_⟩
    · intro u m f
      obtain ⟨v,hv,k⟩ := z u m
      exact b _ hv (e.to.trans (f.trans k.back))
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact q
      exact p _ m
    · intro u m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,List.mem_cons_self,e⟩
      obtain ⟨v,hv,g⟩ := z u m
      exact ⟨_,List.mem_cons_of_mem _ hv,g⟩

theorem Ends.recode (h : Ends Q i) (e : ∀ x, P x → ∃ y, Q y ∧ EqualTree x y) : Ends P i := by
  intro l r ok z hz
  obtain ⟨m,s,n,p,_⟩ := Phi.recode (Q := Q) r (fun t u => e _ (ok _ u))
  rw [← n]
  exact h _ s p z hz

theorem top_sub (e : Emb t (node c l)) (m : color t ≠ c) : ∃ y ∈ l, Emb t y := by
  cases t
  exact (Emb.node_iff.mp e).resolve_right (fun p => m p.1)

theorem up_in (c : Color) (h : Emb x y) (m : y ∈ l) : Emb (up c x) (node c l) := by
  obtain ⟨_,p⟩ := pop m
  exact (root_emb (.cons h (.nil _))).trans (perm_emb _ p.symm)

theorem pair_in (c : Color) {v w} (p : l.Perm (v::k)) (h : Emb x v) (m : w ∈ k)
    (e : Emb y w) : Emb (node c [x,y]) (node c l) := by
  obtain ⟨_,u⟩ := pop m
  exact (root_emb (.cons h (.cons e (.nil _)))).trans (perm_emb c (p.trans (u.cons v)).symm)

theorem tip_color (p : Tip a c x) (k : 1 < sz x) : Emb (leaf c) x := by
  obtain ⟨l,rfl,h⟩ := p
  exact (sub_up a _).trans (one_or_more h k)

theorem node_rate (c : Color) {Q : List RT → Prop} {a w} (h : Rate Forest Q a w) :
    Rate Tree (fun t => ∃ l, t = node c l ∧ Q l) a w := by
  refine h.pull (fun t l => t = node c l) ?_ ?_
  · rintro t ⟨l,rfl,p⟩
    exact ⟨_,p,rfl,Nat.le_succ _⟩
  · rintro _ _ _ _ rfl rfl e; exact root_emb e

theorem low_high (h : Rated Tree P B j) (le : j ≤ 1000) (g : Rate Tree Q B 11)
    (p : 1 ≤ i) (u : i ≤ 10) : Ends (fun t => P t ∨ Q t) i := by
  intro l r ok
  refine end_rows (c := 0) h (nil_rate 0) g r ?_ p u (by have := scale_pos; omega)
  intro t m
  exact (ok _ m).imp_right (fun k => ⟨t,[],k,rfl,.inl ⟨rfl,rfl⟩⟩)

structure Marker (c a : Color) (P : RT → Prop) (M : RT) : Prop where
  scene : Scene c a c P
  chain : Chain (Terminals c P)
  term : Terminals c P M
  size : sz M = 4

def Short (c : Color) (P : RT → Prop) := ∀ t, Terminals c P t → sz t ≤ 4

namespace Marker
variable (h : Marker c a P M)
include h

theorem head : color M = a := h.scene.root h.term
theorem tips (d : Color) (u : d = a ∨ d = c) : Emb (leaf d) M := by
  rcases u with rfl|rfl
  · exact root_leaf h.head
  · exact tip_color (h.scene.tip _ h.term) (by rw [h.size]; decide)

theorem rate : Rate Tree (Tree.cut P M) B 11 := by
  have g : Sharp c (Tree.cut P M) 3 :=
    fun _ p _ _ q => h.chain _ ⟨p.1.1,p.2⟩ _ ⟨q.1.1,q.2⟩
  have k : ∀ t, Terminals c (Tree.cut P M) t → sz t ≤ 3 := by
    intro t p
    have z := h.size
    exact Nat.le_of_not_gt (fun e => p.1.2
      (h.chain M h.term t ⟨p.1.1,p.2⟩ (by omega)))
  exact (sizeLabels g k).rate (h.scene.cl.cut M |>.res c)

theorem heavy (cap : Short c P) (pt : Terminals c P t) (e : Emb M t) : EqualTree t M :=
  ⟨h.chain _ pt _ h.term (by rw [h.size]; exact cap _ pt),e⟩

theorem ban_up (p : 1 ≤ i) (u : i ≤ 10) : Ends (Tree.cut P (up c M)) i := by
  have r : Rated Tree (Tip a c) B 3 := ⟨_,node_rate a (mono_rate c).bag,
    (Small.mf (show Small 3 V from ⟨.high _,high_lt (by decide)⟩)).lt⟩
  refine (low_high r (by decide) h.rate p u).sub ?_
  rintro t ⟨pt,bad⟩
  by_cases e : color t = c
  · right
    refine ⟨pt,?_⟩
    cases t with
    | node d l =>
      change d = c at e
      subst d
      intro m
      obtain ⟨y,g,f⟩ := top_sub m h.term.2
      exact bad (up_in _ f g)
  exact .inl (h.scene.tip _ ⟨pt,e⟩)

theorem ban_side (d : Color) (eq : d = a ∨ d = c) (cap : Short c P)
    (p : 1 ≤ i) (u : i ≤ 10) : Ends (Tree.cut P (node c [M,leaf d])) i := by
  let F := Tree.cut P (node c [M,leaf d])
  let W := fun t => F t ∧ (Emb M t ∨ ¬ Emb (leaf d) t)
  have cls : Restricted W c := by
    intro l e t m
    refine ⟨(h.scene.cl.cut _ |>.res c) _ e.1 _ m,?_⟩
    rcases e.2 with g|g
    · obtain ⟨v,mv,ev⟩ := top_sub g h.term.2
      obtain ⟨k,s⟩ := pop mv
      rcases List.mem_cons.mp (s.subset m) with rfl|m'
      · exact .inl ev
      exact .inr (fun f => e.1.2 (pair_in _ s ev m' f))
    exact .inr (fun f => g (.down m f))
  have alt (t) (m : W t) (e : color t ≠ c) : sz t = 4 ∨ sz t = 1 := by
    have term : Terminals c P t := ⟨m.1.1,e⟩
    rcases m.2 with k|k
    · exact .inl ((h.heavy cap term k).size.trans h.size)
    · rcases eq with rfl|rfl
      · exact (k (root_leaf (h.scene.root term))).elim
      have := Nat.le_of_not_gt (fun f => k (tip_color (h.scene.tip _ term) f))
      have := sz_pos t
      omega
  let lab : Labels c W 2 := {
    id := fun t => if sz t = 1 then 0 else 1
    bound := fun _ _ _ => by split <;> decide
    back := by
      intro x hx e y hy f he
      apply h.chain _ ⟨hx.1.1,e⟩ _ ⟨hy.1.1,f⟩
      have := alt x hx e
      have := alt y hy f
      split at he <;> split at he <;> omega }
  have r : Rated Tree W B (uw 2) := ⟨_,lab.rate cls,high_lt (by decide)⟩
  refine (low_high r (by decide) h.rate p u).sub ?_
  intro t m
  by_cases f : Emb M t
  · exact .inl ⟨m,.inl f⟩
  · exact .inr ⟨m.1,f⟩

end Marker

def Piece (A : RT → Prop) (M : RT) (x : RT) := A x ∨ x = M
def Deck (c : Color) (M : RT) (l : List RT) := node c (M::l)
def Stage (c : Color) (M : RT) (A : RT → Prop) (x : RT) :=
  A x ∨ x = M ∨ ∃ l, x = Deck c M l ∧ All (Piece A M) l

theorem Marker.deep (h : Marker c a P M) (cap : Short c P) (m : P t)
    (e : ¬ Emb (up c M) t) : ∃ y, Piece (Tree.cut P M) M y ∧ EqualTree t y := by
  by_cases g : Emb M t
  · by_cases q : color t = c
    · cases t with
      | node d l =>
        change d = c at q; subst d
        obtain ⟨b,k,p⟩ := top_sub g h.term.2
        exact (e (up_in _ p k)).elim
    exact ⟨M,.inr rfl,h.heavy cap ⟨m,q⟩ g⟩
  exact ⟨t,.inl ⟨m,g⟩,.id _⟩

theorem piece_map (q : ∀ t ∈ l, ∃ y, Q y ∧ EqualTree t y) :
    ∃ k, All Q k ∧ Matches Emb l k ∧ Matches Emb k l := by
  induction l with
  | nil => exact ⟨[],by simp [All],.nil _,.nil _⟩
  | cons t l ih =>
    obtain ⟨y,p,e⟩ := q t List.mem_cons_self
    obtain ⟨k,u,r,s⟩ := ih (fun _ m => q _ (List.mem_cons_of_mem _ m))
    exact ⟨y::k,by simp [All,p]; exact u,.cons e.to r,.cons e.back s⟩

theorem Marker.stage (h : Marker c a P M) (cap : Short c P) (m : P t)
    (e : ¬ Emb (up c (up c M)) t) :
    ∃ y, Stage c M (Tree.cut P M) y ∧ EqualTree t y := by
  by_cases g : Emb M t
  · by_cases q : color t = c
    · cases t with
      | node d l =>
        change d = c at q; subst d
        obtain ⟨b,k,p⟩ := top_sub g h.term.2
        obtain ⟨s,v⟩ := pop k
        have sub (x) (u : x ∈ l) := h.deep cap (h.scene.cl.res c _ m _ u)
          (fun f => e (up_in _ f u))
        obtain ⟨y,(z|eq),f⟩ := sub b k
        · exact (z.2 (p.trans f.to)).elim
        subst y
        obtain ⟨r,ok,u,w⟩ := piece_map (Q := Piece (Tree.cut P M) M)
          (l := s) (fun _ v' => sub _ (v.symm.subset (List.mem_cons_of_mem _ v')))
        exact ⟨_,.inr (.inr ⟨r,rfl,ok⟩),
          (EqualTree.perm v c).link ⟨root_emb (.cons f.to u),root_emb (.cons f.back w)⟩⟩
    exact ⟨M,.inr (.inl rfl),h.heavy cap ⟨m,q⟩ g⟩
  exact ⟨t,.inl ⟨m,g⟩,.id _⟩

end Phi

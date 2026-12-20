import Phi.Eighth
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c a d : Color} {x y M : RT} {P : RT → Prop} {l k : List RT} {i j : Nat}

theorem Ends.transfer (h : Ends (Tree.cut P x) i) (e : Emb y x) :
    Ends (Tree.cut P y) i :=
  h.sub (fun _ m => ⟨m.1,fun f => m.2 (e.trans f)⟩)

theorem sixth_big (h : Scene c a c P) (g : Chain (Terminals c P)) (u : Short c P)
    (p : P (node c l)) (sz' : sz (node c l) ≤ 6)
    (e : Emb M (node c l)) (ne : color M ≠ c) (big : 3 < sz M) :
    Ends (Tree.cut P (node c l)) 7 := by
  obtain ⟨y,m,q⟩ := top_sub e ne
  obtain ⟨s,b⟩ := pop m
  have py := h.cl.res c _ p _ m
  rw [sz,perm_cost b,forestSize] at sz'
  have z := q.size_le
  by_cases f : color y = c
  · cases y with
    | node d k =>
      change d = c at f; subst d
      obtain ⟨t,mt,r⟩ := top_sub q ne
      obtain ⟨v,b'⟩ := pop mt
      have pt := h.cl.res c _ py _ mt
      have et := r.size_le
      rw [sz,perm_cost b',forestSize] at sz' z
      have n : color t ≠ c := by
        intro eq
        have := strict_child r (by rw [eq]; exact ne)
        omega
      have marker : Marker c a P t := ⟨h,g,⟨pt,n⟩,by omega⟩
      have ds : Ends (Tree.cut P (up c (up c t))) 7 :=
        (seventh marker.board).recode (fun _ m => marker.stage u m.1 m.2)
      apply ds.transfer
      have e1 := length_le_size s
      have e2 := length_le_size v
      rw [List.eq_nil_of_length_eq_zero (show s.length = 0 by omega)] at b
      rw [List.eq_nil_of_length_eq_zero (show v.length = 0 by omega)] at b'
      exact (perm_emb _ b).trans (up_iff.mpr (perm_emb _ b'))
  · have sy := u y ⟨py,f⟩
    have marker : Marker c a P y := ⟨h,g,⟨py,f⟩,by omega⟩
    rcases all_small (l := s) (by omega) with rfl|⟨d,rfl⟩
    · exact (marker.ban_up (by decide : 1 ≤ 7) (by decide)).transfer (perm_emb _ b)
    · have pd := h.cl.res c _ p _ (b.symm.subset
        (List.mem_cons_of_mem _ (List.mem_singleton_self (leaf d))))
      have eq : d = c ∨ d = a := h.alt pd
      exact (marker.ban_side d eq.symm u (by decide : 1 ≤ 7) (by decide)).transfer (perm_emb _ b)

theorem sixth (h : Scene c a c P) (g : Chain (Terminals c P)) (u : Short c P) :
    Ends P 6 := by
  apply Ends.step (by decide)
  intro t pt cost
  have s : Sharp c P 4 := fun _ m _ => g _ m
  by_cases f : color t = c
  · cases t with
    | node d l =>
      change d = c at f; subst d
      by_cases small : ∀ x, Emb x (node c l) → color x ≠ c → sz x ≤ 3
      · exact free_stop h s pt cost (fun _ e q => by have := small _ e q; omega)
          (by decide) (by decide)
      apply Classical.byContradiction
      intro bad
      exact small (fun x e q => Nat.le_of_not_gt (fun k => bad (sixth_big h g u pt cost e q k)))
  exact term_stop h.cl s (by decide) ⟨pt,f⟩ (u _ ⟨pt,f⟩) (by decide) (by decide)

theorem fifth (h : Scene c a c P) (g : Chain (Terminals c P)) : Ends P 5 := by
  apply Ends.step (by decide)
  intro t pt cost
  have s : Sharp c P 5 := fun _ m _ => g _ m
  by_cases f : color t = c
  · cases t with
    | node d l =>
      change d = c at f; subst d
      by_cases small : ∀ x, Emb x (node c l) → color x ≠ c → sz x ≤ 3
      · exact free_stop h s pt (by omega) (fun _ e q => by have := small _ e q; omega)
          (by decide) (by decide)
      apply Classical.byContradiction
      intro bad
      apply small
      intro x e q
      apply Nat.le_of_not_gt
      intro z
      obtain ⟨y,m,r⟩ := top_sub e q
      obtain ⟨k,p⟩ := pop m
      rw [sz,perm_cost p,forestSize] at cost
      have := r.size_le
      have n : color y ≠ c := by
        intro eq
        have := strict_child r (by rw [eq]; exact q)
        omega
      have marker : Marker c a P y :=
        ⟨h,g,⟨h.cl.res _ _ pt _ m,n⟩,by omega⟩
      have := length_le_size k
      rw [List.eq_nil_of_length_eq_zero (show k.length = 0 by omega)] at p
      exact bad ((marker.ban_up (by decide : 1 ≤ 6) (by decide)).transfer (perm_emb _ p))
  have cap : Short c (Tree.cut P t) :=
    fun _ m => by have := s.limit ⟨pt,f⟩ cost _ m; omega
  exact sixth (h.cut _) (fun _ p _ q => g _ ⟨p.1.1,p.2⟩ _ ⟨q.1.1,q.2⟩) cap

theorem early_free (h : Scene c a d P) (s : Sharp c P j) (u : j ≤ 3)
    (pt : P x) (cost : sz x ≤ j+1) (e : color x = c) :
    Ends (Tree.cut P x) (j+2) := by
  apply free_stop h s pt (by omega) _ (by omega) (by omega)
  intro t p ne
  have := strict_child p (by rw [e]; exact ne)
  omega

theorem fourth_chain (h : Scene c a d P) (g : Chain (Terminals c P)) : Ends P 4 := by
  apply Ends.step (by decide)
  intro t m cost
  by_cases q : color t = c
  · exact early_free h (j := 3) (fun _ p _ => g _ p) (by decide) m cost q
  exact term_stop h.cl (j := 4) (fun _ p _ => g _ p) (by decide) ⟨m,q⟩ cost
    (by decide) (by decide)

theorem fourth_thin (h : Scene c a c P) (g : ∀ t, Terminals c P t → Thin a c t) : Ends P 4 := by
  apply Ends.step (by decide)
  intro t m cost
  by_cases q : color t = c
  · exact early_free h (j := 3) (fun _ p z _ s => thin_small (g _ p) (g _ s) z)
      (by decide) m cost q
  have f := thin_cut (g _ ⟨m,q⟩) cost
  exact fifth (h.cut _) (fun _ p _ k =>
    f _ ⟨g _ ⟨p.1.1,p.2⟩,p.1.2⟩ _ ⟨g _ ⟨k.1.1,k.2⟩,k.1.2⟩)

theorem third_same (h : Scene c a c P) : Ends P 3 := by
  apply Ends.step (by decide)
  intro t m cost
  by_cases q : color t = c
  · exact early_free h h.sharp (by decide) m cost q
  by_cases z : sz t ≤ 2
  · exact term_stop h.cl h.sharp (by decide) ⟨m,q⟩ z (by decide) (by decide)
  obtain ⟨l,rfl,p⟩ := h.tip t ⟨m,q⟩
  rcases node_three p cost with rfl|rfl|rfl|rfl
  · exact (z (by decide : 1 ≤ 2)).elim
  · exact (z (Nat.le_refl 2)).elim
  · exact fourth_chain (h.cut _) (fun _ u _ v => star_chain a c _
      ⟨h.tip _ ⟨u.1.1,u.2⟩,u.1.2⟩ _ ⟨h.tip _ ⟨v.1.1,v.2⟩,v.1.2⟩)
  · exact fourth_thin (h.cut _) (fun _ u => thin ⟨h.tip _ ⟨u.1.1,u.2⟩,u.1.2⟩)

theorem mono_tip (h : Tip a a x) : Mono a x := by
  obtain ⟨l,rfl,k⟩ := h
  intro t m
  cases t
  rcases Emb.node_iff.mp m with ⟨u,p,e⟩|⟨rfl,_⟩
  · exact k u p _ e
  · rfl

theorem third_diff (h : Scene c a a P) : Ends P 3 := by
  apply Ends.step (by decide)
  intro t m cost
  by_cases q : color t = c
  · exact early_free h h.sharp (by decide) m cost q
  have p := mono_cut (mono_tip (h.tip _ ⟨m,q⟩)) cost
  exact fourth_chain (h.cut _) (fun _ u _ v => p _
    ⟨mono_tip (h.tip _ ⟨u.1.1,u.2⟩),u.1.2⟩ _
    ⟨mono_tip (h.tip _ ⟨v.1.1,v.2⟩),v.1.2⟩)

theorem edge_scene (h : Closed P) (ne : a ≠ c) (q : ∀ x, P x → color x = a ∨ color x = c)
    {b i' : Color} (f : ∀ d, d = a ∨ d = c → d ≠ b → d = i') :
    Scene c a i' (Tree.cut P (up a (leaf b))) := by
  refine ⟨ne,h.cut _,?_⟩
  rintro t ⟨⟨pt,bad⟩,nc⟩
  have e := (q _ pt).resolve_right nc
  cases t with
  | node d l =>
    change d = a at e
    subst d
    refine ⟨l,rfl,?_⟩
    intro x m y p
    apply f _ (q _ (h _ pt _ (Emb.down m p)))
    intro u
    exact bad (up_in _ ((root_leaf u).trans p) m)

theorem missing (f a : Color) (e : a ≠ f) :
    ∃ c, a ≠ c ∧ ∀ b, b ≠ f → b = a ∨ b = c :=
  (show ∀ f a : Color, a ≠ f → ∃ c, a ≠ c ∧ ∀ b, b ≠ f → b = a ∨ b = c by decide) f a e

theorem second_color (f : Color) : Ends (fun t => ¬ Emb (leaf f) t) 2 := by
  have cls : Closed (fun t => ¬ Emb (leaf f) t) :=
    fun _ g _ p q => g (q.trans p)
  apply Ends.step (by decide)
  rintro ⟨a,l⟩ m cost
  have e : a ≠ f := fun eq => m (root_leaf eq)
  obtain ⟨c,ne,g⟩ := missing f a e
  have q (t) (p : ¬ Emb (leaf f) t) := g (color t) (fun z => p (root_leaf z))
  rw [sz] at cost
  rcases all_small (l := l) (by omega) with rfl|⟨b,rfl⟩
  · have lab := plainLabels (P := Tree.cut (fun t => ¬ Emb (leaf f) t) (leaf a)) c
      (fun _ p => (q _ p.1).resolve_left (fun z => p.2 (root_leaf z)))
    have r : Rated Tree _ B 2 := ⟨_,lab.rate (cls.cut _ |>.res _),high_lt (by decide)⟩
    exact fun _ v u => small_end r (by have := scale_pos; omega) v u (by decide) (by decide)
  · have u : b = a ∨ b = c := q (leaf b) (cls _ m _ (sub_up _ _))
    rcases u with eq|eq
    · subst b
      exact third_same (edge_scene cls ne q (fun _ e n => e.resolve_left n))
    · subst b
      exact third_diff (edge_scene cls ne q (fun _ e n => e.resolve_right n))

theorem all_runs (h : Run sz Emb 1 l) : Done 1 l := by
  cases l with
  | nil => exact trivial_end (by decide)
  | cons t l =>
    obtain ⟨p,b,r⟩ := h.uncons
    rw [small_leaf p] at b
    exact (second_color (color t) l r b).cons

theorem upper_cutoff (z : Nat) (h : cutoff ≤ z) : TREE3 < f Λ z := by
  obtain ⟨l,r,e⟩ := reach_iff.mp tree3_spec.1
  have k := all_runs r z h
  rw [Λ_eq,← e]
  omega

theorem upper_cubic (z : Nat) (h : cubic ≤ z) : TREE3 < f Λ z :=
  upper_cutoff z (by have := new_gap; have := square_gap; have := square_cubic; omega)

theorem upper_threshold (z : Nat) (h : threshold ≤ z) : TREE3 < f Λ z :=
  upper_cubic z (by have := cubic_gap; have := cutoff_gap; omega)

theorem upper_tower (z : Nat) (h : F (τ 2) 3 ≤ z) : TREE3 < f Λ z :=
  upper_threshold z (by have := launch; have := next_cover; omega)

theorem upper_strong (z : Nat) (h : F (S 1) 3 ≤ z) : TREE3 < f Λ z :=
  upper_tower z (by have := previous_gap; omega)

theorem upper : TREE3 < f Λ (f Λ 3) := by
  apply upper_strong
  rw [Λ_eq]
  exact F_G (.high _) (high_lt (by decide)) (by rw [wt_S]; decide) (.high _)
end Phi

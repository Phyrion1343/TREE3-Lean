import Phi.Forks

/-! The single-colour game that can start with four vertices.
After at most three plays each surviving case has a finite cover
by three-dimensional sets. -/
namespace Phi.Finite
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c : Color} {x y t : RT} {l k : List RT} {p : Nat} {P : RT → Prop}

noncomputable def ceiling := F (next three) 48

theorem plenty : 1000000 ≤ ceiling := by
  have u := three_mono (show 3 ≤ 48 by decide)
  have s := F_le three_nf three_nf.next (.inl three_nf.lt_next) (x := 48)
    (by have := three_cost; omega)
  exact Nat.le_trans first_huge (Nat.le_trans u s)

theorem four_box (h : Box Tree 4 P) (r : Run sz Emb p l) (ok : All P l) (hi : p ≤ 6) :
    p+l.length+1 ≤ ceiling := by
  cases l with
  | nil => simp; have := plenty; omega
  | cons x l =>
    obtain ⟨cost,no,tail⟩ := r.uncons
    obtain ⟨px,g⟩ := all_cons ok
    have j := h.slice px
    change Cover _ 3 (4*sz x) _ at j
    have z := j.length tail (fun u m => ⟨g _ m,no _ m⟩)
      (x := 48) (by omega) (by omega)
    rw [List.length_cons,show p+(l.length+1)=p+1+l.length by omega]
    exact z

theorem comb_run (r : Run sz Emb 6 l) (h : All (CombOnly c) l) : 6+l.length+1 ≤ ceiling := by
  cases l with
  | nil => simp; have := plenty; omega
  | cons x l =>
    obtain ⟨s,bad,run⟩ := r.uncons
    obtain ⟨a,b⟩ := all_cons h
    have j := (comb_cover a).up (show sz x/2 ≤ 3 by omega) (m := 15) (by
      have : 2^(sz x-3+1) ≤ 2^4 := pow2 (by omega)
      omega)
    have u := j.length run (fun _ m => ⟨b _ m,bad _ m⟩)
      (x := 48) (by decide) (by decide)
    rw [List.length_cons,show 6+(l.length+1)=7+l.length by omega]
    exact u

theorem edge_eq (m : Mono c t) (s : sz t = 2) : t = up c (leaf c) := by
  obtain ⟨l,rfl,g⟩ := m.tip_form
  rcases node_two g (a := c) (by omega) with rfl|rfl
  · exact ((by decide : ¬ 1 = 2) s).elim
  · rfl

theorem binary_run (r : Run sz Emb 5 l) (h : All (Bin c) l) : 5+l.length+1 ≤ ceiling := by
  cases l with
  | nil => simp; have := plenty; omega
  | cons x l =>
    obtain ⟨s,bad,run⟩ := r.uncons
    obtain ⟨a,b⟩ := all_cons h
    rw [List.length_cons,show 5+(l.length+1)=6+l.length by omega]
    rcases a.split with rfl|⟨u,rfl⟩|⟨v,w,rfl⟩
    · exact comb_run (c := c) run (fun _ m => (bad _ m (b _ m).1.tip).elim)
    · have p := a.down (sub_up _ _)
      rw [up_sz] at s
      exact four_box ((bin_four p (by omega)).binary (by decide) c) run
        (fun _ m => up_avoid ⟨b _ m,bad _ m⟩ (fun _ k => k)) (by decide)
    · have p := (a.down (y := v) (below (by simp))).1
      have q := (a.down (y := w) (below (by simp))).1
      simp only [sz,forestSize] at s
      by_cases e : sz v ≤ 1 ∨ sz w ≤ 1
      · obtain ⟨u,f,t,i⟩ := side_form p q (j := 3) (by omega) e
        have g := stems ((chain_box Tree _ (mono_cut f t)).binary (by decide) c) c
        exact g.one.length run
          (fun _ m => stop_binary ⟨b _ m,fun u => bad _ m (i.trans u)⟩)
          (by decide) (by decide)
      · rw [edge_eq p (by omega),edge_eq q (by omega)] at bad
        exact comb_run run (fun _ m => ⟨b _ m,bad _ m⟩)

theorem arms_run {u} (h : Mono c u) (sz' : sz u ≤ 3)
    (r : Run sz Emb 5 l) (ok : All (Cut (Mono c) (up c u)) l) : 5+l.length+1 ≤ ceiling := by
  let P := Cut (Mono c) u
  have view (x) (p : Cut (Mono c) (up c u) x) : Node c (All P) x := by
    obtain ⟨l,rfl,g⟩ := p.1.tip_form
    refine ⟨_,rfl,fun y m => ⟨g y m,?_⟩⟩
    intro a
    obtain ⟨w,j⟩ := pop m
    exact p.2 (root_emb ((Matches.cons a (.nil w)).whole (perm_matches j.symm)))
  cases l with
  | nil => simp; have := plenty; omega
  | cons x l =>
    obtain ⟨s,bad,run⟩ := r.uncons
    obtain ⟨a,b⟩ := all_cons ok
    obtain ⟨v,rfl,g⟩ := view _ a
    rw [sz] at s
    have := length_le_size v
    have t := (avoid_chain (mono_cut h sz') g (n := 3) (by omega)).node c
    rw [List.length_cons,show 5+(l.length+1)=6+l.length by omega]
    apply t.length run _ (by decide) (by omega)
    intro y m
    obtain ⟨w,rfl,p⟩ := view _ (b _ m)
    exact ⟨w,rfl,p,fun f => bad _ m (root_emb f)⟩

theorem classify (p : Mono c t) (s : sz t ≤ 4) :
    t = leaf c ∨ (∃ u, Mono c u ∧ sz u ≤ 3 ∧ t = up c u) ∨
    (∃ u, Mono c u ∧ sz u ≤ 2 ∧ Emb t (fork c u)) ∨ t = star3 c := by
  obtain ⟨l,rfl,h⟩ := p.tip_form
  rw [sz] at s
  match l with
  | [] => exact .inl rfl
  | [u] =>
    rw [forestSize] at s
    exact .inr (.inl ⟨_,h _ List.mem_cons_self,by omega,rfl⟩)
  | [a,b] =>
    simp only [forestSize] at s
    exact .inr (.inr (.inl (side_form (h a (by simp)) (h b (by simp)) (by omega) (by omega))))
  | a::b::t::k =>
    have := sz_pos a; have := sz_pos b; have := sz_pos t; have := length_le_size k
    simp only [forestSize] at s
    have e := List.eq_nil_of_length_eq_zero (show k.length = 0 by omega)
    rw [small_mono (h a (by simp)) (by omega),small_mono (h b (by simp)) (by omega),
      small_mono (h t (by simp)) (by omega),e]
    exact .inr (.inr (.inr rfl))

theorem weak_upper (r : Run sz Emb 4 l) (ok : All (Mono c) l) : 4+l.length+1 ≤ ceiling := by
  cases l with
  | nil => simp; have := plenty; omega
  | cons t l =>
    obtain ⟨s,no,run⟩ := r.uncons
    obtain ⟨p,h⟩ := all_cons ok
    rw [List.length_cons,show 4+(l.length+1)=5+l.length by omega]
    rcases classify p s with rfl|⟨u,a,b,rfl⟩|⟨u,a,b,d⟩|rfl
    · exact binary_run (c := c) run (fun _ m => (no _ m (h _ m).tip).elim)
    · exact arms_run a b run (fun _ m => ⟨h _ m,no _ m⟩)
    · have g := stems (chain_box Tree _ (star_chain c c)) c
      exact (g.lift (show 1+1 ≤ 3 by decide)).one.length run (fun _ m =>
        stop_at_branch ⟨h _ m,fun e => no _ m (d.trans e)⟩ a b) (by decide) (by decide)
    · exact binary_run run (fun _ m => ⟨h _ m,no _ m⟩)

theorem weak_spec : MaxWeak weak := by
  have bound : ∃ b, ∀ n, WeakLength n → n ≤ b := by
    refine ⟨ceiling,?_⟩
    rintro _ ⟨c,l,r,h,rfl⟩
    have := weak_upper r h
    omega
  have ex : ∃ n, MaxWeak n := by
    obtain ⟨b,h,m⟩ := least_witness _ bound
    refine ⟨b,?_,h⟩
    cases b with
    | zero => exact ⟨0,[],.nil,by simp [All],rfl⟩
    | succ b =>
      apply Classical.byContradiction
      intro e
      apply Nat.not_succ_le_self b
      apply m
      intro k p
      have ne : k ≠ b+1 := fun u => e (u ▸ p)
      have := h _ p
      omega
  rw [weak,dif_pos ex]
  exact ex.choose_spec

theorem weak_room (r : Run sz Emb 4 l) (h : All (Mono c) l) : l.length+13 ≤ reserve := by
  have k := weak_spec.2 _ ⟨c,_,r,h,rfl⟩
  have t := weak_upper r h
  change 4+l.length+1 ≤ F four 48 at t
  unfold reserve; omega

end Phi.Finite

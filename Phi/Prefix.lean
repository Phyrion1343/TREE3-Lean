import Phi.Spiders
import Phi.Descent

/-! Non-pivot terms after the eighth tree. Two markers already cost
eight vertices before adding the root. -/
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c a : Color} {M t : RT} {l k m : List RT} {i : Nat}
  {D : List RT → Prop}

def Quiet (c a : Color) (M : RT) (t : RT) :=
  t = M ∨ FixedRoot c [M] (All (Mono c)) t ∨ FixedRoot c [M,M] (All (Mono c)) t ∨
    FixedRoot c [M,leaf a] (All (Mono c)) t

theorem quiet_rate (c a M) : Rated Tree (Quiet c a M) E (1+1+(1+3+(1+3+3))) := by
  have q : Rated Forest (All (Mono c)) E 3 :=
    ⟨_,(mono_rate c).bag,mf_lt (NF.high 0).lt_next⟩
  have k := (q.fixed c [M,M]).union (q.fixed c [M,leaf a]) E_nf (.op _)
  exact ((one_rate M 0).up V_E).union ((q.fixed c [M]).union k E_nf (.op _)) E_nf (.op _)

def triple (c : Color) := [leaf c,leaf c,leaf c]

def Capped (c a : Color) (M : RT) (l : List RT) (t : RT) :=
  t = M ∨ FixedRoot c [M] (Miss c l) t ∨ FixedRoot c [M,M] (Miss c (triple c)) t ∨
    FixedRoot c [M,leaf a] (Miss c (triple c)) t

def pairLeaf (c : Color) := [leaf c,leaf c]

def Waiting (c : Color) (M t : RT) :=
  t = M ∨ FixedRoot c [M] (All (Mono c)) t ∨ FixedRoot c [M,M] (Miss c (pairLeaf c)) t

theorem FixedRoot.map {D' : List RT → Prop} (h : FixedRoot c k D t)
    (f : ∀ m, D m → D' m) : FixedRoot c k D' t := by
  obtain ⟨_,_,e,p,q⟩ := h
  exact ⟨_,_,e,p,f _ q⟩

theorem Capped.quiet (p : Capped c a M l t) : Quiet c a M t := by
  rcases p with p|p|p|p
  · exact .inl p
  · exact .inr (.inl (p.map (fun _ h => h.1)))
  · exact .inr (.inr (.inl (p.map (fun _ h => h.1))))
  · exact .inr (.inr (.inr (p.map (fun _ h => h.1))))

theorem Waiting.quiet (p : Waiting c M t) (a) : Quiet c a M t := by
  rcases p with p|p|p
  · exact .inl p
  · exact .inr (.inl p)
  · exact .inr (.inr (.inl (p.map (fun _ h => h.1))))

theorem triple_mono (c) : All (Mono c) (triple c) := by
  have h : Mono c (leaf c) := by
    rintro (⟨d,k⟩) e
    rcases Emb.node_iff.mp e with ⟨_,p,_⟩|⟨eq,_⟩
    · cases p
    · exact eq
  simp [All,triple,h]

theorem capped_length (r : Run sz Emb i k) (ok : All (Capped c a M l) k)
    (p : All (Mono c) l) (cost : forestSize l ≤ reserve) (len : l.length ≤ 3)
    (lo : 1 ≤ i) (hi : i ≤ reserve+1) : i+k.length ≤ peak := by
  let W := overhead (2+reserve)
  have big := reserve_big
  have q := miss_bound (triple_mono c) (j := reserve) (by change 3 ≤ reserve; omega)
    (i := 3) (Nat.le_refl _) (by decide) (W := W) (Nat.le_refl _)
  have n := θ_nf
  have u : Atom θ := .op _
  have v := (q.fixed c [M,M]).union (q.fixed c [M,leaf a]) n u
  have d := miss_bound p cost len (Nat.le_refl _) (W := W) (Nat.le_refl _)
  have w := (d.fixed c [M]).union v n u
  obtain ⟨b,g,f⟩ := ((one_rate M 0).up (lt_trans V_γ γ_θ)).union w n u
  have wp : 2+reserve+1 ≤ W := overhead_big _
  have paid : 8192*W = startArg := rfl
  change Rate Tree _ _ (1+1+(1+130*W+(1+130*W+130*W))) at g
  exact g.log_length κ_nf κ_spec.1 κ_spec.2 three_κ f r ok lo (by omega)

def Few (c : Color) (M : RT) :=
  FixedRoot c [M] (fun l => All (Mono c) l ∧ l.length ≤ 3)
def LongWait (c : Color) (M t : RT) := Waiting c M t ∧ ¬ Few c M t

theorem Waiting.has (p : Waiting c M t) : Emb M t := by
  rcases p with rfl|⟨k,l,rfl,f,_⟩|⟨k,l,rfl,f,_⟩
  · exact .refl _
  · exact below (f.symm.subset List.mem_cons_self)
  · exact below (f.symm.subset List.mem_cons_self)

private theorem close_marker (r : Run sz Emb i (M::k)) (ok : All (LongWait c M) (M::k))
    (hi : i ≤ 12) : i+(M::k).length ≤ reserve := by
  cases k with
  | nil => simp; have := reserve_big; omega
  | cons y ys => exact (r.uncons.2.1 _ List.mem_cons_self
      ((all_cons ok).2 _ List.mem_cons_self).1.has).elim

private theorem without_marker (r : Run sz Emb i k) (ok : All (LongWait c M) k)
    (bound : ∀ l, Run sz Emb i l → l ⊆ k → All (· ≠ M) l → i+l.length+1 ≤ reserve) :
    i+k.length ≤ reserve := by
  rcases first_out (· ≠ M) k with u|⟨a,t,b,rfl,u,g⟩
  · have := bound k r (fun _ m => m) u
    omega
  have e : t = M := Classical.byContradiction g
  subst t
  have h := bound a r.split.1 (fun _ m => List.mem_append_left _ m) u
  cases b with
  | nil => simpa [Nat.add_assoc] using h
  | cons y b =>
    have p := ok y (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact (r.split.2.1.uncons.2.1 _ List.mem_cons_self p.1.has).elim

private theorem project_end (r : Run sz Emb i k) (ok : All (LongWait c M) k)
    (hi : i ≤ 12) (b : List RT) (size : forestSize b = 4)
    (cov : ∀ t ∈ k, t ≠ M → FixedRoot c b D t)
    (R : List RT → RT → Prop)
    (haveCode : ∀ l, D l → ∃ x, R l x ∧ Mono c x ∧ sz x+3 ≤ forestSize l)
    (back : ∀ l m x y, D l → D m → R l x → R m y → Emb x y → Matches Emb l m) :
    i+k.length ≤ reserve := by
  apply without_marker r ok
  intro l run sub ne
  let A (t x : RT) := ∃ u v, t = node c u ∧ u.Perm (b++v) ∧ D v ∧ R v x
  have codes (t) (m : t ∈ l) : ∃ x, A t x ∧ Mono c x ∧ sz x+8 ≤ sz t := by
    obtain ⟨u,v,rfl,e,q⟩ := cov t (sub m) (ne _ m)
    obtain ⟨x,f,a,s⟩ := haveCode _ q
    exact ⟨_,⟨_,_,rfl,e,q,f⟩,a,by rw [sz,perm_forest e]; omega⟩
  have pull : ∀ t ∈ l, ∀ u ∈ l, ∀ x y, A t x → A u y → Emb x y → Emb t u := by
    rintro _ _ _ _ _ _ ⟨u,v,rfl,e,p,g⟩ ⟨w,z,rfl,j,q,h⟩ d
    exact (perm_emb _ e).trans ((root_emb ((Matches.refl Emb.refl b).append
      (back _ _ _ _ p q g h d))).trans (perm_emb _ j.symm))
  obtain ⟨w,h,p,e,_⟩ := Pack.project (p := 4) A (run.weaken hi) codes pull
  have := Finite.weak_room h p
  omega

private theorem double_end (r : Run sz Emb 11 k) (ok : All (LongWait c M) k)
    (cov : ∀ t ∈ k, t ≠ M → FixedRoot c [M,M] (· = []) t) :
    11+k.length ≤ reserve := by
  apply without_marker r ok
  intro l run sub ne
  have e (t) (m : t ∈ l) : ∃ u, t = node c u ∧ u.Perm [M,M] := by
    obtain ⟨u,v,rfl,p,rfl⟩ := cov t (sub m) (ne _ m)
    exact ⟨u,rfl,p⟩
  match l with
  | [] | [_] => simp; have := reserve_big; omega
  | a::b::l =>
    obtain ⟨u,rfl,s⟩ := e _ List.mem_cons_self
    obtain ⟨v,rfl,t⟩ := e _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (run.uncons.2.1 _ List.mem_cons_self (perm_emb _ (s.trans t.symm))).elim

private def ThreeTips (c : Color) (w : List RT) :=
  ∃ x, w.Perm [leaf c,leaf c,leaf c,x]

private def edges (c : Color) := [up c (leaf c),up c (leaf c)]

private theorem single_or_edges (p : All (Mono c) l) (len : l.length = 4) :
    ThreeTips c l ∨ Matches Emb (edges c) l := by
  have pick : ∃ x m, l.Perm (x::m) ∧ (∀ y ∈ m, 1 < sz y → 1 < sz x) := by
    by_cases h : ∃ x ∈ l, 1 < sz x
    · obtain ⟨x,v,e⟩ := h
      obtain ⟨m,u⟩ := pop v
      exact ⟨_,_,u,fun _ _ _ => e⟩
    · cases l with
      | nil => contradiction
      | cons x l => exact ⟨_,_,List.Perm.refl _,fun y m s =>
          (h ⟨_,List.mem_cons_of_mem _ m,s⟩).elim⟩
  obtain ⟨x,m,e,t⟩ := pick
  obtain ⟨px,pm⟩ := all_cons (all_perm e p)
  by_cases z : ∃ y ∈ m, 1 < sz y
  · obtain ⟨y,v,s⟩ := z
    obtain ⟨a,j⟩ := pop v
    exact .inr ((Matches.cons (px.edge (t _ v s)) (.cons ((pm y v).edge s) (.nil a))).whole
      (perm_matches (e.trans (j.cons x)).symm))
  · have u (y) (v : y ∈ m) : y = leaf c :=
      small_mono (pm _ v) (Nat.le_of_not_gt fun b => z ⟨_,v,b⟩)
    have h : m = List.replicate 3 (leaf c) :=
      List.eq_replicate_iff.mpr ⟨by have := e.length_eq; rw [List.length_cons] at this; omega,u⟩
    subst m
    exact .inl ⟨x,e.trans (List.perm_append_singleton _ _).symm⟩

private theorem pair_forced (p : All (Mono c) l) (len : l.length = 4)
    (s : forestSize l ≤ 6) (n : ¬ ThreeTips c l) :
    6 ≤ forestSize l ∧ ∀ w, All (Mono c) w → 4 ≤ w.length →
      Matches Emb (edges c) w → Matches Emb l w := by
  obtain ⟨u,a⟩ := trim p (by omega)
  have q := (all_cons (all_perm a p)).2
  have lu := a.length_eq
  rw [List.length_cons] at lu
  rw [perm_cost a,forestSize,show sz (leaf c) = 1 by rfl] at s
  obtain ⟨k,b⟩ := trim q (by omega)
  have lk := b.length_eq
  rw [List.length_cons] at lk
  have f := a.trans (b.cons _)
  have m := (all_cons (all_perm b q)).2
  rw [perm_cost b,forestSize,show sz (leaf c) = 1 by rfl] at s
  have two : k.length = 2 := by omega
  have shape : ∃ y z, k = [y,z] := by
    cases k with
    | nil => contradiction
    | cons y k =>
      obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (by rw [List.length_cons] at two; omega : k.length = 1)
      exact ⟨_,_,rfl⟩
  obtain ⟨y,z,rfl⟩ := shape
  have large : 4 ≤ forestSize [y,z] := by
    apply Nat.le_of_not_gt
    intro g
    obtain ⟨w,d⟩ := trim m g
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj d.length_eq.symm)
    exact n ⟨x,f.trans ((d.cons _).cons _)⟩
  have edge {t : RT} (h : Mono c t) (u : sz t ≤ 2) (v : 1 < sz t) : t = up c (leaf c) := by
    cases t with
    | node a l =>
      have e : a = c := h.head
      subst a
      rcases node_two ((mono_closed c).res c _ h) u with rfl|rfl
      · exact ((by decide : ¬ 1 < 1) v).elim
      · rfl
  have ne (w) (r : w ∈ [y,z]) : 1 < sz w := by
    apply Nat.lt_of_not_ge
    intro v
    have e := small_mono (m _ r) v
    obtain ⟨a,d⟩ := pop r
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj d.length_eq.symm)
    rw [e] at d
    exact n ⟨x,f.trans ((d.cons _).cons _)⟩
  have ey := ne y (by simp)
  have ez := ne z (by simp)
  simp only [forestSize] at s
  rw [edge (m y (by simp)) (by omega) ey,edge (m z (by simp)) (by omega) ez] at f
  refine ⟨by rw [perm_cost f]; exact Nat.le_refl 6,?_⟩
  intro w hw lw v
  exact (perm_matches f).whole (spare_slot hw (by change 3 < _; omega)
    (spare_slot hw (by change 2 < _; omega) v))

private def OnlyOne (c : Color) (M : RT) (k : List RT) :=
  ∀ t ∈ k, ¬ FixedRoot c [M,M] (Miss c (pairLeaf c)) t

private theorem twelve (r : Run sz Emb 12 k) (ok : All (LongWait c M) k)
    (four : sz M = 4) (cov : ∀ x ∈ k, x ≠ M →
      FixedRoot c [M] (fun w => All (Mono c) w ∧ ThreeTips c w) x) :
    12+k.length ≤ reserve := by
  apply project_end r ok (by decide) [M] (by rw [forestSize,forestSize,four]) cov
    (fun w x => w.Perm [leaf c,leaf c,leaf c,x])
  · rintro w ⟨p,x,d⟩
    exact ⟨x,d,all_perm d p _ (by simp),by
      rw [perm_cost d]
      simp only [forestSize,show sz (leaf c) = 1 by rfl]; omega⟩
  · intro w z x y _ _ g h e
    exact (perm_matches g).whole ((Matches.cons (.refl _) (.cons (.refl _)
      (.cons (.refl _) (.cons e (.nil _))))).whole (perm_matches h.symm))

private theorem single_end {v} (r : Run sz Emb i (node c l::k))
    (ok : All (LongWait c M) (node c l::k)) (no : OnlyOne c M k)
    (lo : 10 ≤ i) (hi : i ≤ 11) (e : l.Perm (M::v)) (p : All (Mono c) v)
    (h : ThreeTips c v) (four : sz M = 4)
    (short : i = 11 → ∀ x ∈ k, ∀ l w, x = node c l → l.Perm (M::w) →
      All (Mono c) w → w.length ≤ 4) : i+(node c l::k).length ≤ reserve := by
  obtain ⟨x,d⟩ := h
  obtain ⟨cost,bad,tail⟩ := r.uncons
  rw [sz,perm_cost (e.trans (d.cons M))] at cost
  simp only [forestSize,show sz (leaf c) = 1 by rfl] at cost
  have u := all_perm d p x (by simp)
  rw [List.length_cons,show i+(k.length+1)=i+1+k.length by omega]
  let P := fun t => Mono c t ∧ ¬ Emb x t
  have cov (t) (ht : t ∈ k) (ne : t ≠ M) :
      FixedRoot c [M] (fun w => (i = 11 → w.length ≤ 4) ∧ 4 ≤ w.length ∧ All P w) t := by
    obtain ⟨a,b⟩ := (all_cons ok).2 t ht
    rcases a with w|⟨l',w,rfl,j,y⟩|w
    · exact (ne w).elim
    · have len : 4 ≤ w.length := Nat.le_of_not_gt (fun g => b ⟨_,_,rfl,j,y,by omega⟩)
      refine ⟨_,_,rfl,j,fun eq => short eq _ ht _ _ rfl j y,len,fun t m => ⟨y t m,?_⟩⟩
      intro a
      obtain ⟨z,g⟩ := pop m
      have q : Matches Emb [x] w := (Matches.cons a (.nil z)).whole (perm_matches g.symm)
      have f := spare_slot y (by change 1 < _; omega) q
      have f := spare_slot y (by change 2 < _; omega) f
      have f := spare_slot y (by change 3 < _; omega) f
      exact bad _ ht ((perm_emb _ e).trans
        ((deck_into _ _ ((perm_matches d).whole f)).trans (perm_emb _ j.symm)))
    · exact (no _ ht w).elim
  have ch : Chain P := mono_cut u (by omega)
  have plain (w) (a : All P w) : All (Mono c) w := fun t m => (a t m).1
  have size : forestSize [M] = 4 := by rw [forestSize,forestSize,four]
  by_cases eq : i = 11
  · apply project_end tail (all_cons ok).2 (by omega) [M] size cov (Pack.Code c)
    · rintro w ⟨le,low,a⟩
      obtain ⟨y,j,f,g⟩ := Pack.encode (plain _ a)
      exact ⟨y,j,f,by omega⟩
    · rintro w z x y ⟨le,_,a⟩ ⟨_,low,b⟩ j k e
      exact Pack.reflect ch a b (plain _ b) (Nat.le_trans (le eq) low) j k e
  · apply project_end tail (all_cons ok).2 (by omega) [M] size cov
      (fun w y => y = line c (w.length-4))
    · rintro w ⟨_,low,_⟩
      have := length_le_size w
      exact ⟨_,rfl,Pack.path _ _,by rw [size_line]; omega⟩
    · rintro w z _ _ ⟨_,low,a⟩ ⟨_,low',b⟩ rfl rfl e
      have t := line_iff.mp e
      apply fit_leaves (plain _ a) (plain _ b) _ (by omega)
      have small (y) (q : P y) : sz y ≤ 1 := Nat.le_of_not_gt fun j =>
        q.2 (tip_compare u.tip_form q.1.tip_form (by omega) (by omega))
      clear low t e
      induction w with
      | nil => exact Nat.le_refl _
      | cons y w ih =>
        have := small y (all_cons a).1
        have := ih (fun h => (eq h).elim) (all_cons a).2
        rw [forestSize,List.length_cons]; omega

/-- With just six vertices for four children, the only exception
to three leaves is a pair of two-vertex trees and two leaves. -/
private theorem four_length (r : Run sz Emb i (t::k)) (ok : All (LongWait c M) (t::k))
    (four : sz M = 4) (lo : 10 ≤ i) (hi : i ≤ 11)
    (a : FixedRoot c [M] (fun l => All (Mono c) l ∧ l.length ≤ 4) t)
    (no : OnlyOne c M k)
    (short : i = 11 → ∀ x ∈ k, ∀ l w, x = node c l → l.Perm (M::w) →
      All (Mono c) w → w.length ≤ 4) :
    i+(t::k).length ≤ reserve := by
  obtain ⟨l,m,rfl,e,p,z⟩ := a
  have len : m.length = 4 := by
    have h := (all_cons ok).1.2
    exact Nat.le_antisymm z (Nat.le_of_not_gt fun j => h ⟨_,_,rfl,e,p,by omega⟩)
  by_cases h : ThreeTips c m
  · exact single_end r ok no lo hi e p h four short
  obtain ⟨cost,bad,tail⟩ := r.uncons
  rw [sz,perm_cost e] at cost
  change sz M+forestSize m+1 ≤ i at cost
  obtain ⟨s,f⟩ := pair_forced p len (by omega) h
  rw [List.length_cons,show i+(k.length+1)=i+1+k.length by omega]
  have rest := (all_cons ok).2
  have eq : i = 11 := by omega
  subst i
  apply twelve tail rest four
  intro t ht ne
  rcases (rest _ ht).1 with h|⟨l',w,rfl,j,y⟩|q
  · exact (ne h).elim
  · have long : 4 ≤ w.length := Nat.le_of_not_gt fun b =>
      (rest _ ht).2 ⟨_,_,rfl,j,y,by omega⟩
    have lw := Nat.le_antisymm (short rfl _ ht _ _ rfl j y) long
    rcases single_or_edges y lw with v|v
    · exact ⟨_,_,rfl,j,y,v⟩
    · exact (bad _ ht ((perm_emb _ e).trans
        ((deck_into _ _ (f w y long v)).trans (perm_emb _ j.symm)))).elim
  · exact (no _ ht q).elim

private theorem after_double (r : Run sz Emb 10 k) (ok : All (LongWait c M) k)
    (four : sz M = 4) (no : ∀ t ∈ k, ¬ Emb (Deck c M [M]) t) : 10+k.length ≤ reserve := by
  have stop (x) (p : x ∈ k) (q : FixedRoot c [M,M] (Miss c (pairLeaf c)) x) : False := by
    obtain ⟨_,_,rfl,g,_⟩ := q
    exact no _ p ((deck_into _ _ (Matches.cons (.refl _) (.nil _))).trans (perm_emb _ g.symm))
  cases k with
  | nil => simp; have := reserve_big; omega
  | cons t k =>
    rcases (all_cons ok).1.1 with rfl|⟨l,m,rfl,e,p⟩|q
    · exact close_marker r ok (by decide)
    · by_cases a : m.length ≤ 4
      · exact four_length r ok four (by decide) (by decide) ⟨_,_,rfl,e,p,a⟩
          (fun x m => stop x (List.mem_cons_of_mem _ m)) (by intro h; contradiction)
      obtain ⟨cost,bad,tail⟩ := r.uncons
      rw [sz,perm_cost e] at cost
      change sz M + forestSize m + 1 ≤ 10 at cost
      have s := length_le_size m
      have rest := (all_cons ok).2
      rw [List.length_cons,show 10+(k.length+1)=11+k.length by omega]
      cases k with
      | nil => simp; have := reserve_big; omega
      | cons x k =>
        rcases (all_cons rest).1.1 with rfl|⟨v,w,rfl,f,u⟩|q
        · exact close_marker tail rest (by decide)
        · have short (t) (h : t ∈ node c v::k) (l m) (eq : t = node c l)
              (j : l.Perm (M::m)) (q : All (Mono c) m) : m.length ≤ 4 := by
            subst t
            apply Nat.le_of_not_gt
            intro larger
            have b := fit_leaves p q (by omega) (by omega)
            exact bad _ h ((perm_emb _ e).trans ((deck_into _ _ b).trans (perm_emb _ j.symm)))
          exact four_length tail rest four (by decide) (by decide)
            ⟨_,_,rfl,f,u,short _ List.mem_cons_self _ _ rfl f u⟩
            (fun x m => stop x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
            (fun _ x m => short x (List.mem_cons_of_mem _ m))
        · exact (stop _ (List.mem_cons_of_mem _ List.mem_cons_self) q).elim
    · exact (stop _ List.mem_cons_self q).elim

theorem long_length (r : Run sz Emb 9 k) (ok : All (LongWait c M) k) (four : sz M = 4) :
    9+k.length ≤ reserve := by
  cases k with
  | nil => simp; have := reserve_big; omega
  | cons t k =>
    obtain ⟨cost,bad,tail⟩ := r.uncons
    rcases (all_cons ok).1.1 with rfl|⟨v,w,rfl,f,u⟩|⟨v,w,rfl,f,_⟩
    · exact close_marker r ok (by decide)
    · rw [sz,perm_cost f] at cost
      change sz M + forestSize w + 1 ≤ 9 at cost
      have := length_le_size w
      have len : 4 ≤ w.length := Nat.le_of_not_gt fun g =>
        (all_cons ok).1.2 ⟨_,_,rfl,f,u,by omega⟩
      have stop (x) (m : x ∈ k) (h : FixedRoot c [M] (All (Mono c)) x) : False := by
        obtain ⟨_,_,rfl,j,p⟩ := h
        have low := (all_cons ok).2 _ m
        apply bad _ m
        apply (perm_emb _ f).trans
        refine (deck_into _ _ (fit_leaves u p (by omega) ?_)).trans (perm_emb _ j.symm)
        exact Nat.le_of_not_gt fun g => low.2 ⟨_,_,rfl,j,p,by omega⟩
      have a := (all_cons ok).2
      rw [List.length_cons,show 9+(k.length+1)=10+k.length by omega]
      cases k with
      | nil => simp; have := reserve_big; omega
      | cons x k =>
        rcases (all_cons a).1.1 with rfl|p|⟨b,d,rfl,j,p,_⟩
        · exact close_marker tail a (by decide)
        · exact (stop _ List.mem_cons_self p).elim
        obtain ⟨s,no,run⟩ := tail.uncons
        rw [sz,perm_cost j] at s
        change sz M+(sz M+forestSize d)+1 ≤ 10 at s
        have := length_le_size d
        rw [List.length_cons,show 10+(k.length+1)=11+k.length by omega]
        apply double_end run (all_cons a).2
        intro t m ne
        have h := List.mem_cons_of_mem (node c b) m
        rcases (a _ h).1 with eq|g|⟨y,z,rfl,r,pl,_⟩
        · exact (ne eq).elim
        · exact (stop _ h g).elim
        · refine ⟨_,_,rfl,r,?_⟩
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro v hv
          have pos := List.length_pos_of_mem hv
          have t := fit_leaves p pl (by
            cases d with
            | nil => exact Nat.le_refl _
            | cons => rw [List.length_cons]; omega) (by omega)
          exact (no _ m ((perm_emb _ j).trans
            ((deck_into _ _ (.cons (.refl _) t)).trans (perm_emb _ r.symm)))).elim
    · rw [sz,perm_cost f] at cost
      change sz M + (sz M + forestSize w) + 1 ≤ 9 at cost
      have := length_le_size w
      have e : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst w
      rw [List.length_cons,show 9+(k.length+1)=10+k.length by omega]
      exact after_double tail (all_cons ok).2 four
        (fun x p a => bad x p ((perm_emb _ f).trans a))

theorem waiting_length (r : Run sz Emb 9 k) (ok : All (Waiting c M) k) (four : sz M = 4) :
    9+k.length ≤ peak := by
  rcases first_out (LongWait c M) k with p|⟨b,t,l,rfl,p,f⟩
  · have := long_length r p four
    have := reserve_lt; have := start_lt; omega
  have before := long_length r.split.1 p four
  have q : Few c M t := Classical.byContradiction fun e =>
    f ⟨ok _ (List.mem_append_right _ List.mem_cons_self),e⟩
  obtain ⟨v,m,rfl,g,u,d⟩ := q
  obtain ⟨cost,bad,tail⟩ := r.split.2.1.uncons
  rw [sz,perm_cost g] at cost
  change sz M + forestSize m + 1 ≤ _ at cost
  have cap : All (Capped c c M m) l := by
    intro x p
    rcases ok _ (List.mem_append_right _ (List.mem_cons_of_mem _ p)) with h|⟨s,w,rfl,j,a⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨_,_,rfl,j,a,fun e => bad _ p
        ((perm_emb _ g).trans ((deck_into _ _ e).trans (perm_emb _ j.symm)))⟩)
    · exact .inr (.inr (.inl (h.map (fun _ z => ⟨z.1,fun e =>
        z.2 ((Matches.skip (leaf c) (Matches.refl Emb.refl _)).whole e)⟩))))
  rw [List.length_append,List.length_cons,show 9+(b.length+(l.length+1)) =
    9+b.length+1+l.length by omega]
  exact capped_length tail cap u (by omega) d (by omega) (by omega)

end Phi

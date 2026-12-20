import Phi.ShortForest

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

theorem reserve_big : 1000000 ≤ reserve :=
  Nat.le_trans first_huge (Nat.le_trans first_warm (Nat.le_of_lt warm_lt))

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
  have prod : reserve+1 ≤ (reserve+1)^2 := Nat.le_self_pow (by decide) _
  have good : W ≤ overhead (2*(reserve+1)^2) := overhead_mono (by omega)
  have wp : 1 ≤ W := overhead_pos _
  have h := split_budget (y := reserve) (i := reserve) (M := 200) (v := 0) (m := 400*W+2)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega) (by omega)
  have paid := Nat.le_trans h (Nat.le_trans (F_three (by omega)) reserve_pay)
  have aux : 400*W+2 ≤ (400*W+2)*(reserve+1) := Nat.le_mul_of_pos_right _ (by omega)
  have aux' : 400*W+2+reserve ≤ (400*W+2)*(reserve+1) := by
    rw [Nat.mul_succ]; have := Nat.le_mul_of_pos_left reserve
      (show 0 < 400*W+2 by omega); omega
  change Rate Tree _ _ (1+1+(1+130*W+(1+130*W+130*W))) at g
  have bd := g.length (x := startArg) r ok lo (by omega)
  exact Nat.le_trans bd (F_le g.nf.idx θ_nf (.inl (four_limit g.nf θ_nf θ_lim f))
    (by have := wt_idx g.nf; have := g.wt; omega))

def Few (c : Color) (M : RT) :=
  FixedRoot c [M] (fun l => All (Mono c) l ∧ l.length ≤ 3)
def LongWait (c : Color) (M t : RT) := Waiting c M t ∧ ¬ Few c M t

theorem Waiting.has (p : Waiting c M t) : Emb M t := by
  rcases p with rfl|⟨k,l,rfl,f,_⟩|⟨k,l,rfl,f,_⟩
  · exact .refl _
  · exact below (f.symm.subset List.mem_cons_self)
  · exact below (f.symm.subset List.mem_cons_self)

theorem four_length (r : Run sz Emb i (t::k)) (ok : All (LongWait c M) (t::k))
    (four : sz M = 4) (lo : 9 ≤ i) (hi : i ≤ 11)
    (a : FixedRoot c [M] (fun l => All (Mono c) l ∧ l.length ≤ 4) t) :
    i+(t::k).length ≤ reserve := by
  obtain ⟨cost,bad,tail⟩ := r.uncons
  obtain ⟨l,m,rfl,e,p,z⟩ := a
  have len : m.length = 4 := by
    have h := (all_cons ok).1.2
    exact Nat.le_antisymm z (Nat.le_of_not_gt fun j => h ⟨_,_,rfl,e,p,by omega⟩)
  have s : forestSize m ≤ 6 := by
    rw [sz,perm_cost e] at cost
    change sz M+forestSize m+1 ≤ i at cost
    omega
  obtain ⟨b,u,lenb,sb,link⟩ := thin_four p len s
  have w : overhead (2+4) ≤ scale :=
    Nat.le_trans (overhead_mono (by decide : 2+4 ≤ 20)) (Nat.le_add_right _ _)
  have left := miss_bound u sb (Nat.le_of_eq lenb) (by decide) w
  have right := miss_bound (c := c) (l := pairLeaf c) (by
    have h := (all_cons (triple_mono c)).2
    exact h) (by change 2 ≤ 4; decide) (i := 2) (Nat.le_refl _) (by decide) w
  have atom : Atom γ := .op _
  obtain ⟨d,g,f⟩ := ((one_rate M 0).up V_γ).union
    ((left.fixed c [M]).union (right.fixed c [M,M]) γ_nf atom) γ_nf atom
  have mul := scale_big
  have big := first_huge
  have := first_warm
  have bd := g.length (x := warm) tail (by
    intro x hx
    obtain ⟨xv,small⟩ := (all_cons ok).2 x hx
    rcases xv with a|⟨s,w,rfl,j,v⟩|a
    · exact .inl a
    · have long : 4 ≤ w.length := Nat.le_of_not_gt (fun q => small ⟨_,_,rfl,j,v,by omega⟩)
      exact .inr (.inl ⟨_,_,rfl,j,v,fun q => bad _ hx ((perm_emb _ e).trans
        ((deck_into _ _ (link w v long q)).trans (perm_emb _ j.symm)))⟩)
    · exact .inr (.inr a)) (by omega) (by omega)
  rw [List.length_cons,show i+(k.length+1)=i+1+k.length by omega]
  exact Nat.le_trans bd (F_le g.nf.idx γ_nf (.inl (four_limit g.nf γ_nf γ_lim f))
    (by have := wt_idx g.nf; have := g.wt; omega))

private theorem close_marker (r : Run sz Emb i (M::k)) (ok : All (LongWait c M) (M::k))
    (hi : i ≤ 11) : i+(M::k).length ≤ reserve := by
  cases k with
  | nil => simp; have := reserve_big; omega
  | cons y ys => exact (r.uncons.2.1 _ List.mem_cons_self
      ((all_cons ok).2 _ List.mem_cons_self).1.has).elim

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
        · refine four_length tail rest four (by decide) (by decide) ⟨_,_,rfl,f,u,?_⟩
          apply Nat.le_of_not_gt
          intro larger
          have b := fit_leaves p u (by omega) (by omega)
          exact bad _ List.mem_cons_self
            ((perm_emb _ e).trans ((deck_into _ _ b).trans (perm_emb _ f.symm)))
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
      exact four_length r ok four (by decide) (by decide) ⟨_,_,rfl,f,u,by omega⟩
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

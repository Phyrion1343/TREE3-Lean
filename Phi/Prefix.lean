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

def Waiting (c : Color) (M t : RT) :=
  t = M ∨ FixedRoot c [M] (All (Mono c)) t ∨ FixedRoot c [M,M] (Miss c (triple c)) t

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
    (p : All (Mono c) l) (cost : forestSize l ≤ 5) (lo : 1 ≤ i) (hi : i ≤ 11) :
    i+k.length ≤ secondArg := by
  have q := miss_rate (triple_mono c) (by change 3 ≤ 5; decide)
  have n := β_nf
  have u : Atom β := .op _
  have v := (q.fixed c [M,M]).union (q.fixed c [M,leaf a]) n u
  have w := ((miss_rate p cost).fixed c [M]).union v n u
  obtain ⟨b,g,f⟩ := ((one_rate M 0).up V_β).union w n u
  have big := first_huge
  have mul := scale_big
  have d := g.length (x := first) r ok lo (by omega)
  have j := four_limit g.nf β_nf β_lim f
  exact Nat.le_trans d (F_le g.nf.idx β_nf (.inl j)
    (by have := wt_idx g.nf; have := g.wt; omega))

theorem Waiting.has (p : Waiting c M t) : Emb M t := by
  rcases p with rfl|⟨k,l,rfl,f,_⟩|⟨k,l,rfl,f,_⟩
  · exact .refl _
  · exact below (f.symm.subset List.mem_cons_self)
  · exact below (f.symm.subset List.mem_cons_self)

private theorem ready_length (r : Run sz Emb i (t::k)) (ok : All (Waiting c M) (t::k))
    (four : sz M = 4) (lo : 9 ≤ i) (hi : i ≤ 10)
    (start : t = M ∨ FixedRoot c [M] (All (Mono c)) t) :
    i+(t::k).length ≤ secondArg := by
  obtain ⟨cost,bad,tail⟩ := r.uncons
  have rest := (all_cons ok).2
  rcases start with rfl|⟨m,l,rfl,f,p⟩
  · have e : k = [] := by
      cases k with
      | nil => rfl
      | cons y ys => exact (bad _ List.mem_cons_self (rest _ List.mem_cons_self).has).elim
    rw [e,List.length_cons,List.length_nil]
    have := first_huge; have : first < secondArg := F_gt β _
    omega
  · have size : forestSize l ≤ 5 := by
      rw [sz,perm_cost f] at cost
      change sz M + forestSize l + 1 ≤ i at cost
      omega
    have cap : All (Capped c c M l) k := by
      intro x hx
      rcases rest x hx with q|⟨s,u,rfl,g,v⟩|q
      · exact .inl q
      · exact .inr (.inl ⟨_,_,rfl,g,v,fun e => bad _ hx
          ((perm_emb _ f).trans ((deck_into _ _ e).trans (perm_emb _ g.symm)))⟩)
      · exact .inr (.inr (.inl q))
    rw [List.length_cons,show i+(k.length+1) = i+1+k.length by omega]
    exact capped_length tail cap p size (by omega) (by omega)

theorem waiting_length (r : Run sz Emb 9 k) (ok : All (Waiting c M) k) (four : sz M = 4) :
    9+k.length ≤ secondArg := by
  have enough : 11 ≤ secondArg := by
    have := first_huge; have : first < secondArg := F_gt β _
    omega
  cases k with
  | nil => exact Nat.le_trans (by decide) enough
  | cons t k =>
    rcases (all_cons ok).1 with q|q|⟨m,l,rfl,f,_⟩
    · exact ready_length r ok four (by decide) (by decide) (.inl q)
    · exact ready_length r ok four (by decide) (by decide) (.inr q)
    obtain ⟨cost,bad,tail⟩ := r.uncons
    rw [sz,perm_cost f] at cost
    change sz M + (sz M + forestSize l) + 1 ≤ 9 at cost
    have z := length_le_size l
    have e : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    cases k with
    | nil => exact Nat.le_trans (by change 10 ≤ 11; decide) enough
    | cons x k =>
      have rest := (all_cons ok).2
      rw [List.length_cons,show 9+((x::k).length+1) = 10+(x::k).length by omega]
      apply ready_length tail rest four (by decide) (by decide)
      rcases (all_cons rest).1 with p|p|⟨s,u,rfl,g,_⟩
      · exact .inl p
      · exact .inr p
      have v : Emb (Deck c M [M]) (Deck c M (M::u)) := deck_into _ _ (.cons (.refl _) (.nil _))
      exact (bad _ List.mem_cons_self
        ((perm_emb _ f).trans (v.trans (perm_emb _ g.symm)))).elim

end Phi

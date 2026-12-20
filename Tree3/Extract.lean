import Tree3.Assign

namespace Tree3
open RT Comb Measure Book Grid

theorem short_outside {t : RT} {c : Color} (e : Outside c t) :
    ∃ a, Emb a t ∧ sz a ≤ 7 ∧ Outside c a := by
  by_cases sm : sz t ≤ 7
  · exact ⟨_,.refl _,sm,e⟩
  obtain ⟨a,ea,at',sa⟩ := outside_trim e (Nat.le_refl 7) (by omega)
  exact ⟨a,at',by omega,ea⟩

private theorem leaf_or_edge {c : Color} {t : RT} (h : World c t) :
    t = leaf c ∨ Emb (up c (leaf c)) t := by
  obtain ⟨d,h⟩ := h
  cases h with
  | tip => exact .inl rfl
  | stem t => exact .inr (up_iff.mpr (world_leaf ⟨_,t⟩))
  | left => exact .inr (root_emb (Matches.cons (.refl _) (.nil _)))
  | right => exact .inr (root_emb (Matches.skip _ (.refl Emb.refl _)))

private theorem force_world {c : Color} (t : RT)
    (good : ∀ a, Emb a t → sz a ≤ 5 → World c a) : World c t := by
  cases t with
  | node d l =>
    have eq : c = d := world_color (good _ (leaf_node d l) (by change 1 ≤ 5; decide))
    subst d
    have branches (x) (hx : x ∈ l) : World c x :=
      force_world x (fun a h s => good a (.down hx h) s)
    match l with
    | [] => exact ⟨0,.tip⟩
    | [x] =>
      obtain ⟨d,h⟩ := branches x (by simp)
      exact ⟨d,.stem h⟩
    | [x,y] =>
      have ex := branches x (by simp)
      have ey := branches y (by simp)
      rcases leaf_or_edge ex with rfl|h
      · obtain ⟨d,e⟩ := ey; exact ⟨d+1,.left e⟩
      rcases leaf_or_edge ey with rfl|g
      · obtain ⟨d,e⟩ := ex; exact ⟨d+1,.right e⟩
      obtain ⟨_,bad⟩ := good _ (root_emb (Matches.cons h (Matches.cons g (.nil _)))) (Nat.le_refl 5)
      cases bad
    | x::y::z::l =>
      have hx := world_leaf (branches x (by simp))
      have hy := world_leaf (branches y (by simp))
      have hz := world_leaf (branches z (by simp))
      obtain ⟨_,bad⟩ := good _ (root_emb (Matches.cons hx (.cons hy (.cons hz (.nil _)))))
        (by change 4 ≤ 5; decide)
      cases bad
termination_by sz t
decreasing_by subst_vars; exact child_lt (y := node _ _) (by assumption)

theorem short_world {t : RT} {c : Color} (e : ¬ World c t) :
    ∃ a, Emb a t ∧ sz a ≤ 5 ∧ ¬ World c a := by
  apply Classical.byContradiction
  intro no
  apply e
  exact force_world t (fun a h s => Classical.byContradiction (fun bad => no ⟨a,h,s,bad⟩))

private def duo (p : Pair) : Nums := [p.1,p.1+p.2]
private def trio (j : Nat) (p : Pair) : Nums := [j,j+p.1,j+p.1+p.2]

private theorem duo_drop {p q : Pair} (h : q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) :
    Drop (duo p) (duo q) := by
  rcases h with h|⟨e,h⟩
  · exact ⟨[],_,_,_,_,rfl,rfl,h,by simp⟩
  · exact ⟨[p.1],p.1+p.2,q.1+q.2,[],[],rfl,by simp [duo,e],by omega,by simp⟩

private theorem trio_drop (j : Nat) {p q : Pair} (h : q.1 < p.1 ∨ q.1 = p.1 ∧ q.2 < p.2) :
    Drop (trio j p) (trio j q) := by
  rcases h with h|⟨e,h⟩
  · exact ⟨[j],j+p.1,j+q.1,[j+p.1+p.2],[j+q.1+q.2],rfl,rfl,by omega,by simp⟩
  · exact ⟨[j,j+p.1],j+p.1+p.2,j+q.1+q.2,[],[],rfl,by simp [trio,e],by omega,by simp⟩

theorem extract_pair : ExtractPair := by
  intro c i t w hi tw out cnt
  obtain ⟨a,ea,sa,oa⟩ := short_outside out
  obtain ⟨f,hf,no⟩ := realize hi tw ea sa (by decide : 2 ≤ 3) cnt
  refine ⟨fun p => f (duo p),?_,?_,?_,?_⟩
  · intro p y ky e; exact oa _ ky ((hf (duo p) rfl).1.trans e)
  · intro p; have h := (hf (duo p) rfl).2.2
    simp only [duo,units_cons,units_nil] at h ⊢; omega
  · exact fun p q h => no _ _ rfl rfl (duo_drop h)
  · intro p; exact (hf (duo p) rfl).2.1

theorem extract_triple : ExtractTriple := by
  intro c i t w hi tw out cnt
  obtain ⟨a,ea,sa,oa⟩ := short_world out
  obtain ⟨f,hf,no⟩ := realize hi tw ea (by omega) (by decide : 3 ≤ 3) cnt
  have fam (j : Nat) (hj : j ≤ 1) :
      Family i (fun z => ¬ World c z) t (fun p => f (trio j p)) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro p h; exact oa (world_down h (hf (trio j p) rfl).1)
    · intro p; have h := (hf (trio j p) rfl).2.2
      simp only [trio,units_cons,units_nil] at h ⊢; omega
    · exact fun p q h => no _ _ rfl rfl (trio_drop j h)
    · intro p; exact (hf (trio j p) rfl).2.1
  refine ⟨_,_,fam 1 (by decide),fam 0 (by decide),?_⟩
  intro p q
  exact no (trio 1 p) (trio 0 q) rfl rfl
    ⟨[],1,0,[1+p.1,1+p.1+p.2],[0+q.1,0+q.1+q.2],rfl,rfl,by decide,
     by intro x hx; simp at hx; omega⟩

end Tree3

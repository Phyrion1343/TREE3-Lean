import Tree3.Closed
namespace Tree3
open RT

theorem drop_one {t : RT} (ht : 1 < sz t) :
    ∃ y, Emb y t ∧ sz y+1 = sz t := by
  cases t with
  | node c l =>
    cases l with
    | nil => simp [sz,forestSize] at ht
    | cons x l =>
      by_cases sm : sz x = 1
      · exact ⟨node c l,root_emb (Matches.skip _ (Matches.refl Emb.refl _)),
          by rw [sz,sz,forestSize,sm]; omega⟩
      · obtain ⟨y,h,e⟩ := drop_one (t := x) (by have := sz_pos x; omega)
        exact ⟨node c (y::l),root_emb (Matches.cons h (Matches.refl Emb.refl _)),
          by rw [sz,sz,forestSize,forestSize]; omega⟩
termination_by sz t
decreasing_by
  subst_vars
  simp only [sz,forestSize]
  omega

private theorem drop_forest {d : Nat} {l : List RT} (hd : d ≤ l.length)
    (h : d < forestSize l) :
    ∃ m, d ≤ m.length ∧ Matches Emb m l ∧ forestSize m+1 = forestSize l := by
  induction l generalizing d with
  | nil => simp [forestSize] at h
  | cons x l ih =>
    rw [List.length_cons] at hd
    rw [forestSize] at h ⊢
    by_cases sm : sz x = 1
    · by_cases le : d ≤ l.length
      · exact ⟨l,le,Matches.skip _ (Matches.refl Emb.refl _),by omega⟩
      · obtain ⟨m,hm,he,eq⟩ := ih (d := d-1) (by omega) (by omega)
        exact ⟨x::m,by rw [List.length_cons]; omega,Matches.cons (.refl _) he,
          by rw [forestSize]; omega⟩
    · obtain ⟨y,hy,eq⟩ := drop_one (t := x) (by have := sz_pos x; omega)
      exact ⟨y::l,hd,Matches.cons hy (Matches.refl Emb.refl _),by rw [forestSize]; omega⟩

namespace Comb
variable {c e : Color} {d : Nat} {a b : RT}

private theorem binary_size (e : Color) (a b : RT) : sz (node e [a,b]) = sz a + sz b + 1 := by
  simp only [sz,forestSize,Nat.add_zero]

private theorem fig_color (h : Fig c d (node e l)) : c = e := by cases h <;> rfl

private theorem fig_degree (h : Fig c d (node e l)) : l.length ≤ 2 := by
  cases h <;> simp

private theorem pair_right (h : Fig c d (node e [a,b])) (ha : 1 < sz a) :
    b = leaf c ∧ 0 < d ∧ Fig c (d-1) a := by
  cases h with
  | left h => simp [leaf,sz,forestSize] at ha
  | right h => exact ⟨rfl,by omega,h⟩

private def AllDrops (c : Color) (d : Nat) (x : RT) :=
  ∀ y, Emb y x → sz y+1 = sz x → Fig c d y

private theorem force_pair
    (ih : ∀ j, j < d → ∀ x, 2*j+3 < sz x → AllDrops c j x → Fig c j x)
    (h : 2*d+3 < sz (node e [a,b])) (le : sz b ≤ sz a)
    (good : AllDrops c d (node e [a,b])) : Fig c d (node e [a,b]) := by
  rw [binary_size] at h
  obtain ⟨t,ht,st⟩ := drop_one (t := a) (by omega)
  have gt := good (node e [t,b]) (root_emb (Matches.cons ht (Matches.refl Emb.refl _)))
    (by rw [binary_size,binary_size]; omega)
  have ec := fig_color gt
  subst e
  cases d with
  | zero => cases gt
  | succ d =>
    have large : 1 < sz t := by omega
    obtain ⟨rfl,_,_⟩ := pair_right gt large
    have sb : sz (leaf c) = 1 := rfl
    refine .right (ih d (by omega) a (by omega) ?_)
    intro y he sy
    have gy := good (node c [y,leaf c]) (root_emb (Matches.cons he (Matches.refl Emb.refl _)))
      (by rw [binary_size,binary_size]; omega)
    exact (pair_right gy (by omega)).2.2

/-- A minimal obstruction to a comb with d forks has at most 2*d+3 vertices. -/
private theorem force (c : Color) (d : Nat) (x : RT) (h : 2*d+3 < sz x)
    (good : AllDrops c d x) : Fig c d x := by
  induction d using Nat.strongRecOn generalizing x with
  | ind d ih =>
    cases x with
    | node e l =>
      match l with
      | [] => simp [sz,forestSize] at h
      | [a] =>
        have es : sz (node e [a]) = sz a+1 := by rw [sz,forestSize,forestSize,Nat.add_zero]
        have ga := good a (sub_up _ _) es.symm
        obtain ⟨t,ht,st⟩ := drop_one (t := a) (by omega)
        have gt := good (node e [t]) (up_iff.mpr ht)
          (by rw [es,sz,forestSize,forestSize]; omega)
        rw [← fig_color gt]
        exact .stem ga
      | [a,b] =>
        rcases Nat.le_total (sz b) (sz a) with le|le
        · exact force_pair ih h le good
        · have eq : sz (node e [b,a]) = sz (node e [a,b]) :=
            by rw [binary_size,binary_size,Nat.add_comm (sz b)]
          have gb : AllDrops c d (node e [b,a]) :=
            fun _ he hs => good _ (he.trans (swap_emb _ _ _)) (hs.trans eq)
          exact (force_pair ih (by omega) le gb).down (swap_emb _ _ _)
      | a::b::t::ts =>
        rw [sz] at h
        cases d with
        | zero =>
          obtain ⟨m,hm,emb,eq⟩ := drop_forest (l := a::b::t::ts) (d := 2)
            (by simp) (by omega)
          have small := good (node e m) (root_emb emb) (by rw [sz,sz,eq])
          cases small <;> simp at hm
        | succ d =>
          obtain ⟨m,hm,emb,eq⟩ := drop_forest (l := a::b::t::ts) (d := 3)
            (by simp) (by omega)
          have bound := fig_degree (good (node e m) (root_emb emb) (by rw [sz,sz,eq]))
          omega

theorem outside_drop (h : Outside c a) (hs : 7 < sz a) :
    ∃ b, Outside c b ∧ Emb b a ∧ sz b+1 = sz a := by
  apply Classical.byContradiction
  intro no
  apply outside_iff.mp h
  apply force c 2 a hs
  intro y he sy
  apply Classical.byContradiction
  exact fun bad => no ⟨y,outside_iff.mpr bad,he,sy⟩

theorem outside_trim {a : RT} (h : Outside c a) {n : Nat} (hn : 7 ≤ n) (hs : n ≤ sz a) :
    ∃ b, Outside c b ∧ Emb b a ∧ sz b = n := by
  by_cases e : n = sz a
  · exact ⟨a,h,.refl _,e.symm⟩
  obtain ⟨y,hy,he,sy⟩ := outside_drop h (by omega)
  obtain ⟨b,hb,be,bs⟩ := outside_trim hy hn (by omega)
  exact ⟨b,hb,be.trans he,bs⟩
termination_by sz a
decreasing_by omega

/-- A late outside tree larger than i forces a long alternative prefix. -/
theorem outside_gain {N : Nat} {u : List RT} (hn : IsTREE3 N) (hu : Run sz Emb 1 u)
    (ou : All (Outside c) u) {i : Nat} (hi : i = 1+u.length) (big : 7 ≤ i)
    (ha : Outside c a) (hs : i < sz a) (no : ∀ y ∈ u, ¬ Emb y a) :
    tower (2*i-9)+2 ≤ N+1 := by
  have pick (j : Nat) : ∃ b, Outside c b ∧ Emb b a ∧ sz b = 7+min j (i-7) :=
    outside_trim ha (by omega) (by omega)
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  have cost (j) (_ : j ≤ i-7) : sz (f j) ≤ 1+u.length := by rw [(hf j).2.2]; omega
  have bad (j k) (lt : k < j) (hj : j ≤ i-7) (e : Emb (f j) (f k)) : False := by
    have := e.size_le
    rw [(hf j).2.2,(hf k).2.2] at this
    omega
  obtain ⟨v,hv,ev,mv⟩ := Grid.descent (r := Emb) (w := sz) (i-7) f cost bad
  have both : Run sz Emb 1 (u++v) := hu.append hv (by
    intro x hx y hy e
    obtain ⟨j,_,rfl⟩ := mv _ hy
    exact no _ hx (e.trans (hf j).2.1))
  have out : All (Outside c) (u++v) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ou _ hx
    · obtain ⟨j,_,rfl⟩ := mv _ hx
      exact (hf j).1
  have len : 1+(u++v).length = 2*i-6 := by rw [List.length_append]; omega
  obtain ⟨t,ht,tt,et⟩ := two_lower c (show 5 ≤ 1+(u++v).length by omega)
  have comp := hn.compete both out t ht (fun x hx => .inl (tt x hx))
  rw [et,len,show 2*i-6-3 = 2*i-9 by omega] at comp
  exact comp

end Comb
end Tree3

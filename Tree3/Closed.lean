import Tree3.Global
import Tree3.Size

namespace Tree3.Comb
open RT
/-- A comb in an arbitrary order of child slots. -/
inductive Fig (c : Color) : Nat → RT → Prop where
  | tip {d} : Fig c d (leaf c)
  | stem {d t} (h : Fig c d t) : Fig c d (up c t)
  | left {d t} (h : Fig c d t) : Fig c (d+1) (fork c t)
  | right {d t} (h : Fig c d t) : Fig c (d+1) (node c [t,leaf c])

variable {c : Color} {d : Nat} {a b : RT}

theorem Fig.more (h : Fig c d a) : Fig c (d+1) a := by
  induction h with
  | tip => exact .tip
  | stem _ ih => exact .stem ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Fig.wrapped (i : Nat) (h : Fig c d a) : Fig c d (wrap c i a) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .stem ih

theorem line_fig (c : Color) (i : Nat) (d : Nat) : Fig c d (line c i) :=
  Fig.wrapped _ .tip
theorem one_fig (c : Color) (p : Grid.Pair) (d : Nat) : Fig c (d+1) (one c p) :=
  Fig.wrapped _ (.left (line_fig _ _ _))
theorem K_fig (h : K c a) : Fig c 2 a := by
  rcases h with ⟨x,rfl⟩|⟨p,rfl⟩|⟨i,rfl⟩
  · exact Fig.wrapped _ (.left (one_fig _ _ _))
  · exact one_fig _ _ _
  · exact line_fig _ _ _

theorem emb_leaf (h : Emb a (leaf c)) : a = leaf c := by
  cases a with
  | node e l =>
    rcases Emb.node_iff.mp h with ⟨_,ht,_⟩|⟨rfl,f,inj,_⟩
    · simp at ht
    · have hlen := slot_length f inj
      have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      rw [he]; rfl

private theorem fork_down {t : RT}
    (ih : ∀ {x}, Emb x t → Fig c d x) (h : Emb a (fork c t)) : Fig c (d+1) a := by
  cases a with
  | node e l =>
    rcases Emb.node_iff.mp h with ⟨x,hx,he⟩|⟨rfl,f,inj,sub⟩
    · simp at hx
      rcases hx with rfl|rfl
      · rw [emb_leaf he]; exact .tip
      · exact (ih he).more
    · have len := slot_length f inj
      have cases2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      match l with
      | [] => exact .tip
      | [x] =>
        have he := sub 0
        rcases cases2 (f 0) with h0|h1
        · rw [h0] at he
          have ex : x = leaf _ := emb_leaf he
          rw [ex]; exact .stem .tip
        · rw [h1] at he; exact .stem (ih he).more
      | [x,y] =>
        have hx := sub 0
        have hy := sub 1
        have ne : f 0 ≠ f 1 := fun e => absurd (inj e) (show (0 : Fin 2) ≠ 1 by decide)
        rcases cases2 (f 0) with h0|h0 <;> rcases cases2 (f 1) with h1|h1
        · exact False.elim (ne (h0.trans h1.symm))
        · rw [h0] at hx; rw [h1] at hy
          have ex : x = leaf _ := emb_leaf hx
          rw [ex]; exact .left (ih hy)
        · rw [h0] at hx; rw [h1] at hy
          have ey : y = leaf _ := emb_leaf hy
          rw [ey]; exact .right (ih hx)
        · exact False.elim (ne (h0.trans h1.symm))
      | _::_::_::_ => simp at len

theorem Fig.down (hb : Fig c d b) (h : Emb a b) : Fig c d a := by
  induction hb generalizing a with
  | tip => rw [emb_leaf h]; exact .tip
  | @stem d t _ ih =>
    cases a with
    | node e l =>
      rcases Emb.node_iff.mp h with ⟨x,hx,he⟩|⟨rfl,f,inj,sub⟩
      · rw [List.mem_singleton] at hx; subst x; exact ih he
      · have len := slot_length f inj
        match l with
        | [] => exact .tip
        | [x] =>
          have he := sub 0
          rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at he
          exact .stem (ih he)
        | _::_::_ => simp at len
  | left _ ih => exact fork_down (fun he => ih he) h
  | right _ ih => exact fork_down (fun he => ih he) (h.trans (swap_emb _ _ _))

/-- Return to the chosen orientation without changing size or comparisons. -/
def Canon (c : Color) (d : Nat) (t : RT) :=
  match d with
  | 0 => Line c t
  | 1 => Q c t
  | _+2 => K c t

private theorem tip_canon (c : Color) (d : Nat) : Canon c d (leaf c) := by
  match d with
  | 0 => exact ⟨0,rfl⟩
  | 1 => exact Or.inr ⟨0,rfl⟩
  | _+2 => exact Or.inr (Or.inr ⟨0,rfl⟩)

private theorem up_canon (h : Canon c d a) : Canon c d (up c a) := by
  have l : Line c a → Line c (up c a) := by rintro ⟨i,rfl⟩; exact ⟨i+1,rfl⟩
  have o : One c a → One c (up c a) := by rintro ⟨p,rfl⟩; exact ⟨(p.1+1,p.2),rfl⟩
  have t : Two c a → Two c (up c a) := by
    rintro ⟨x,rfl⟩; exact ⟨Grid.pt (x 0+1) (x 1,x 2),rfl⟩
  match d with
  | 0 => exact l h
  | 1 => exact Or.imp o l h
  | _+2 => exact Or.imp t (Or.imp o l) h

private theorem fork_canon (hd : d < 2) (h : Canon c d a) : Canon c (d+1) (fork c a) := by
  match d with
  | 0 =>
    obtain ⟨i,rfl⟩ := (show Line c a from h)
    exact Or.inl ⟨(0,i),rfl⟩
  | 1 =>
    rcases (show Q c a from h) with ⟨p,rfl⟩|⟨i,rfl⟩
    · exact Or.inl ⟨Grid.pt 0 p,rfl⟩
    · exact Or.inr (Or.inl ⟨(0,i),rfl⟩)
  | _+2 => omega

theorem Fig.normalize (h : Fig c d a) (hd : d ≤ 2) :
    ∃ b, Canon c d b ∧ Emb a b ∧ Emb b a := by
  induction h with
  | tip => exact ⟨_,tip_canon _ _,.refl _,.refl _⟩
  | stem _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih hd
    exact ⟨_,up_canon hb,up_iff.mpr ab,up_iff.mpr ba⟩
  | left _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih (by omega)
    exact ⟨_,fork_canon hd hb,fork_mono ab,fork_mono ba⟩
  | right _ ih =>
    obtain ⟨b,hb,ab,ba⟩ := ih (by omega)
    exact ⟨_,fork_canon hd hb,(swap_emb _ _ _).trans (fork_mono ab),
      (fork_mono ba).trans (swap_emb _ _ _)⟩

theorem outside_iff : Outside c a ↔ ¬ Fig c 2 a := by
  constructor
  · intro no h
    obtain ⟨_,hb,he,_⟩ := h.normalize (by decide)
    exact no _ hb he
  · exact fun no _ k e => no ((K_fig k).down e)

end Tree3.Comb

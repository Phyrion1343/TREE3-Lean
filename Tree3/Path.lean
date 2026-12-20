import Tree3.Brush

namespace Tree3
open RT Comb Binary Brush Grid

/-- A path with n distinguished forks. At each fork one may select any
one off-path vertex as the side leaf. Unselected vertices may be skipped. -/
inductive Forks : Nat → RT → Prop where
  | stop (x : RT) : Forks 0 x
  | step {n x y c d} (e : Emb (branch c d y) x) (rest : Forks n y) : Forks (n+1) x

private def mass (a : Color → Color → Nat) := vol (fun i => vol (a i))
private def lower (a : Color → Color → Nat) (c d : Color) :=
  fun i j => if i = c ∧ j = d then a i j - 1 else a i j

private theorem lower_mass (a : Color → Color → Nat) {c d : Color} (h : 0 < a c d) :
    mass (lower a c d)+1 = mass a := by
  rcases axes c with rfl|rfl|rfl <;> rcases axes d with rfl|rfl|rfl <;>
    simp [mass,vol,lower] <;> omega

private theorem bound_forks {n : Nat} {t : RT} (h : Forks n t) (a : Color → Color → Nat)
    (ban : ∀ c d, ¬ Emb (brush c d (a c d)) t) : n ≤ mass a := by
  induction h generalizing a with
  | stop => exact Nat.zero_le _
  | @step n x y c d e rest ih =>
    have pos : 0 < a c d := by
      apply Nat.pos_of_ne_zero
      intro eq
      apply ban c d
      rw [eq]; exact (leaf_node _ _).trans e
    have next (i j : Color) : ¬ Emb (brush i j (lower a c d i j)) y := by
      intro sub
      apply ban i j
      unfold lower at sub
      split at sub
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        rw [show a i j = (a i j-1)+1 by omega]
        exact (pair_mono (.refl _) sub).trans e
      · exact sub.trans ((pair_r _ _ _).trans e)
    have := ih _ next
    have := lower_mass a pos
    omega

theorem NoBrush.path {s n : Nat} {t : RT} (ht : NoBrush s t) (hn : Forks n t) :
    n ≤ 27*s+18 := by
  have := bound_forks hn (fun _ _ => 3*s+2) ht
  simp only [mass,vol] at this
  omega

/-- Successive color changes along a path, with a specified first color. -/
inductive Changes : Color → Nat → RT → Prop where
  | stop {x c} (h : Emb (leaf c) x) : Changes c 0 x
  | step {x y c d n} (ne : c ≠ d) (e : Emb (up c y) x) (h : Changes d n y) :
      Changes c (n+1) x

theorem Changes.head {c : Color} {n : Nat} {x : RT} (h : Changes c n x) : Emb (leaf c) x := by
  cases h with
  | stop h => exact h
  | step _ e _ => exact (leaf_node _ _).trans e

private theorem three_color : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a →
    b ≠ c → c ≠ d → b = d := by
  have aux : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a → b ≠ c → d = b ∨ d = c := by decide
  intro a b c d hab hac had hbc hcd
  exact ((aux _ _ _ _ hab hac had hbc).resolve_right (Ne.symm hcd)).symm

private theorem ternary : ∀ a b c d : Color, b ≠ a → c ≠ a → d ≠ a →
    b ≠ c → d = b ∨ d = c := by decide

theorem Changes.bound {a b c d : Color} {t : RT} {n : Nat}
    (h : Changes d n t) (nb : b ≠ a) (nc : c ≠ a)
    (no : Absent a t) (no2 : ¬ Emb (up b (leaf c)) t) : n ≤ 2 := by
  by_cases small : n ≤ 2
  · exact small
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  rw [Nat.add_comm] at hk
  subst n
  cases h with
  | @step _ y _ e _ de u h1 =>
    cases h1 with
    | @step _ z _ f _ ef v h2 =>
      cases h2 with
      | @step _ w _ g _ fg q h3 =>
        have yt := (sub_up _ _).trans u
        have zt := ((sub_up _ _).trans v).trans yt
        have wt := ((sub_up _ _).trans q).trans zt
        have da : d ≠ a := by rintro rfl; exact no ((leaf_node _ _).trans u)
        have ea : e ≠ a := by rintro rfl; exact no (((leaf_node _ _).trans v).trans yt)
        have fa : f ≠ a := by rintro rfl; exact no (((leaf_node _ _).trans q).trans zt)
        have ga : g ≠ a := by rintro rfl; exact no (h3.head.trans wt)
        have df := three_color _ _ _ _ da ea fa de ef
        have eg := three_color _ _ _ _ ea fa ga ef fg
        have zb : Emb (leaf f) z := (leaf_node _ _).trans q
        have yc : Emb (leaf e) y := (leaf_node _ _).trans v
        apply False.elim
        apply no2
        rcases ternary _ _ _ _ da ea nb de with rfl|rfl
        · rcases ternary _ _ _ _ da ea nc de with rfl|rfl
          · subst f; exact (up_iff.mpr (zb.trans ((sub_up _ _).trans v))).trans u
          · exact (up_iff.mpr yc).trans u
        · rcases ternary _ _ _ _ da ea nc de with rfl|rfl
          · subst f; exact (up_iff.mpr zb).trans (v.trans yt)
          · subst g; exact (up_iff.mpr (h3.head.trans ((sub_up _ _).trans q))).trans (v.trans yt)

/-- Size and shape bounds for the finite tree problem. -/
structure Bounded (s : Nat) (t : RT) : Prop where
  degree : FewLarge s t
  forks : ∀ n, Forks n t → n ≤ 27*s+18
  changes : ∀ c n, Changes c n t → n ≤ 2

theorem Restrictions.bounded {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, Bounded s t := by
  obtain ⟨_,_,_,nb,nc,path⟩ := h.path
  exact fun t ht => ⟨h.degree t ht,fun _ => (h.brush _ ht).path,
    fun _ _ e => e.bound nb nc (path _ ht).1 (path _ ht).2⟩

end Tree3

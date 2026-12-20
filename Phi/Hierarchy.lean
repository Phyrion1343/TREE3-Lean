import Phi.Fund

namespace Phi
open T Classical
variable {a b c : T} {x y k : Nat}

def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => iter g n (g x)

def Prev (a b : T) := NF b ∧ a = next b
theorem prev_unique (h : Prev a b) (e : Prev a c) : b = c := by
  have r : b ⊞ unit = c ⊞ unit := h.2.symm.trans e.2
  rw [comm b,comm c] at r
  exact eq_of_le (add_cancel NF.unit h.1 e.1 (Or.inr r)) (add_cancel NF.unit e.1 h.1 (Or.inr r.symm))

theorem Prev.lt (h : Prev a b) : b < a := by rw [h.2]; exact h.1.lt_next

noncomputable def step (s : Bool) (base : Nat → Nat) (a : T) (r : ∀ b, Below b a → Nat → Nat) :=
  if v : NF a then
    if e : a = Z then base else
    if h : ∃ b, Prev a b then
      fun x => iter (r h.choose h.choose_spec.lt) (x+1) x
    else fun x => r (fs s a x) (fs_spec s v ⟨e,h⟩ x).2.1 x
  else base

noncomputable def hier (s : Bool) (base : Nat → Nat) : T → Nat → Nat :=
  wf.fix (C := fun _ => Nat → Nat) (step s base)

section
variable (s : Bool) (f : Nat → Nat)

theorem hier_zero : hier s f Z = f := by
  rw [hier,WellFounded.fix_eq,step,dif_pos NF.zero,dif_pos rfl]

theorem hier_succ (h : NF a) (x) :
    hier s f (next a) x = iter (hier s f a) (x+1) x := by
  have ne : next a ≠ Z := by
    intro e
    have p := h.lt_next
    rw [e] at p
    exact nlt h.zle p
  have has : ∃ b, Prev (next a) b := ⟨a,h,rfl⟩
  have eq : has.choose = a := prev_unique has.choose_spec ⟨h,rfl⟩
  rw [hier,WellFounded.fix_eq,step,dif_pos h.next,dif_neg ne,dif_pos has]
  change iter (hier s f has.choose) (x+1) x = _
  rw [eq]; rfl

theorem hier_lim (ha : NF a) (h : Lim a) (x : Nat) :
    hier s f a x = hier s f (fs s a x) x := by
  rw [hier,WellFounded.fix_eq,step,dif_pos ha,dif_neg h.1,
      dif_neg (show ¬ ∃ b, Prev a b from h.2)]
end

theorem gain (g : Nat → Nat) (hg : ∀ n, n < g n) (i j) : j+i ≤ iter g i j := by
  induction i generalizing j with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [iter]
    exact Nat.le_trans (by have := hg j; omega) (ih _)

theorem hier_gt {s : Bool} {f : Nat → Nat} (h : ∀ x, x < f x) (a : T) (x : Nat) :
    x < hier s f a x := by
  induction a using wf.induction generalizing x with
  | h a ih =>
    by_cases v : NF a
    · by_cases e : a = Z
      · rw [e,hier_zero]; exact h x
      by_cases p : ∃ b, Prev a b
      · obtain ⟨b,hb,rfl⟩ := p
        rw [hier_succ _ _ hb]
        have := gain (hier s f b) (ih b hb.lt_next) (x+1) x
        omega
      · have l : Lim a := ⟨e,p⟩
        rw [hier_lim _ _ v l]
        exact ih _ (fs_spec s v l _).2.1 _
    · rw [hier,WellFounded.fix_eq,step,dif_neg v]
      exact h x

theorem hier_le_of {s : Bool} {f : Nat → Nat} (h : ∀ x, x < f x)
    (ha : NF a) (hb : NF b) (e : a ≤ b)
    (cover : ∀ d, NF d → Lim d → a < d → d ≤ b → a ≤ fs s d x) :
    hier s f a x ≤ hier s f b x := by
  induction b using wf.induction with
  | h b ih =>
    rcases e with lt|rfl
    · by_cases p : ∃ t, Prev b t
      · obtain ⟨t,ht,rfl⟩ := p
        have e : a ≤ t := by
          apply le_nlt
          exact fun l => nlt (next_le ht ha l) lt
        apply Nat.le_trans (ih _ ht.lt_next ht e (fun d n m k u =>
          cover d n m k (trans u (.inl ht.lt_next))))
        rw [hier_succ _ _ ht,iter]
        have := gain (hier s f t) (hier_gt h t) x (hier s f t x)
        omega
      · have l : Lim b := ⟨by rintro rfl; exact nlt ha.zle lt,p⟩
        rw [hier_lim _ _ hb l]
        have r := fs_spec s hb l x
        exact ih _ r.2.1 r.1 (cover b hb l lt (refl _))
          (fun d n m k u => cover d n m k (trans u (.inl r.2.1)))
    · exact Nat.le_refl _

/-- Conditional index comparison. Only the norm of the *smaller* index
is charged at a limit. -/
theorem hier_le {s : Bool} {f : Nat → Nat} (h : ∀ x, x < f x)
    (ha : NF a) (hb : NF b) (e : a ≤ b)
    (cost : wt a ≤ x ∨ (s = false ∧ wt a ≤ 1+3*(x+1))) :
    hier s f a x ≤ hier s f b x := by
  apply hier_le_of h ha hb e
  intro d hd l lt _
  rcases cost with le|⟨ns,le⟩
  · exact fs_covers s hd l ha lt le
  · exact fs_max hd l (by simp [ns]) ⟨ha,lt,by have := wt_pos d; omega⟩

abbrev B := S 3
abbrev V := S 0

/-- First block, including the base point B for the second block. -/
noncomputable def F := hier false Nat.succ
/-- The shifted block G(t) = F_{B+t}, with its own final diagonal. -/
noncomputable def G := hier true (F B)
noncomputable def target := G V

theorem F_gt (a x) : x < F a x := hier_gt (s := false) (f := Nat.succ) (fun _ => Nat.lt_succ_self _) a x
theorem G_gt (a x) : x < G a x := hier_gt (s := true) (F_gt B) a x

theorem F_le (ha : NF a) (hb : NF b) (e : a ≤ b) (cost : wt a ≤ 1+3*(x+1)) :
    F a x ≤ F b x :=
  hier_le (s := false) (f := Nat.succ) (fun _ => Nat.lt_succ_self _) ha hb e (.inr ⟨rfl,cost⟩)

theorem G_le (ha : NF a) (hb : NF b) (e : a ≤ b) (cost : wt a ≤ x) :
    G a x ≤ G b x :=
  hier_le (s := true) (F_gt B) ha hb e (.inl cost)

theorem G_zero : G Z = F B := hier_zero _ _
theorem target_eq (x) : target x = G (diag x) x := by
  unfold target G
  rw [hier_lim _ _ (.high _) (lim_S _),fs,if_pos (by exact ⟨rfl,rfl⟩)]

theorem F_G (ha : NF a) (e : a < B) (cost : wt a ≤ 1+3*(x+1)) (hb : NF b) :
    F a x ≤ G b x := by
  apply Nat.le_trans (F_le ha (.high _) (.inl e) cost)
  rw [← G_zero]
  cases x with
  | zero =>
    induction b using wf.induction with
    | h b ih =>
      by_cases p : b = Z
      · rw [p]; exact Nat.le_refl _
      by_cases q : ∃ t, Prev b t
      · obtain ⟨t,ht,rfl⟩ := q
        rw [G,hier_succ _ _ ht,iter,iter]
        exact ih _ ht.lt_next ht
      · have l : Lim b := ⟨p,q⟩
        rw [G,hier_lim _ _ hb l]
        have r := fs_spec true hb l 0
        exact ih _ r.2.1 r.1
  | succ x => exact G_le .zero hb hb.zle (by rw [wt_Z]; omega)

end Phi

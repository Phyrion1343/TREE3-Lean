import Phi.Power

/-! Quantitative comparison across inputs. A one-step increase of the
index and a cost allowance suffice, even at the shifted diagonal. -/
namespace Phi
open Classical
variable {g f : Nat → Nat} {x y u : Nat} {a : T} {s : Bool}

private theorem iter_sim (k : Nat) (p : ∀ i j, 4*(i+u+1) ≤ j → 4*(f i+u+1) ≤ g j)
    (b : 4*(x+u+1) ≤ y) : 4*(iter f k x+u+1) ≤ iter g k y := by
  induction k generalizing x y with
  | zero => exact b
  | succ k ih => exact ih (p _ _ b)

private theorem iter_rest (h : ∀ n, n < g n) {m n} (e : m ≤ n) (x) :
    iter g m x + (n-m) ≤ iter g n x := by
  induction m generalizing n x with
  | zero => exact gain g h n x
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simpa only [iter,Nat.succ_sub_succ_eq_sub] using ih (Nat.le_of_succ_le_succ e) (g x)

private theorem twice (h : ∀ n, n < f n) (s : Bool) (ha : NF a)
    (ne : a ≠ Z) {z : Nat} (hz : 4 ≤ z) : 2*z+1 ≤ hier s f a z := by
  have e := next_le NF.zero ha (ha.pos ne)
  have p := hier_le (s := s) h NF.zero.next ha e (x := z)
    (.inl (by have := NF.zero.next_wt; rw [wt_Z] at this; omega))
  rw [hier_succ _ _ .zero,hier_zero] at p
  have := gain f h (z+1) z
  omega

theorem simulate (s : Bool) (h : ∀ n, n < f n)
    (base : ∀ i j, 4*(i+wt Z+1) ≤ j → 4*(f i+wt Z+1) ≤ hier s f (next Z) j)
    (ha : NF a) (e : 4*(x+wt a+1) ≤ y) :
    4*(hier s f a x+wt a+1) ≤ hier s f (next a) y := by
  induction a using wf.induction generalizing x y with
  | h a ih =>
    by_cases eq : a = Z
    · subst a; rw [hier_zero]; exact base x y e
    by_cases p : ∃ b, Prev a b
    · obtain ⟨b,hb,rfl⟩ := p
      rw [hier_succ _ _ hb,hier_succ _ _ hb.next]
      have le : wt b ≤ wt (next b) := hb.pred_wt
      have t := iter_sim (f := hier s f b) (g := hier s f (next b)) (u := wt b)
        (x := x) (y := y) (x+1) (fun _ _ => ih b hb.lt_next hb) (by omega)
      have k := iter_rest (hier_gt (s := s) h (next b)) (m := x+1) (n := y+1) (by omega) y
      omega
    have lim : Lim a := ⟨eq,p⟩
    obtain ⟨hb,lt,wtb⟩ := fs_spec s ha lim x
    let H := hier s f a
    have d1 : 2*y+1 ≤ H y := twice h s ha eq (by omega)
    have d2 : 2*H y+1 ≤ H (H y) := twice h s ha eq (by omega)
    have b : 4*(hier s f (fs s a x) x+wt (fs s a x)+1) ≤ hier s f (next (fs s a x)) (H (H y)) :=
      ih _ lt hb (by omega)
    have v := hier_le (s := s) h hb.next ha (next_le hb ha lt)
      (x := H (H y)) (.inl (by have := hb.next_wt; omega))
    have q : 4*(hier s f (fs s a x) x + wt (fs s a x) + 1) ≤ H (H (H y)) :=
      Nat.le_trans b v
    have r : H (H (H y)) + (y+1-3) ≤ iter H (y+1) y :=
      iter_rest (hier_gt (s := s) h a) (m := 3) (n := y+1) (by omega) y
    rw [hier_lim _ _ ha lim,hier_succ _ _ ha]
    change _ ≤ iter H (y+1) y
    omega

theorem F_sim (ha : NF a) (e : 4*(x+wt a+1) ≤ y) :
    4*(F a x+wt a+1) ≤ F (next a) y := by
  apply simulate false (f := Nat.succ) (fun _ => Nat.lt_succ_self _) _ ha e
  intro i j b
  rw [wt_Z] at b ⊢
  rw [hier_succ _ _ .zero,hier_zero]
  have := gain Nat.succ (fun _ => Nat.lt_succ_self _) (j+1) j
  omega

theorem G_sim (ha : NF a) (e : 4*(x+wt a+1) ≤ y) :
    4*(G a x+wt a+1) ≤ G (next a) y := by
  apply simulate true (F_gt B) _ ha e
  intro i j b
  rw [hier_succ _ _ .zero,hier_zero]
  have p := F_sim (a := B) (.high _) (x := i) (y := j)
    (by rw [wt_Z] at b; rw [wt_S]; exact b)
  rw [wt_Z]
  unfold F at *
  rw [hier_succ _ _ (.high _),wt_S] at p
  exact p

theorem target_lt (e : 12*x+16 ≤ y) : target x < target y := by
  rw [target_eq,target_eq]
  have p := G_sim (diagNF x) (x := x) (y := y) (by rw [wt_diag]; omega)
  have k := G_le (diagNF x).next (diagNF y)
    (next_le (diagNF x) (diagNF y) (diag_inc (by omega))) (x := y)
    (by have t := (diagNF x).next_wt; rw [wt_diag] at t; omega)
  omega

/-- No term strictly between V and S₁ has weight one. This gives
one extra unit of budget for comparisons entirely in that interval. -/
private theorem gap_weight (h : NF a) (l : V < a) (r : a < S 1) : 2 ≤ wt a := by
  cases h with
  | zero => exact (nlt (NF.high 0).zle l).elim
  | high i =>
    cases i with
    | zero => exact (irrefl _ l).elim
    | succ i => exact (nlt (high_mono (by omega)) r).elim
  | @term xs reg n =>
    rw [wt_op]
    have := wts_len xs
    have := List.length_pos_iff.mpr (reg_ne reg)
    omega
  | @sum a b _ _ _ _ _ =>
    rw [wt_plus]
    have := wt_pos a
    omega

theorem F_gap {b} (ha : NF a) (hb : NF b) (l : V < a) (e : a ≤ b)
    (r : b < S 1) (cost : wt a ≤ 2+3*(x+1)) : F a x ≤ F b x := by
  apply hier_le_of (s := false) (f := Nat.succ) (fun _ => Nat.lt_succ_self _) ha hb e
  intro d hd lim lt u
  have := gap_weight hd (lt_trans l lt) (le_lt u r)
  exact fs_max hd lim (by simp) ⟨ha,lt,by omega⟩

end Phi

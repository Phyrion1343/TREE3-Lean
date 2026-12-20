import Phi.Trace
namespace Phi
open T Classical Tree3 Position
variable {u : T}

theorem evaluateF {a t : T} (ha : Small 3 a) (hu : Small 0 u) (ht : Small 3 t) (x) :
    Path u (t ⊞ (pow a)) x u t (F a x) := by
  induction a using wf.induction generalizing t x with
  | h a ih =>
    by_cases z : a = Z
    · subst a
      rw [F,hier_zero]
      have inc : t < t ⊞ pow Z := ht.nf.lt_next
      apply move hu (ht.add ha.pow) (.inr ⟨rfl,inc⟩)
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf

      unfold cap at *
      omega
    by_cases s : ∃ b, Prev a b
    · obtain ⟨b,p⟩ := s
      have hb := ha.sub p.1 p.lt
      obtain ⟨_,rfl⟩ := p
      have rep (n x) : Path u (t ⊞ (many b n)) x u t (iter (F b) n x) := by
        induction n generalizing x with
        | zero =>
          rw [many,ht.nf.addZ,iter]
          exact fun _ h => h
        | succ n wh =>
          rw [many,← assoc ht.nf (hb.many n).nf hb.pow.nf,iter]
          exact Path.join (ih b hb.nf.lt_next hb (ht.add (hb.many n)) _) (wh _)
      rw [F,hier_succ _ _ hb.nf]
      refine Path.join ?_ (rep (x+1) x)
      have dec := add_left_lt ht.nf (hb.many (x+1)).nf ha.pow.nf (many_lt hb ha hb.nf.lt_next _)
      apply move hu (ht.add ha.pow) (.inr ⟨rfl,dec⟩)
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have low := hb.nf.pred_wt
      have w := wt_add ht.nf (hb.many (x+1)).nf
      have s := wt_many hb (x+1)
      have extra := Nat.mul_le_mul_left (x+1) (show wt b+2 ≤ cap u (t ⊞ (pow (next b))) x + 1 by
        unfold cap; have := wt_pos u; omega)
      unfold cap at *
      omega
    · have l : Lim a := ⟨z,s⟩
      have hb := fs_spec false ha.nf l x
      have hs := ha.sub hb.1 hb.2.1
      rw [F,hier_lim _ _ ha.nf l]
      refine Path.join ?_ (ih _ hb.2.1 hs ht x)
      have dec := add_left_lt ht.nf hs.pow.nf ha.pow.nf (pow_lt hb.2.1)
      apply move hu (ht.add ha.pow) (.inr ⟨rfl,dec⟩)
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have w := wt_add ht.nf hs.pow.nf
      rw [wt_pow] at w
      have s := hb.2.2
      unfold cap at *
      omega

theorem evaluateG {a t : T} (ha : Small 0 a) (ht : Small 0 t) (x) :
    Path (t ⊞ (pow a)) Z x t Z (G a x) := by
  induction a using wf.induction generalizing t x with
  | h a ih =>
    by_cases z : a = Z
    · subst a
      rw [G_zero,F,hier_lim _ _ (.high _) (lim_S _)]
      have hb := fs_spec false (NF.high 3) (lim_S 3) x
      have hs : Small 3 (fs false B x) := ⟨hb.1,hb.2.1⟩
      have e := evaluateF hs ht (Small.zero 3) x
      rw [hs.pow.nf.Zadd] at e
      refine Path.join ?_ e
      have inc : t < t ⊞ pow Z := ht.nf.lt_next
      apply move (ht.add ha.pow) (Small.zero 3) (.inl (inc))
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have w := wt_pow (fs false B x)
      have s := hb.2.2
      rw [wt_S] at s
      unfold B at w ⊢
      unfold cap at *
      omega
    by_cases s : ∃ b, Prev a b
    · obtain ⟨b,p⟩ := s
      have hb := ha.sub p.1 p.lt
      obtain ⟨_,rfl⟩ := p
      have rep (n x) : Path (t ⊞ (many b n)) Z x t Z (iter (G b) n x) := by
        induction n generalizing x with
        | zero =>
          rw [many,ht.nf.addZ,iter]
          exact fun _ h => h
        | succ n wh =>
          rw [many,← assoc ht.nf (hb.many n).nf hb.pow.nf,iter]
          exact Path.join (ih b hb.nf.lt_next hb (ht.add (hb.many n)) _) (wh _)
      rw [G,hier_succ _ _ hb.nf]
      refine Path.join ?_ (rep (x+1) x)
      have dec := add_left_lt ht.nf (hb.many (x+1)).nf ha.pow.nf (many_lt hb ha hb.nf.lt_next _)
      apply move (ht.add ha.pow) (Small.zero 3) (.inl (dec))
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have low := hb.nf.pred_wt
      have w := wt_add ht.nf (hb.many (x+1)).nf
      have s := wt_many hb (x+1)
      have extra := Nat.mul_le_mul_left (x+1) (show wt b+2 ≤ cap (t ⊞ (pow (next b))) Z x + 1 by
        unfold cap; have := wt_pos Z; omega)
      unfold cap at *
      omega
    · have l : Lim a := ⟨z,s⟩
      have hb := fs_spec true ha.nf l x
      have hs := ha.sub hb.1 hb.2.1
      rw [G,hier_lim _ _ ha.nf l]
      refine Path.join ?_ (ih _ hb.2.1 hs ht x)
      have dec := add_left_lt ht.nf hs.pow.nf ha.pow.nf (pow_lt hb.2.1)
      apply move (ht.add ha.pow) (Small.zero 3) (.inl (dec))
      apply basic_cost (n := x) (by unfold cap; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have w := wt_add ht.nf hs.pow.nf
      rw [wt_pow] at w
      have s := hb.2.2
      unfold cap at *
      omega

theorem computation {q} (h : 2^100000 ≤ q) :
    ∃ ss z, Trace q ss z ∧ Bounds (pow (diag 3)) Z ss ∧ target 3 < z := by
  have u : Small 0 (diag 3) := ⟨diagNF _,diag_hi _ _⟩
  have p := evaluateG u (Small.zero 0) 3
  rw [u.pow.nf.Zadd,← target_eq] at p
  have hq : budget (cap (pow (diag 3)) Z 3) ≤ q := by
    apply Nat.le_trans _ h
    unfold budget cap
    rw [wt_pow,wt_diag,wt_Z]
    apply Nat.pow_le_pow_right (by decide)
    decide
  obtain ⟨ss,z,tr,g,lt⟩ := p _ (stop _ _ _) q hq
  exact ⟨_,_,tr,g,lt⟩
end Phi

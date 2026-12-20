import Phi.Free
namespace Phi
open Tree3 Position Classical

variable {x y i u v w : Nat} {a b : T} {P Q : RT → Prop} {l : List RT}

noncomputable def bump (a : T) := next (next (next a))
noncomputable def idx (a : T) := next (bump a)
theorem NF.bump (h : NF a) : NF (Phi.bump a) := h.next.next.next
theorem NF.idx (h : NF a) : NF (Phi.idx a) := h.bump.next
theorem wt_idx (h : NF a) : wt (idx a) ≤ wt a + 12 := by
  have := h.next_wt
  have := h.next.next_wt
  have := h.next.next.next_wt
  have := h.next.next.next.next_wt
  unfold idx bump
  omega

theorem step_le (ha : NF a) (hb : NF b) (l : a ≤ b) : next a ≤ next b :=
  add_le_right ha hb .unit l

theorem three_bump (ha : NF a) : three ≤ bump a := by
  have e : next Z = unit := NF.unit.Zadd
  unfold three two
  rw [← e]
  exact step_le NF.zero.next.next ha.next.next
    (step_le NF.zero.next ha.next (step_le .zero ha ha.zle))

theorem four_limit (ha : NF a) (hb : NF b) (p : Lim b) (e : a < b) :
    idx a < b :=
  p.closed hb ha.bump (p.closed hb ha.next.next
    (p.closed hb ha.next (p.closed hb ha e)))

theorem idx_base (ha : NF a) (l : a < B) : idx a < B :=
  four_limit ha (.high _) (lim_S _) l

/-- The induction only needs a weak comparison. When b = a+1 the
fourth successor of a is exactly the third successor of b. -/
theorem idx_close (ha : NF a) (hb : NF b) (lt : a < b) : idx a ≤ bump b :=
  step_le ha.next.next.next hb.next.next
    (step_le ha.next.next hb.next (step_le ha.next hb (next_le ha hb lt)))

theorem second {g : Nat → Nat} (hg : ∀ n, n < g n) (h : 1 ≤ x) :
    g (g x) ≤ iter g (x+1) x := by
  rw [iter]
  generalize g x = v
  cases x with
  | zero => contradiction
  | succ x =>
    rw [iter]
    exact Nat.le_trans (Nat.le_add_right _ _) (gain _ hg _ _)

theorem pay_three {d : Nat} (h : Rate Tree P a w) (p : 1 ≤ i)
    (start : 16*(w+i+1) ≤ x) (k : d ≤ w+i) (e : v ≤ overhead d) :
    16*(v+(i+1)+1) ≤ F three x := by
  have s := h.pos
  have t := upper_budget (M := 1) (x := x) s p (Nat.le_refl _) (by simpa using start)
    (d := d) (by simpa using k) e
  have q : i+1 ≤ 1*overhead d*(i+1) := Nat.le_mul_of_pos_left _ (by simpa using overhead_pos d)
  have f := F_three (x := x) (by omega)
  have big : 2^(2^x) ≤ 2^(2^(2^(x+1))) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self)))
  exact Nat.le_trans (by omega) (Nat.le_trans t.1 (Nat.le_trans t.2 (Nat.le_trans big f)))

theorem after_pay {d : Nat} (h : Rate Tree P a w) (p : 1 ≤ i)
    (start : 16*(w+i+1) ≤ x) (k : d ≤ w+i) (e : v ≤ overhead d) :
    16*(v+(i+1)+1) ≤ F (bump a) x := by
  exact Nat.le_trans (pay_three h p start k e)
    (F_le three_nf h.nf.bump (three_bump h.nf) (by have := three_cost; omega))

theorem Rate.length (h : Rate Tree P a w) (r : Run sz Emb i l) (ok : All P l)
    (p : 1 ≤ i) (start : 16*(w+i+1) ≤ x) : i + l.length ≤ F (idx a) x := by
  induction r generalizing P a w x with
  | nil => have := F_gt (idx a) x; simp; omega
  | @cons i t l cost avoid run ih =>
    obtain ⟨pt,pl⟩ := all_cons ok
    obtain ⟨b,v,lt,le,g⟩ := h.cut pt
    have pay := after_pay h p start (Nat.add_le_add_left cost w) le
    have k := ih g (fun y m => ⟨pl _ m,avoid _ m⟩) (by omega) pay
    have j := F_le g.nf.idx h.nf.bump (idx_close g.nf h.nf lt)
      (x := F (bump a) x) (by have := wt_idx g.nf; have := g.wt; omega)
    rw [List.length_cons,show i+(l.length+1) = i+1+l.length by omega,F,idx,hier_succ _ _ h.nf.bump]
    exact Nat.le_trans k (Nat.le_trans j (second (F_gt _) (by omega)))

theorem Rate.low (h : Rate Tree P a w) (e : a < B) (r : Run sz Emb i l) (ok : All P l)
    (p : 1 ≤ i) (start : 16*(w+i+1) ≤ x) (hb : NF b) : i + l.length ≤ G b x :=
  Nat.le_trans (h.length r ok p start) (F_G h.nf.idx (idx_base h.nf e)
    (by have := wt_idx h.nf; have := h.wt; omega) hb)

theorem first_out (P : RT → Prop) (l : List RT) :
    All P l ∨ ∃ k t m, l = k ++ t::m ∧ All P k ∧ ¬ P t := by
  induction l with
  | nil => exact .inl (by simp [All])
  | cons x l ih =>
    by_cases h : P x
    · rcases ih with u|⟨k,t,m,rfl,v,w⟩
      · exact .inl (by simp [All,h]; exact u)
      · exact .inr ⟨x::k,t,m,rfl,by simp [All,h]; exact v,w⟩
    · exact .inr ⟨[],x,l,rfl,by simp [All],h⟩

end Phi

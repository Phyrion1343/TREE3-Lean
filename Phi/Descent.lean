import Phi.Launch

/-! Each unary principal term in a decreasing rank can be charged to
the successor of its exponent. The rightmost summand is paid first. -/
namespace Phi
open Tree3 Position Classical
namespace Descent

variable {a b p q : T} {l k : List T} {x y z : Nat}

noncomputable def level : T → T
  | .mk 2 [a] => next a
  | t => t

theorem level_pow (a) : level (pow a) = next a := rfl

theorem view (h : NF p) :
    level p = p ∨ ∃ a, NF a ∧ p = pow a := by
  cases h with
  | zero => exact .inl rfl
  | high j => left; unfold S; rw [level] <;> simp
  | sum => exact .inl rfl
  | @term l r n =>
    cases l with
    | nil => cases r
    | cons a l =>
      cases l with
      | nil => exact .inr ⟨a,n _ List.mem_cons_self,rfl⟩
      | cons => exact .inl rfl

theorem info (h : NF p) : NF (level p) ∧ level p ≤ p ∧ wt (level p) ≤ wt p + 2 := by
  rcases view h with e|⟨a,n,rfl⟩
  · rw [e]; exact ⟨h,refl _,by omega⟩
  · rw [level_pow,wt_pow]
    exact ⟨n.next,next_le n h (op_lt List.mem_cons_self),by have := n.next_wt; omega⟩

theorem under (h : NF q) (s : Atom q) (e : q < pow a) :
    q ≤ a ∨ ∃ b, NF b ∧ q = pow b ∧ b < a := by
  rcases split_lt e with ⟨v,m,t⟩|⟨_,t⟩
  · have : v = a := List.mem_singleton.mp m
    exact .inl (this ▸ t)
  have r : q.tag = 2 ∧ q.args.length ≤ 1 := by
    change 2 ≤ q.tag at s
    change q.tag < 2 ∨ q.tag = 2 ∧ (q.args.length < 1 ∨
      q.args.length = 1 ∧ List.Lex Below q.args [a]) at t
    omega
  right
  cases h with
  | zero => exact (s.ne rfl).elim
  | high j => have u : 3+j = 2 := r.1; omega
  | sum => exact (show ¬ (2 ≤ 1) by decide) s |>.elim
  | @term l g n =>
    have u : l.length ≤ 1 := r.2
    have := List.length_pos_iff.mpr (reg_ne g)
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show l.length = 1 by omega)
    refine ⟨b,n _ List.mem_cons_self,rfl,lt_nle ?_⟩
    rintro (k|rfl)
    · exact nlt (.inl (pow_lt k)) e
    · exact irrefl _ e

theorem strict (h : NF q) (s : Atom q) (k : NF p) (e : q < p) :
    level q < level p := by
  rcases view k with u|⟨a,n,rfl⟩
  · rw [u]; exact le_lt (info h).2.1 e
  rw [level_pow]
  rcases under h s e with t|⟨b,m,rfl,t⟩
  · exact le_lt (trans (info h).2.1 t) n.lt_next
  · exact le_lt (next_le m n t) n.lt_next

theorem below_limit (h : NF q) (s : Atom q) (k : NF a) (lim : Lim a)
    (sum : ¬ Atom a) (e : q < pow a) : level q < a := by
  rcases under h s e with (t|rfl)|⟨b,m,rfl,t⟩
  · exact le_lt (info h).2.1 t
  · exact (sum s).elim
  · exact lim.closed k m t

/-- A bound for the result of applying the functions from right to left.
Slack is allowed at each step, so no monotonicity in the argument
of an arbitrary limit function is needed. -/
inductive Spend : List T → Nat → Nat → Prop where
  | nil {x z : Nat} (le : x ≤ z) : Spend [] x z
  | cons {p : T} {l : List T} {x y z : Nat} (tail : Spend l x y) (le : F (idx (level p)) y ≤ z) :
      Spend (p::l) x z

theorem Spend.le (h : Spend l x z) : x ≤ z := by
  induction h with
  | nil u => exact u
  | cons _ u ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_lt (F_gt _ _)) u)

theorem Spend.raise (h : Spend l x y) (e : y ≤ z) : Spend l x z := by
  cases h with
  | nil u => exact .nil (Nat.le_trans u e)
  | cons t u => exact .cons t (Nat.le_trans u e)

private theorem iter_out (g : Nat → Nat) (n x : Nat) :
    iter g (n+1) x = g (iter g n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (g x)

theorem pay (n : NF a) (lo : three ≤ a) (g : Good l)
    (sm : ∀ q ∈ l, idx (level q) ≤ a)
    (cost : ∀ q ∈ l, wt q ≤ y) (len : l.length ≤ y) (le : x ≤ y) (big : 16 ≤ y) :
    Spend l (F three x) (F (next a) y) := by
  have f := Nat.le_trans (three_mono le)
    (F_le three_nf n lo (x := y) (by have := three_cost; omega))
  rw [F,hier_succ _ _ n,iter]
  change Spend l (F three x) (iter (F a) y (F a y))
  suffices aux : ∀ i, l.length ≤ i → Spend l (F three x) (iter (F a) i (F a y)) from
    aux _ len
  clear len
  induction l with
  | nil =>
    intro i _
    exact .nil (Nat.le_trans f (Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _)))
  | cons q l ih =>
    rintro (_|i) h
    · simp at h
    rw [iter_out]
    refine .cons (ih g.tail (fun t m => sm t (List.mem_cons_of_mem _ m))
      (fun t m => cost t (List.mem_cons_of_mem _ m)) i (Nat.le_of_succ_le_succ h)) ?_
    have u := info g.head.1
    apply F_le u.1.idx n (sm _ List.mem_cons_self)
    have := wt_idx u.1
    have := cost _ List.mem_cons_self
    have := F_gt a y
    have := gain _ (F_gt a) i (F a y)
    omega

theorem replace (g : Good l) (n : NF p) (t : ∀ q ∈ l, q < p)
    (cost : ∀ q ∈ l, wt q ≤ x) (len : l.length ≤ x) (s : Spend k x y)
    (le : F (idx (level p)) y ≤ z) (big : 16 ≤ x) : Spend l (F three x) z := by
  have u := (info n).1
  have h := s.le
  refine Spend.raise (pay u.bump (three_bump u) g ?_
    (fun q m => Nat.le_trans (cost q m) h) (Nat.le_trans len h) h (by omega)) le
  intro q m
  obtain ⟨b,c⟩ := g.2 _ m
  exact idx_close (info b).1 u (strict b c n (t _ m))

theorem drop (e : List.Lex Below l k) (g : Good l) (h : Good k)
    (cost : ∀ q ∈ l, wt q ≤ x) (len : l.length ≤ x) (s : Spend k x z)
    (big : 16 ≤ x) : Spend l (F three x) z := by
  induction e generalizing z with
  | nil =>
    cases s with
    | cons u v => exact replace g h.head.1 (by simp) cost len u v big
  | @rel a l b k lt =>
    cases s with
    | cons u v =>
      refine replace g h.head.1 ?_ cost len u v big
      intro q m
      rcases List.mem_cons.mp m with rfl|m
      · exact lt
      · exact le_lt (g.low _ m) lt
  | cons _ ih =>
    cases s with
    | cons u v =>
      refine .cons (ih g.tail h.tail (fun q m => cost _ (List.mem_cons_of_mem _ m)) ?_ u) v
      simp only [List.length_cons] at len
      omega

theorem fit (h : NF a) (e : wt a + 1 ≤ x) :
    (parts a).length ≤ x ∧ ∀ q ∈ parts a, wt q ≤ x := by
  have t := h.cost
  unfold mass at t
  split at t <;> constructor
  all_goals first | omega | (intro q m; have := wts_mem m; omega)

theorem start (n : NF a) (lim : Lim a) (sum : ¬ Atom a) (lo : three < a)
    (g : Good l) (d : pack l < pow a) (len : l.length ≤ x)
    (cost : ∀ q ∈ l, wt q ≤ x) (big : 16 ≤ x) : Spend l (F three x) (F a x) := by
  cases l with
  | nil => exact .nil (F_le three_nf n (.inl lo) (by have := three_cost; omega))
  | cons p l =>
    obtain ⟨h,s⟩ := g.head
    obtain ⟨u,_,w⟩ := info h
    have b := below_limit h s n lim sum (le_lt (pack_mem List.mem_cons_self) d)
    have r := lim.closed n u.idx (four_limit u n lim b)
    have z := F_le u.idx.next n (.inl r) (x := x) (by
      have := wt_idx u
      have := u.idx.next_wt
      have := cost p List.mem_cons_self
      omega)
    refine Spend.raise (pay u.idx (.inl (le_lt (three_bump u) u.bump.lt_next))
      g ?_ cost len (Nat.le_refl _) big) z
    intro q m
    have eq : q ≤ p := by
      rcases List.mem_cons.mp m with rfl|t
      · exact refl _
      · exact g.low _ t
    rcases eq with t|rfl
    · obtain ⟨v,c⟩ := g.2 _ m
      exact .inl (le_lt (idx_close (info v).1 u (strict v c h t)) u.bump.lt_next)
    · exact refl _

end Descent
open Descent
variable {i w x z : Nat} {a b : T} {P : RT → Prop} {l : List RT}

theorem Rate.spend (h : Rate Tree P b w) (r : Run sz Emb i l) (ok : All P l)
    (p : 1 ≤ i) (cost : 16*(w+i+1) ≤ x) (s : Spend (parts b) (F three x) z) :
    i + l.length ≤ z := by
  induction r generalizing P b w x with
  | nil => have := s.le; have := F_gt three x; simp; omega
  | @cons i t l size avoid run ih =>
    obtain ⟨pt,pl⟩ := all_cons ok
    obtain ⟨a,v,lt,le,g⟩ := h.cut pt
    have pay := pay_three h p cost (Nat.add_le_add_left size w) le
    obtain ⟨len,wt⟩ := fit g.nf (x := F three x) (by have := g.wt; omega)
    have k := Descent.drop (lex_of_lt g.nf h.nf lt) g.nf.ordered h.nf.ordered wt len s (by omega)
    rw [List.length_cons,show i+(l.length+1) = i+1+l.length by omega]
    exact ih g (fun y m => ⟨pl _ m,avoid _ m⟩) (by omega) pay k

/-- The rank ceiling is ω^a, whereas the length ceiling uses F_a. -/
theorem Rate.log_length (h : Rate Tree P b w) (n : NF a) (lim : Lim a)
    (sum : ¬ Atom a) (lo : three < a) (d : b < pow a)
    (r : Run sz Emb i l) (ok : All P l) (p : 1 ≤ i) (cost : 16*(w+i+1) ≤ x) :
    i + l.length ≤ F a x := by
  obtain ⟨len,wt⟩ := fit h.nf (x := x) (by have := h.wt; omega)
  exact h.spend r ok p cost (Descent.start n lim sum lo h.nf.ordered
    (by rw [h.nf.unpack]; exact d) len wt (by omega))

end Phi

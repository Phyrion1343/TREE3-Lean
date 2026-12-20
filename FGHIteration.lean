import FGHControl
import FGHFrames

/-! Numerical and iteration lemmas for the split into a single large product
and its two residuals. There are no extra axioms about ordinal notations. -/
namespace Tree3.Position

open RT

inductive Pivot where
  | bare
  | single
  | double (t : RT)

def Pivot.make (m c : RT) : Pivot → RT
  | .bare => c
  | .single => node 0 [m,c]
  | .double t => node 0 [m,c,t]

def Pivot.blocks (v : RT) : Pivot → Prop
  | .bare | .single => False
  | .double t => ¬ Emb t v

/-- If the first non-small row does not embed into a later full row, one
of the two coordinates of that later row must avoid its forbidden object.
Only the forward implications of the canonical embeddings are needed. -/
theorem pivot_cut {m c u v : RT} (s : Pivot)
    (bad : ¬ Emb (Pivot.make m c s) (node 0 [m,u,v])) :
    ¬ Emb c u ∨ s.blocks v := by
  by_cases h : Emb c u
  · right
    cases s with
    | bare =>
      exact bad (.down (by simp [kids] : u ∈ kids (node 0 [m,u,v])) h)
    | single =>
      exact bad (root_emb (.cons (.refl _) (.cons h (.nil _))))
    | double t =>
      intro e
      exact bad (root_emb (.cons (.refl _) (.cons h (.cons e (.nil _)))))
  · exact Or.inl h

theorem overhead_mono {i j : Nat} (h : i ≤ j) : overhead i ≤ overhead j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    rw [overhead]
    have pos : 0 < 100 * (j+2)^4 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    exact Nat.le_trans (Nat.le_trans ih (Nat.le_add_left _ _))
      (Nat.le_mul_of_pos_left _ pos)

theorem overhead_extra (j : Nat) :
    100 * (1 + overhead j) ≤ overhead (j+1) := by
  rw [overhead]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem overhead_big (j : Nat) : j+1 ≤ overhead j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have := overhead_extra j
    omega

/-- After a run in the lower class ends at position i ≤ y, both substitutions
can be paid for by three powers of two. The constant 64 allows the fixed
disjoint sums and product tags. -/
theorem split_budget {y i M v m : Nat} (hy : 256 ≤ y)
    (hi : 1 ≤ i) (hiy : i ≤ y) (hm : 1 ≤ M) (hmy : M ≤ y)
    (hv : v ≤ y + 64 + 2 * overhead (2*(y+1)^2))
    (he : m ≤ 4 * M * overhead (2*(y+1)^2)) :
    16 * (v + m*(i+1) + 1) ≤ 2^(2^(2^(y+1))) := by
  let d := 2 * (y+1)^2
  have a : y+1 ≤ (y+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hd : y+1 ≤ d := by unfold d; omega
  have hr := overhead_big d
  have hs := overhead_extra d
  have hv' : v ≤ overhead (d+1) := by
    change v ≤ y+64+2*overhead d at hv
    omega
  have he' : m ≤ M*overhead (d+1) := by
    change m ≤ 4*M*overhead d at he
    rw [Nat.mul_comm 4 M, Nat.mul_assoc] at he
    exact Nat.le_trans he (Nat.mul_le_mul_left M (by omega))
  have p : M*i ≤ (y+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have sz : 16*((d+1) + M*i + 1) ≤ 2^(y+1) := by
    rw [Nat.pow_succ]
    have := double_exponent y (by omega)
    unfold d
    omega
  have b := upper_budget (w := d+1) (x := 2^(y+1))
    (by omega) hi hm sz (Nat.le_add_right _ _) hv'
  exact Nat.le_trans (Nat.mul_le_mul_left 16
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ he') _) _))
    (Nat.le_trans b.1 b.2)

def repeatFn (g : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => repeatFn g n (g x)

theorem never_shrink (g : Nat → Nat) (hg : ∀ x, x ≤ g x) (n x : Nat) :
    x ≤ repeatFn g n x := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans (hg x) (ih _)

theorem three_exponentials {g : Nat → Nat} {x : Nat} (hx : 2 ≤ x)
    (h : ∀ u, 1 ≤ u → 2^(u+1) ≤ g u) :
    2^(2^(2^(x+1))) ≤ repeatFn g (x+1) x := by
  have a := h x (by omega)
  have pos : 0 < g x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) a
  have b : 2^(2^(x+1)) ≤ g (g x) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le a)) (h _ pos)
  have pos' : 0 < g (g x) := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) b
  have c : 2^(2^(2^(x+1))) ≤ g (g (g x)) :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ_of_le b)) (h _ pos')
  have hg (n : Nat) : n ≤ g n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have bound := h (n+1) (Nat.succ_pos _)
      have : n+1+1 < 2^(n+1+1) := Nat.lt_two_pow_self
      omega
  rw [show x+1 = (x-2)+1+1+1 by omega] at c ⊢
  simp only [repeatFn]
  exact Nat.le_trans c (never_shrink g hg _ _)

/-- One tail of x+1 iterations covers the low part, the cost of two
residuals, and a recursive call at a smaller outer index. -/
theorem consume_three {g : Nat → Nat} {x i last : Nat}
    (hx : 2 ≤ x) (hg : ∀ n, n ≤ g n)
    (low : i ≤ g x) (pay : ∀ y, x ≤ y → i ≤ y → 2^(2^(2^(y+1))) ≤ g y)
    (tail : ∀ z, 2^(2^(2^(g x + 1))) ≤ z → last ≤ g z) :
    last ≤ repeatFn g (x+1) x := by
  have h := tail _ (pay (g x) (hg x) low)
  rw [show x+1 = (x-2)+1+1+1 by omega]
  simp only [repeatFn]
  exact Nat.le_trans h (never_shrink g hg _ _)

end Tree3.Position

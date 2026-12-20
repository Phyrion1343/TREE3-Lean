import Std

/-! Minimal bad sequences and finite lists. No order on the child slots is required. -/
namespace Tree3

theorem least_witness (p : Nat → Prop) (h : ∃ n, p n) :
    ∃ n, p n ∧ ∀ i, p i → n ≤ i := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i < n ∧ p i
    · obtain ⟨i,hi,hpi⟩ := e
      exact ih i hi hpi
    · exact ⟨n,hn,fun i hpi => Nat.le_of_not_gt fun hi => e ⟨i,hi,hpi⟩⟩

variable {α β : Type}

def Agree (n : Nat) (x y : Nat → α) := ∀ i, i < n → x i = y i

/-- Nested choices of finite prefixes give one compatible infinite sequence. -/
theorem branches (P : Nat → (Nat → α) → Prop) (a : ∃ x, P 0 x)
    (step : ∀ n x, P n x → ∃ y, P (n+1) y ∧ Agree n x y) :
    ∃ f, ∀ n, ∃ x, P n x ∧ Agree n x f := by
  obtain ⟨x,hx⟩ := a
  let next (n : Nat) (z : {z // P n z}) := step n z.val z.property
  let seq : ∀ n, {z // P n z} := Nat.rec ⟨x,hx⟩
    (fun n z => ⟨(next n z).choose, (next n z).choose_spec.1⟩)
  have agree (n : Nat) : Agree n (seq n).val (seq (n+1)).val :=
    (next n (seq n)).choose_spec.2
  refine ⟨fun i => (seq (i+1)).val i, fun n => ⟨_, (seq n).property, ?_⟩⟩
  intro i hi
  change (seq n).val i = (seq (i+1)).val i
  induction hi with
  | refl => rfl
  | step h ih => exact (agree _ i h).symm.trans ih

def InfBad (D : α → Prop) (r : α → α → Prop) (x : Nat → α) :=
  (∀ i, D (x i)) ∧ ∀ i j, i < j → ¬ r (x i) (x j)

def Wqo (D : α → Prop) (r : α → α → Prop) := ∀ x, ¬ InfBad D r x

theorem minimal_bad {D : α → Prop} {r : α → α → Prop} (w : α → Nat)
    (h : ∃ x, InfBad D r x) :
    ∃ x, InfBad D r x ∧ ∀ i y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i) := by
  let P (n : Nat) (x : Nat → α) := InfBad D r x ∧
    ∀ i, i < n → ∀ y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i)
  have start : ∃ x, P 0 x := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,by intro i hi; omega⟩
  have step (n : Nat) (x : Nat → α) (hx : P n x) : ∃ y, P (n+1) y ∧ Agree n x y := by
    let good (b : Nat) := ∃ y, InfBad D r y ∧ Agree n x y ∧ w (y n) = b
    obtain ⟨_,⟨y,hy,hxy,rfl⟩,small⟩ :=
      least_witness good ⟨_,x,hx.1,fun _ _ => rfl,rfl⟩
    refine ⟨y,⟨hy,?_⟩,hxy⟩
    intro i hi z hz hyz
    by_cases e : i = n
    · subst i
      exact small _ ⟨z,hz,fun j hj => (hxy j hj).trans (hyz j hj),rfl⟩
    · rw [← hxy i (by omega)]
      exact hx.2 i (by omega) z hz fun j hj => (hxy j (by omega)).trans (hyz j hj)
  obtain ⟨f,hf⟩ := branches P start step
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨x,hx,ha⟩ := hf (i+1)
    rw [← ha i (by omega)]
    exact hx.1.1 i
  · intro i j hij
    obtain ⟨x,hx,ha⟩ := hf (j+1)
    rw [← ha i (by omega), ← ha j (by omega)]
    exact hx.1.2 i j hij
  · intro i y hy hay
    obtain ⟨x,hx,ha⟩ := hf (i+1)
    rw [← ha i (by omega)]
    exact hx.2 i (by omega) y hy fun j hj => (ha j (by omega)).trans (hay j hj)

/-- Immediate parts of a minimal bad sequence form a WQO. Start the splice
at the least parent index hit by the proposed bad sequence of parts. -/
theorem parts_wqo {D : α → Prop} {r : α → α → Prop} {x : Nat → α} {w : α → Nat}
    (hx : InfBad D r x)
    (mn : ∀ i y, InfBad D r y → Agree i x y → w (x i) ≤ w (y i))
    (part : α → α → Prop)
    (sm : ∀ a b, D b → part a b → D a ∧ w a < w b ∧ ∀ z, r z a → r z b) :
    Wqo (fun a => ∃ i, part a (x i)) r := by
  intro f hf
  let Q (i : Nat) := ∃ j, part (f j) (x i)
  obtain ⟨i,hi⟩ := hf.1 0
  obtain ⟨k,⟨s,hs⟩,hmin⟩ := least_witness Q ⟨i,0,hi⟩
  let y (i : Nat) := if i < k then x i else f (s+(i-k))
  have hy : InfBad D r y := by
    constructor
    · intro j
      unfold y
      split
      · exact hx.1 _
      · obtain ⟨l,hl⟩ := hf.1 (s+(j-k))
        exact (sm _ _ (hx.1 l) hl).1
    · intro a b hab
      unfold y
      split <;> split
      · exact hx.2 _ _ hab
      · obtain ⟨l,hl⟩ := hf.1 (s+(b-k))
        have kl := hmin l ⟨_,hl⟩
        exact fun h => hx.2 a l (by omega) ((sm _ _ (hx.1 l) hl).2.2 _ h)
      · omega
      · exact hf.2 _ _ (by omega)
  have lo := mn k y hy (by intro j hj; simp [y,hj])
  simp [y] at lo
  exact Nat.not_lt_of_ge lo (sm _ _ (hx.1 k) hs).2.1

/-- Any serial relation has an infinite chain from a given starting point. -/
private theorem walk {D : α → Prop} {r : α → α → Prop}
    (a : ∃ x, D x) (step : ∀ x, D x → ∃ y, D y ∧ r x y)
    (tr : ∀ i j k, r i j → r j k → r i k) :
    ∃ f : Nat → α, (∀ i, D (f i)) ∧ ∀ i j, i < j → r (f i) (f j) := by
  obtain ⟨x,hx⟩ := a
  let seq : Nat → {y // D y} := Nat.rec ⟨x,hx⟩ fun _ z =>
    ⟨(step _ z.property).choose, (step _ z.property).choose_spec.1⟩
  have loop (i) : r (seq i).val (seq (i+1)).val := (step _ (seq i).property).choose_spec.2
  refine ⟨fun n => (seq n).val,fun n => (seq n).property,?_⟩
  intro i j h
  induction h with
  | refl => exact loop _
  | step _ ih => exact tr _ _ _ ih (loop _)

theorem subsequence {D : α → Prop} {r : α → α → Prop}
    (hw : Wqo D r) (tr : ∀ a b c, r a b → r b c → r a c)
    (f : Nat → α) (hf : ∀ i, D (f i)) :
    ∃ g : Nat → Nat, ∀ i j, i < j → g i < g j ∧ r (f (g i)) (f (g j)) := by
  classical
  let poor (i : Nat) := ∃ b, ∀ j, b ≤ j → ¬ r (f i) (f j)
  have bound : ∃ N, ∀ i, N ≤ i → ¬ poor i := by
    apply Classical.byContradiction
    intro hh
    have ub (N) : ∃ i, N ≤ i ∧ poor i := by
      apply Classical.byContradiction
      exact fun no => hh ⟨N,fun i hi hp => no ⟨i,hi,hp⟩⟩
    let cut (i : {i // poor i}) := max i.val i.property.choose
    let link (i j : {i // poor i}) := cut i ≤ j.val ∧ cut i ≤ cut j
    obtain ⟨z,_,hz⟩ := ub 0
    have step (i : {i // poor i}) (_ : True) : ∃ j, True ∧ link i j := by
      obtain ⟨j,hj,hp⟩ := ub (cut i)
      -- Increase the cutoff as needed by using the running maximum.
      exact ⟨⟨j,hp⟩,trivial,hj,Nat.le_trans hj (Nat.le_max_left _ _)⟩
    obtain ⟨g,_,hg⟩ := walk ⟨⟨z,hz⟩,trivial⟩ step (by
      intro i j k a b; exact ⟨Nat.le_trans a.2 b.1,Nat.le_trans a.2 b.2⟩)
    exact hw (fun n => f (g n).val) ⟨fun _ => hf _, fun i j hij =>
      (g i).property.choose_spec _ (Nat.le_trans (Nat.le_max_right _ _) (hg i j hij).1)⟩
  obtain ⟨N,hN⟩ := bound
  let link (i j : Nat) := i < j ∧ r (f i) (f j)
  have step (i : Nat) (hi : N ≤ i) : ∃ j, N ≤ j ∧ link i j := by
    apply Classical.byContradiction
    exact fun no => hN i hi ⟨i+1, fun j hj h => no ⟨j,by omega,hj,h⟩⟩
  obtain ⟨g,_,hg⟩ := walk ⟨N,Nat.le_refl N⟩ step (by
    intro i j k a b; exact ⟨Nat.lt_trans a.1 b.1,tr _ _ _ a.2 b.2⟩)
  exact ⟨g,hg⟩

end Tree3

import Tree3.Local
namespace Tree3.Measure
open RT Comb

def bit (P : Prop) [Decidable P] : Nat := if P then 1 else 0
theorem bit_mono {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    bit P ≤ bit Q := by unfold bit; split <;> split <;> simp_all

def pay (k n : Nat) := bit (0 < n) + bit (100*(k+1) ≤ n)
theorem pay_le (k n) : pay k n ≤ 2 := by unfold pay bit; split <;> split <;> omega
@[simp] theorem pay0 (k) : pay k 0 = 0 := by simp [pay,bit]
theorem pay_mono {m n} (k) (h : m ≤ n) : pay k m ≤ pay k n :=
  Nat.add_le_add (bit_mono (by omega)) (bit_mono (by omega))

theorem pay_add (k m n) : pay k (m+n) ≤ pay k m + pay k n := by
  by_cases a : m = 0
  · simp [a]
  by_cases b : n = 0
  · simp [b]
  have := pay_le k (m+n)
  have aux (x) (h : x ≠ 0) : 1 ≤ pay k x := by
    unfold pay bit; split <;> split <;> omega
  have := aux m a; have := aux n b; omega

/-- A run costs one, plus a bonus for crossing the threshold.
Two units at a branching vertex allow a source chain to skip that vertex. -/
def lines (k : Nat) (c : Color) (n : Nat) : RT → Nat
  | node _ [] => pay k n
  | node d [x] =>
      (if c = d then 0 else pay k n) + lines k d (if c = d then n+1 else 1) x
  | node _ (x::y::l) => pay k n + 2 +
      ((x::y::l).attach.map (fun t => lines k 0 0 t.val)).sum
termination_by t => sz t
decreasing_by
  · simp [sz,forestSize]
  · exact child_lt (y := node _ (_::_::_)) (Subtype.property _)

variable {a b : RT} {c d : Color} {l m : List RT} {n p k : Nat}

theorem lines_end (k c n d) : lines k c n (leaf d) = pay k n := by rw [leaf,lines]
theorem lines_up (k c n d a) : lines k c n (up d a) =
    (if c = d then 0 else pay k n) + lines k d (if c = d then n+1 else 1) a := by rw [up,lines]
theorem lines_branch (k c n d) (h : 2 ≤ l.length) :
    lines k c n (node d l) = pay k n + 2 + (l.map (lines k 0 0)).sum := by
  match l with
  | [] | [_] => simp at h
  | _::_::_ => simp [lines]

theorem lines_zero (k c a) : lines k c 0 a = lines k 0 0 a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines,lines]
    | [_] => simp [lines]
    | _::_::_ => rw [lines,lines]

theorem prefix_mono (k c) (a : RT) {n p : Nat} (h : n ≤ p) :
    lines k c n a ≤ lines k c p a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines,lines]; exact pay_mono _ h
    | [t] =>
      rw [lines,lines]
      by_cases e : c = d
      · simp only [e,if_true]; exact Nat.add_le_add_left (prefix_mono k d t (Nat.succ_le_succ h)) _
      · simp only [e,if_false]; exact Nat.add_le_add_right (pay_mono _ h) _
    | _::_::_ => rw [lines,lines]; have := pay_mono k h; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem prefix_bound (k c) (a : RT) (n p : Nat) :
    lines k c (n+p) a ≤ pay k n + lines k c p a := by
  cases a with
  | node d l =>
    have := pay_add k n p
    match l with
    | [] => rw [lines,lines]; omega
    | [t] =>
      rw [lines,lines]
      by_cases e : c = d
      · simp only [e,if_true,Nat.zero_add,Nat.add_assoc]
        exact prefix_bound k d t n (p+1)
      · simp only [e,if_false]; omega
    | _::_::_ => rw [lines,lines]; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem prefix_hi (k c n a) : lines k c n a ≤ pay k n + lines k 0 0 a := by
  simpa only [Nat.add_zero,lines_zero k c a] using prefix_bound k c a n 0

theorem prefix_lo (k c n a) : lines k 0 0 a ≤ lines k c n a := by
  rw [←lines_zero k c]; exact prefix_mono _ _ _ (Nat.zero_le n)

theorem child_sum {α : Type} (f : α → Nat) {x : α} {l : List α} (mem : x ∈ l) :
    f x ≤ (l.map f).sum := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]; omega

theorem skip (k c n) (mem : a ∈ kids b) : lines k c n a ≤ lines k c n b := by
  cases b with
  | node d l =>
    change a ∈ l at mem
    match l with
    | [] => contradiction
    | [t] =>
      simp at mem; subst t
      rw [lines]
      by_cases e : c = d
      · subst d; simp only [if_true,Nat.zero_add]; exact prefix_mono _ _ _ (by omega)
      · simp only [e,if_false]
        exact Nat.le_trans (prefix_hi _ _ _ _) (Nat.add_le_add_left (prefix_lo _ _ _ _) _)
    | _::_::_ =>
      rw [lines_branch _ _ _ _ (by simp)]
      have := child_sum (lines k 0 0) mem
      have := prefix_hi k c n a; omega

theorem pay_min (k c n) (a : RT) : pay k n ≤ lines k c n a := by
  cases a with
  | node d l =>
    match l with
    | [] => rw [lines]; omega
    | [x] =>
      rw [lines]
      split
      · rw [Nat.zero_add]; exact Nat.le_trans (pay_mono _ (Nat.le_succ n)) (pay_min k d (n+1) x)
      · omega
    | _::_::_ => rw [lines]; omega
termination_by sz a
decreasing_by simp [sz,forestSize]

theorem lines_mono (h : Emb a b) (k c n) : lines k c n a ≤ lines k c n b := by
  induction h generalizing c n with
  | down mem _ ih => exact Nat.le_trans (ih c n) (skip k c n mem)
  | @root d l m f inj sub ih =>
    have len := slot_length f inj
    have tot := slot_sum (l := l) (t := m) (w := lines k 0 0) (v := lines k 0 0)
      f inj (fun j => ih j 0 0)
    match l with
    | [] =>
      rw [lines]
      exact pay_min _ _ _ _
    | [x] =>
      rw [lines]
      match m with
      | [] => simp at len
      | [y] =>
        rw [lines]
        have h := ih 0 d (if c = d then n+1 else 1)
        rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at h
        exact Nat.add_le_add_left h _
      | y::z::ys =>
        rw [lines_branch _ _ _ _ (by simp)]
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at tot ⊢
        split
        · have := prefix_hi k d (n+1) x; have := pay_le k (n+1); omega
        · have := prefix_hi k d 1 x; have := pay_le k 1; omega
    | x::y::xs =>
      rw [lines_branch _ _ _ _ (by simp),lines_branch _ _ _ _ (by simp at len; omega)]
      omega

end Tree3.Measure

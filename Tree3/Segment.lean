import Std
namespace Tree3
variable {α β : Type}

/-- Budget p at the head, then p+1, p+2, ... . -/
inductive Run (w : α → Nat) (r : α → α → Prop) : Nat → List α → Prop
  | nil {p} : Run w r p []
  | cons {p a l} (cost : w a ≤ p) (avoid : ∀ b ∈ l, ¬r a b)
      (tail : Run w r (p+1) l) : Run w r p (a::l)

variable {w : α → Nat} {r : α → α → Prop} {v : β → Nat}
    {s : β → β → Prop} {p : Nat} {l t : List α} {a : α}

theorem Run.uncons (h : Run w r p (a::l)) :
    w a ≤ p ∧ (∀ b ∈ l, ¬r a b) ∧ Run w r (p+1) l := by
  cases h with | cons c b h => exact ⟨c,b,h⟩

theorem Run.pairwise (h : Run w r p l) : l.Pairwise (fun a b => ¬r a b) := by
  induction h with
  | nil => exact .nil
  | cons _ b _ ih => exact .cons b ih

theorem Run.weaken (h : Run w r p l) {q} (hp : p ≤ q) : Run w r q l := by
  induction h generalizing q with
  | nil => exact .nil
  | cons c b _ ih => exact .cons (Nat.le_trans c hp) b (ih (by omega))

theorem Run.append (h : Run w r p l) (k : Run w r (p+l.length) t)
    (cross : ∀ a ∈ l, ∀ b ∈ t, ¬r a b) : Run w r p (l++t) := by
  induction h with
  | nil => exact k
  | @cons p a l c b _ ih =>
    refine .cons c ?_ (ih (by rw [List.length_cons,show p+(l.length+1) = p+1+l.length by omega] at k; exact k)
      (fun _ ha => cross _ (List.mem_cons_of_mem _ ha)))
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact b y hy
    · exact cross a (by simp) y hy

theorem Run.split (h : Run w r p (l++t)) :
    Run w r p l ∧ Run w r (p+l.length) t ∧ ∀ a ∈ l, ∀ b ∈ t, ¬r a b := by
  refine ⟨?_,?_,(List.pairwise_append.mp h.pairwise).2.2⟩
  · induction l generalizing p with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨c,b,k⟩ := h.uncons
      exact .cons c (fun y hy => b y (List.mem_append_left _ hy)) (ih k)
  · induction l generalizing p with
    | nil => exact h
    | cons a l ih =>
      rw [List.length_cons,show p+(l.length+1) = (p+1)+l.length by omega]
      exact ih h.uncons.2.2

theorem Run.map (h : Run w r p l) (f : α → β)
    (hc : ∀ a ∈ l, v (f a) ≤ w a)
    (hr : ∀ a ∈ l, ∀ b ∈ l, s (f a) (f b) → r a b) :
    Run v s p (l.map f) := by
  induction h with
  | nil => exact .nil
  | @cons p x xs c b _ ih =>
    have ht := List.mem_cons_self (a := x) (l := xs)
    refine .cons (Nat.le_trans (hc _ ht) c) ?_ (ih
      (fun a ha => hc a (List.mem_cons_of_mem _ ha))
      (fun a ha y hy => hr _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hy)))
    intro t ht'
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ht'
    exact fun he => b y hy (hr _ ht _ (List.mem_cons_of_mem _ hy) he)

theorem Run.iff_indices : Run w r p l ↔
    (∀ i (hi : i < l.length), w l[i] ≤ p+i) ∧ l.Pairwise (fun a b => ¬ r a b) := by
  induction l generalizing p with
  | nil => simp [Run.nil]
  | cons x xs ih =>
    rw [List.pairwise_cons]
    constructor
    · intro h
      obtain ⟨c,b,k⟩ := h.uncons
      refine ⟨?_,b, k.pairwise⟩
      intro i hi
      cases i with
      | zero => exact c
      | succ i =>
        simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
          (ih.mp k).1 i (by simpa using hi)
    · rintro ⟨c,b,k⟩
      refine .cons (c 0 (by simp)) b (ih.mpr ⟨?_,k⟩)
      intro i hi
      rw [show p+1+i = p+(i+1) by omega]
      exact c (i+1) (by simpa using hi)

end Tree3

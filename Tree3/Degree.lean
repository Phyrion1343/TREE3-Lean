import Tree3.Arms

namespace Tree3
open RT Comb Binary
namespace Arms

theorem three_small {t : RT} (h : 3 ≤ sz t) : ∃ x ∈ pool 3, sz x = 3 ∧ Emb x t := by
  by_cases e : sz t = 3
  · exact ⟨_,mem_pool (Nat.le_of_eq e),e,.refl _⟩
  obtain ⟨y,hy,ey⟩ := drop_one (t := t) (by omega)
  obtain ⟨x,hx,eq,ex⟩ := three_small (t := y) (by omega)
  exact ⟨x,hx,eq,ex.trans hy⟩
termination_by sz t
decreasing_by omega

open Classical in
noncomputable def supports (x : RT) (l : List RT) :=
  l.filter (fun t => decide (sz x = 3 ∧ Emb x t))

theorem supports_match (x : RT) (n : Nat) (l : List RT)
    (hn : n ≤ (supports x l).length) : Matches Emb (List.replicate n x) l := by
  induction l generalizing n with
  | nil =>
    simp [supports] at hn
    subst n; exact Matches.nil _
  | cons a l ih =>
    classical
    by_cases ha : sz x = 3 ∧ Emb x a
    · cases n with
      | zero => exact Matches.nil _
      | succ n =>
        have e : supports x (a::l) = a::supports x l := by simp [supports,ha]
        rw [e,List.length_cons] at hn
        rw [List.replicate_succ]
        exact .cons ha.2 (ih n (by omega))
    · have e : supports x (a::l) = supports x l := by simp [supports,ha]
      rw [e] at hn
      exact .skip _ (ih n hn)

def largeChildren (l : List RT) := l.filter (fun t => decide (3 ≤ sz t))

private theorem count_union {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp,hq] <;> omega

open Classical in
private theorem count_cover (l : List RT) (s : Nat) (pool' : List RT)
    (bound : ∀ x ∈ pool', (supports x l).length ≤ s) :
    (l.filter (fun t => decide (∃ x ∈ pool', sz x = 3 ∧ Emb x t))).length ≤ pool'.length*s := by
  classical
  induction pool' with
  | nil => simp
  | cons x xs ih =>
    have h := bound _ (List.mem_cons_self)
    have le := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    let p := fun t => decide (sz x = 3 ∧ Emb x t)
    let q := fun t => decide (∃ y ∈ xs, sz y = 3 ∧ Emb y t)
    have e : (fun t => decide (∃ y ∈ x::xs, sz y = 3 ∧ Emb y t)) =
        (fun t => p t || q t) := by
      funext t; simp [p,q]
    rw [e,List.length_cons,Nat.succ_mul]
    apply Nat.le_trans (count_union l p q)
    change (supports x l).length + _ ≤ _
    exact Nat.le_trans (Nat.add_le_add h le) (Nat.le_of_eq (Nat.add_comm _ _))

theorem child_bound {l : List RT} {s : Nat} {t : RT} {γ c : Color}
    (ht : ¬ TripleAt s (fun z => ¬ Pure γ z) t)
    (e : Emb (node c l) t) :
    (largeChildren l).length ≤ 471*s := by
  classical
  have small (x) (_ : x ∈ pool 3) : (supports x l).length ≤ s := by
    by_cases sx : sz x = 3
    · apply Nat.le_of_not_gt
      intro gt
      obtain ⟨A,rfl⟩ := arm_of_three sx
      exact ht (triple γ A ((root_emb (supports_match _ s l (Nat.le_of_lt gt))).trans e))
    · have emp : supports x l = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [supports,sx])
      rw [emp]; exact Nat.zero_le _
  have e' : largeChildren l =
      l.filter (fun t => decide (∃ x ∈ pool 3, sz x = 3 ∧ Emb x t)) := by
    unfold largeChildren
    congr 1
    funext t
    by_cases h : 3 ≤ sz t
    · simp [h,three_small h]
    · have no : ¬ ∃ x ∈ pool 3, sz x = 3 ∧ Emb x t := by
        rintro ⟨x,_,eq,he⟩; have := he.size_le; omega
      simp [no,h]
  rw [e']
  have b := count_cover l s _ small
  rw [show (pool 3).length = 471 by decide +kernel] at b
  exact b

end Arms

/-- A bound at every vertex, also valid for embedded subtrees. -/
def FewLarge (s : Nat) (t : RT) := ∀ c l, Emb (node c l) t →
  (Arms.largeChildren l).length ≤ 471*s

theorem Restrictions.degree {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, FewLarge s t := by
  obtain ⟨γ,ban⟩ := h.binary
  exact fun t ht _ _ he => Arms.child_bound (ban t ht) he
end Tree3

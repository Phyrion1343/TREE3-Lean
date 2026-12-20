import Tree3.Moving
namespace Tree3.Measure
open RT Comb Book

structure Scores (v : Vec) (b u : Nat) (l : List RT) : Prop where
  size : forestSize l ≤ b + v.cost
  hi : ∀ k, (l.map (total 2 k)).sum = v.high k
  lo : ∀ k, (l.map (total 1 k)).sum = v.low k
  unary : ∀ k, (l.map (lines k 0 0)).sum = u + v.path k

variable {x : RT} {v w : Vec} {b u e d : Nat} {hh : Option Color} {l s p : List RT}

theorem Scores.nil : Scores 0 0 0 [] := ⟨Nat.le_refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem Score.singleton (h : Score v b u hh x) (sm : b < 100) : Scores v b u [x] := by
  refine ⟨by rw [forestSize,forestSize,Nat.add_zero]; exact h.size,?_,?_,?_⟩
  · simp [h.hi]
  · simp [h.lo]
  · simp [h.blank sm]

theorem Scores.add (a : Scores v b u l) (z : Scores w e d s) :
    Scores (v+w) (b+e) (u+d) (l++s) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [forest_add,Vec.add_cost]; have := a.size; have := z.size; omega
  · simp [a.hi,z.hi]
  · simp [a.lo,z.lo]
  · intro k; simp [a.unary,z.unary]; omega

theorem Score.leaf (c) : Score 0 1 0 none (Comb.leaf c) := by
  refine ⟨Nat.le_refl _,?_,?_,?_⟩
  · intro k; rw [Comb.leaf,total_node,gain_small _ _ (by simp)]; rfl
  · intro k; rw [Comb.leaf,total_node,gain_small _ _ (by simp)]; rfl
  · intro k d n _; rw [lines_end]; simp; rfl

theorem tiny_score (h : sz x ≤ 2) :
    (∀ r k, total r k x = 0) ∧ ∀ k, lines k 0 0 x = sz x - 1 := by
  cases x with
  | node c l =>
    have := length_le_size l
    rw [sz] at h
    match l with
    | [] =>
      exact ⟨fun r k => by rw [total_node,gain_small _ _ (by simp)]; rfl,
        fun k => by rw [lines,pay0]; rfl⟩
    | [a] =>
      cases a with
      | node d s =>
        have := length_le_size s
        simp only [forestSize,sz] at h
        rw [List.eq_nil_of_length_eq_zero (by omega : s.length = 0)]
        refine ⟨fun r k => ?_,fun k => ?_⟩
        · simp only [total_node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
            gain_small _ _ (by simp : [node d []].length < 100),
            gain_small _ _ (by simp : ([] : List RT).length < 100)]; rfl
        · rw [lines,lines]
          have e : pay k 1 = 1 := by unfold pay bit; split <;> split <;> omega
          simp [e,sz,forestSize]
    | _::_::_ => simp only [List.length_cons] at *; omega

theorem tiny_list (h : ∀ x ∈ l, sz x ≤ 2) : ∃ u, Scores 0 (forestSize l) u l := by
  induction l with
  | nil => exact ⟨0,.nil⟩
  | cons a l ih =>
    obtain ⟨u,ih⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    obtain ⟨zero,one⟩ := tiny_score (h a (by simp))
    refine ⟨sz a - 1 + u,by
      refine ⟨Nat.le_refl _,?_,?_,?_⟩
      · simp [zero,ih.hi]
      · simp [zero,ih.lo]
      · intro k; rw [List.map_cons,List.sum_cons,one,ih.unary,Nat.add_assoc]⟩

theorem Moving.scores (h : Moving p v l) : forestSize l ≤ v.cost ∧ ∀ k, (l.map (lines k 0 0)).sum = v.path k := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n ha _ ih =>
    obtain ⟨_,one⟩ := tiny_score ha
    have := sz_pos a
    have cases' : sz a = 1 ∨ sz a = 2 := by omega
    constructor
    · rw [forest_add,forest_sum (List.replicate _ _),times]
      have h := ih.1
      rcases cases' with he|he <;> simp [Vec.cost,Vec.put,he] at h ⊢ <;> omega
    · intro k
      rw [List.map_append,List.sum_append,times,one,ih.2]
      rcases cases' with he|he <;> simp [Vec.path,Vec.put,he] <;> omega

theorem Moving.zero (h : Moving p v l) :
    (∀ r k, (l.map (total r k)).sum = 0) := by
  induction h with
  | nil => exact fun _ _ => rfl
  | skip _ ih => exact ih
  | use n ha _ ih =>
    intro r k
    rw [List.map_append,List.sum_append,times,(tiny_score ha).1,ih,Nat.mul_zero]

theorem Moving.branch (h : Moving (pool 2) v l) (g : Scores w b u s)
    (small : s.length < 100) (large : 2 ≤ (l++s).length) (c) :
    Score (v+w) (b+1) (u+2) none (node c (l++s)) := by
  have joined := h.scores
  refine ⟨?_,?_,?_,?_⟩
  · rw [sz,forest_add,Vec.add_cost]; have := g.size; omega
  · intro k
    rw [total_node,(h.gains small k).1,List.map_append,List.sum_append,h.zero,
      Nat.zero_add,g.hi,Vec.add_high]
  · intro k
    rw [total_node,(h.gains small k).2,List.map_append,List.sum_append,h.zero,
      Nat.zero_add,g.lo,Vec.add_low]
  · intro k d n _
    rw [lines_branch _ _ _ _ large,List.map_append,List.sum_append,joined.2,g.unary,Vec.add_path]; simp; omega

end Tree3.Measure

import Tree3.Plans

namespace Tree3.Measure
open RT Comb Book Binary
variable {v : Vec} {l f g : List RT} {x : RT} {n : Nat} {q : Bool} {c : Color}

theorem take_two (e : Matches Emb f l) (many : 2 ≤ l.length) :
    ∃ g, Matches Emb f g ∧ Matches Emb g l ∧ 2 ≤ g.length ∧
         forestSize g ≤ forestSize f + 2 := by
  match f with
  | [] =>
    match l with
    | [] | [_] => simp at many
    | node a _ :: node b _ :: _ =>
      exact ⟨[leaf a,leaf b],.nil _,.cons (leaf_node _ _) (.cons (leaf_node _ _) (.nil _)),
        Nat.le_refl _,Nat.le_refl _⟩
  | [x] =>
    obtain ⟨g,_,sub⟩ := e
    let j := g 0
    let i : Fin l.length := if j.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have ne : i ≠ j := by
      intro he; have h := congrArg Fin.val he; unfold i at h; split at h <;> simp at h <;> omega
    let y := leaf (color (l.get i))
    have ey : Emb y (l.get i) := by unfold y; cases l.get i; exact leaf_node _ _
    let w : Fin 2 → Fin l.length := fun k => if k = 0 then i else j
    have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    refine ⟨[y,x],.skip _ (.refl Emb.refl _),⟨w,?_,?_⟩,Nat.le_refl _,?_⟩
    · intro a b
      rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> simp [w,ne,Ne.symm ne]
    · intro k
      rcases two k with rfl|rfl
      · exact ey
      · exact sub 0
    · simp [forestSize,y,leaf,sz]; omega
  | a::b::m => exact ⟨_,.refl Emb.refl _,e,by simp,by omega⟩

def Lift (c : Color) (f g : List RT) :=
  ∀ s, Matches Emb g s → Matches Emb f [node c s]

theorem lift_down (e : Matches Emb f [node c l]) :
    (Matches Emb f l ∧ Lift c f f) ∨
    ∃ g, Matches Emb g l ∧ forestSize g + 1 ≤ forestSize f ∧ Lift c f g := by
  rcases e.single with rfl|⟨y,rfl,he⟩
  · exact .inl ⟨.nil _,fun _ _ => .nil _⟩
  cases y with
  | node d m =>
    rcases Emb.node_iff.mp he with ⟨t,ht,et⟩|⟨rfl,em⟩
    · have aux {s : List RT} : Matches Emb [node d m] s → Matches Emb [node d m] [node c s] := by
        rintro ⟨p,_,h⟩
        exact single_match (.down (List.get_mem _ (p 0)) (h 0))
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
      exact .inl ⟨⟨fun _ => j,fun a b _ => (show ∀ a b : Fin 1, a = b by decide) a b,fun k => by
        rw [show k = 0 from (show ∀ i : Fin 1, i = 0 by decide) k]; exact et⟩,fun _ => aux⟩
    · exact .inr ⟨m,em,by simp [forestSize,sz],fun _ h => single_match (root_emb h)⟩

theorem prepare (e : Matches Emb f [node c l]) (ne : l.length ≠ 1) (n : Nat) (q : Bool) :
    ∃ g, Matches Emb g l ∧ Lift c f g ∧ weight n g ≤ weight n f q ∧
      (q = true → l = [] ∨ 2 ≤ g.length) ∧ (g = f ∨ weight n g + 2 ≤ weight n f q) := by
  cases q with
  | false =>
    rcases lift_down e with ⟨m,h⟩|⟨g,m,s,h⟩
    · exact ⟨f,m,h,Nat.le_refl _,by simp,.inl rfl⟩
    · exact ⟨g,m,h,by simp [weight]; omega,by simp,.inr (by simp [weight]; omega)⟩
  | true =>
    have base : ∃ g, Matches Emb g l ∧ forestSize g ≤ forestSize f ∧ Lift c f g := by
      rcases lift_down e with ⟨m,h⟩|⟨g,m,s,h⟩
      · exact ⟨f,m,Nat.le_refl _,h⟩
      · exact ⟨g,m,by omega,h⟩
    obtain ⟨g,m,s,h⟩ := base
    by_cases nil : l = []
    · exact ⟨g,m,h,by simp [weight]; omega,fun _ => .inl nil,.inr (by simp [weight]; omega)⟩
    have pos := List.length_pos_iff.mpr nil
    obtain ⟨a,ga,al,len,sz⟩ := take_two m (by omega)
    exact ⟨a,al,fun _ k => h _ (ga.whole k),by simp [weight]; omega,fun _ => .inr len,
      .inr (by simp [weight]; omega)⟩

theorem tiny_front (h : ∀ x ∈ l, sz x ≤ 2) : ∃ a, Front (forestSize l) a l := by
  by_cases len : l.length = 1
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    have hx := h x (by simp)
    cases x with
    | node c r =>
      have := length_le_size r
      rw [sz] at hx
      match r with
      | [] => exact ⟨none,Front.single (Score.leaf c) (by change 1 < 100; decide)⟩
      | [y] =>
        cases y with
        | node d p =>
          have := length_le_size p
          simp [forestSize,sz] at hx
          rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0)]
          exact ⟨some c,Front.single ((Score.leaf d).fixed c (by decide : 0 < 1) (by decide))
             (by change 2 < 100; decide)⟩
      | _::_::_ => simp at *; omega
  · exact ⟨none,by intro x eq; simp [eq] at len⟩

theorem Moving.empty (h : Moving l v f) (z : v.dim.n = 0) : f = [] := by
  induction h with
  | nil => rfl
  | skip _ ih => exact ih z
  | use _ _ _ _ => unfold Vec.put at z; split at z <;> simp [Vec.dim,Dim.n] at z <;> omega

theorem Scores.prepend {s : List RT} {v : Vec} {b u a : Nat} (h : Scores 0 (forestSize f) a f)
    (g : Scores v b u s) : Scores v (forestSize f+b) (a+u) (f++s) := h.add g

end Tree3.Measure

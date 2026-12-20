import Tree3.Matches

namespace Tree3

abbrev Color := Fin 3
inductive RT where
  | node (label : Color) (children : List RT)

open RT

def color : RT → Color | node c _ => c
def kids : RT → List RT | node _ l => l

mutual
def sz : RT → Nat | node _ cs => forestSize cs + 1
def forestSize : List RT → Nat
  | [] => 0
  | t::ts => sz t + forestSize ts
end

theorem sz_pos (t : RT) : 0 < sz t := by cases t; simp [sz]

theorem length_le_size (l : List RT) : l.length ≤ forestSize l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := sz_pos x
    rw [List.length_cons,forestSize]; omega

theorem child_lt {x y : RT} (h : x ∈ kids y) : sz x < sz y := by
  cases y with
  | node c l =>
    change x ∈ l at h
    rw [sz]
    induction l with
    | nil => simp at h
    | cons t ts ih =>
      rw [forestSize]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega

/-- Topological embedding. The root may descend. When roots coincide,
each child has its own target direction and can descend further there. -/
inductive Emb : RT → RT → Prop where
  | down {x y z} (hy : y ∈ kids z) (h : Emb x y) : Emb x z
  | root {c : Color} {l m : List RT} (f : Fin l.length → Fin m.length)
      (inj : Function.Injective f) (sub : ∀ i, Emb (l.get i) (m.get (f i))) :
      Emb (node c l) (node c m)

theorem Emb.refl (x : RT) : Emb x x := by
  cases x with
  | node c l =>
    refine .root id (fun _ _ h => h) (fun i => Emb.refl (l.get i))
termination_by sz x
decreasing_by exact child_lt (List.get_mem _ _)

theorem Emb.trans {x y z : RT} (h : Emb x y) (k : Emb y z) : Emb x z := by
  induction k generalizing x with
  | down hy _ ih => exact .down hy (ih h)
  | @root c l m f hf _ ih =>
    cases h with
    | down hy sub =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show _ ∈ l from hy)
      exact .down (show _ ∈ m from List.get_mem _ (f i)) (ih i sub)
    | root g hg sub =>
      exact .root (fun i => f (g i)) (fun _ _ e => hg (hf e)) (fun i => ih (g i) (sub i))

theorem Emb.node_iff {a b : Color} {l m : List RT} :
    Emb (node a l) (node b m) ↔
      (∃ t ∈ m, Emb (node a l) t) ∨ (a = b ∧ Matches Emb l m) := by
  constructor
  · intro h
    cases h with
    | down hm he => exact .inl ⟨_,hm,he⟩
    | root f inj h => exact .inr ⟨rfl,f,inj,h⟩
  · rintro (⟨t,ht,h⟩ | ⟨rfl,f,inj,h⟩)
    · exact .down ht h
    · exact .root f inj h

def colors : List Color := [0,1,2]
theorem mem_colors : ∀ c, c ∈ colors := by decide

/-- Kruskal's theorem for the three labels, specialized to this embedding. -/
theorem kruskal : Wqo (fun _ => True) Emb := by
  intro seq h
  obtain ⟨x,hx,mn⟩ := minimal_bad (D := fun _ => True) (r := Emb) sz ⟨seq,h⟩
  have sub := parts_wqo hx mn (fun a b => a ∈ kids b)
    (fun _ _ _ ha => ⟨trivial,child_lt ha,fun _ => Emb.down ha⟩)
  obtain ⟨g,hg⟩ := subsequence (finite_wqo colors mem_colors) (fun _ _ _ => Eq.trans)
    (fun i => color (x i)) (fun _ => trivial)
  apply list_wqo sub (fun _ _ _ => Emb.trans) (fun i => kids (x (g i)))
  refine ⟨fun i _ ha => ⟨g i,ha⟩,?_⟩
  intro i j hij hlist
  obtain ⟨lt,he⟩ := hg i j hij
  apply hx.2 _ _ lt
  change Matches Emb (kids (x (g i))) (kids (x (g j))) at hlist
  generalize x (g i) = a, x (g j) = b at he hlist ⊢
  cases a; cases b
  exact Emb.node_iff.mpr (.inr ⟨he,hlist⟩)

/-- All words over an explicit finite alphabet, up to the given length. -/
def words {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: l.flatMap (fun a => (words l n).map (a :: ·))

theorem mem_words {α : Type} {xs l : List α} {n : Nat}
    (h : xs.length ≤ n) (hc : ∀ x ∈ xs, x ∈ l) : xs ∈ words l n := by
  induction n generalizing xs with
  | zero => simp [List.eq_nil_of_length_eq_zero (by omega : xs.length = 0),words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x,hc x (by simp),List.mem_map.mpr ⟨xs,ih (by simpa using h)
          (fun y hy => hc y (List.mem_cons_of_mem _ hy)),rfl⟩⟩)

def pool : Nat → List RT
  | 0 => []
  | n+1 => colors.flatMap fun c => (words (pool n) n).map (node c)

theorem mem_pool {t : RT} {n : Nat} (h : sz t ≤ n) : t ∈ pool n := by
  induction n generalizing t with
  | zero => have := sz_pos t; omega
  | succ n ih =>
    cases t with
    | node c cs =>
      rw [pool]
      refine List.mem_flatMap.mpr ⟨c,mem_colors _,List.mem_map.mpr ⟨cs,mem_words ?_ ?_,rfl⟩⟩
      · rw [sz] at h; have := length_le_size cs; omega
      · intro a ha
        have := child_lt (x := a) (y := node c cs) ha
        exact ih (by omega)

end Tree3

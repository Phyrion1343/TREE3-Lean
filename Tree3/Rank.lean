import Tree3.Seed

namespace Tree3
open RT Comb

namespace Binary

def pair (c : Color) (x y : RT) : RT := node c [x,y]

def perfect (c : Color) : Nat → RT
  | 0 => leaf c
  | n+1 => pair c (perfect c n) (perfect c n)

/-- The finite monochromatic binary trees, closed under embedding. -/
def Pure (c : Color) (x : RT) := ∃ n, Emb x (perfect c n)

variable {c : Color} {x y a b : RT} {i j : Nat}

theorem pair_mono (h : Emb x y) (k : Emb a b) : Emb (pair c x a) (pair c y b) :=
  root_emb (Matches.cons h (Matches.cons k (Matches.nil _)))

theorem pair_l (c : Color) (x y : RT) : Emb x (pair c x y) :=
  .down (show x ∈ [x,y] by simp) (.refl _)

theorem pair_r (c : Color) (x y : RT) : Emb y (pair c x y) :=
  .down (show y ∈ [x,y] by simp) (.refl _)

theorem perfect_mono (c : Color) (h : i ≤ j) : Emb (perfect c i) (perfect c j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (pair_l _ _ _)

theorem Pure.down (h : Pure c y) (e : Emb x y) : Pure c x := by
  obtain ⟨n,he⟩ := h; exact ⟨n,e.trans he⟩

theorem pure_leaf (c : Color) : Pure c (leaf c) := ⟨0,.refl _⟩

theorem pure_pair (ha : Pure c a) (hb : Pure c b) : Pure c (pair c a b) := by
  obtain ⟨i,ea⟩ := ha; obtain ⟨j,eb⟩ := hb
  exact ⟨max i j+1,pair_mono (ea.trans (perfect_mono _ (Nat.le_max_left i j)))
    (eb.trans (perfect_mono _ (Nat.le_max_right i j)))⟩

theorem pure_up (ha : Pure c a) : Pure c (up c a) := by
  obtain ⟨i,ea⟩ := ha
  exact ⟨i+1,root_emb (Matches.cons ea (Matches.nil _))⟩

theorem of_world (h : World c a) : Pure c a := by
  obtain ⟨_,h⟩ := h
  induction h with
  | tip => exact pure_leaf _
  | stem _ ih => exact pure_up ih
  | left _ ih => exact pure_pair (pure_leaf _) ih
  | right _ ih => exact pure_pair ih (pure_leaf _)

/-- An embedding in some perfect tree can be shortened to height |x|. -/
theorem Pure.short (h : Pure c x) : Emb x (perfect c (sz x)) := by
  obtain ⟨n,he⟩ := h
  induction n generalizing x with
  | zero =>
    rw [emb_leaf he]
    exact perfect_mono c (Nat.zero_le _)
  | succ n ih =>
    cases x with
    | node e l =>
      rcases Emb.node_iff.mp he with ⟨t,ht,et⟩|⟨rfl,f,inj,sub⟩
      · simp at ht; subst t; exact ih et
      · let p := perfect e n
        have small (i : Fin l.length) : Emb (l.get i) (perfect e (forestSize l)) := by
          have ee := sub i
          have hmem : [p,p].get (f i) ∈ [p,p] := List.get_mem _ _
          have eq : [p,p].get (f i) = p := by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hmem
          rw [eq] at ee
          have lt := child_lt (y := node e l) (List.get_mem l i)
          rw [sz] at lt
          exact (ih ee).trans (perfect_mono _ (by omega))
        rw [sz,perfect]
        refine .root f inj ?_
        intro i
        have m := List.get_mem [perfect e (forestSize l),perfect e (forestSize l)] (f i)
        simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
        rw [m]; exact small i

/-- A witness for an uncolored perfect binary subtree of height n. -/
inductive Tall : Nat → RT → Prop where
  | zero (t : RT) : Tall 0 t
  | down {n x y} (mem : x ∈ kids y) (sub : Tall n x) : Tall n y
  | joint {n c} {l : List RT} (i j : Fin l.length) (ne : i ≠ j)
      (a : Tall n (l.get i)) (b : Tall n (l.get j)) : Tall (n+1) (node c l)

theorem Tall.lower {n : Nat} (h : Tall n x) : ∀ m, m ≤ n → Tall m x := by
  induction h with
  | zero x =>
    intro m hm
    rw [show m = 0 by omega]; exact .zero _
  | down mem _ ih => exact fun m hm => .down mem (ih m hm)
  | joint i j ne _ _ ia ib =>
    intro m hm
    cases m with
    | zero => exact .zero _
    | succ m => exact .joint i j ne (ia m (by omega)) (ib m (by omega))

theorem Tall.mono {n : Nat} (h : Tall n x) (e : Emb x y) : Tall n y := by
  induction e generalizing n with
  | down mem _ ih => exact .down mem (ih h)
  | @root c l m f inj _ ih =>
    cases h with
    | zero => exact .zero _
    | down mem ht =>
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show _ ∈ l from mem)
      exact .down (List.get_mem m (f i)) (ih i ht)
    | joint i j ne a b =>
      exact .joint (f i) (f j) (fun h => ne (inj h)) (ih i a) (ih j b)

private theorem join_perfect {n : Nat} {l : List RT} {i j : Fin l.length} (ne : i ≠ j)
    (a : Emb (perfect c n) (l.get i)) (b : Emb (perfect c n) (l.get j)) :
    Emb (perfect c (n+1)) (node c l) := by
  let f (k : Fin 2) := if k = 0 then i else j
  have two : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine .root f ?_ ?_
  · intro s t
    rcases two s with rfl|rfl <;> rcases two t with rfl|rfl <;> simp [f,ne,Ne.symm ne]
  · intro k
    rcases two k with rfl|rfl
    · exact a
    · exact b

/-- Pigeonhole for perfect binary subtrees. At a fork of color c spend
one unit of the c budget in both directions. If either direction succeeds
in another color it suffices alone. No bound on color changes is used. -/
theorem Tall.colored {n : Nat} (h : Tall n x) (v : Grid.Pt) (hv : Grid.vol v = n) :
    ∃ c, Emb (perfect c (v c)) x := by
  induction h generalizing v with
  | zero x =>
    cases x with
    | node c l =>
      have z : v c = 0 := by
        unfold Grid.vol at hv; rcases Grid.axes c with rfl|rfl|rfl <;> omega
      exact ⟨c,by rw [z]; exact leaf_node _ _⟩
  | down mem _ ih =>
    obtain ⟨c,hc⟩ := ih v hv
    exact ⟨c,.down mem hc⟩
  | @joint n c l i j ne _ _ ia ib =>
    by_cases z : v c = 0
    · exact ⟨c,by rw [z]; exact leaf_node _ _⟩
    let w : Grid.Pt := fun d => if d = c then v d-1 else v d
    have hw : Grid.vol w = n := by
      unfold w Grid.vol
      unfold Grid.vol at hv
      rcases Grid.axes c with rfl|rfl|rfl <;> simp <;> omega
    obtain ⟨p,hp⟩ := ia w hw
    obtain ⟨q,hq⟩ := ib w hw
    by_cases pc : p = c
    · subst p
      by_cases qc : q = c
      · subst q
        have e : v c = w c + 1 := by simp [w]; omega
        exact ⟨c,by rw [e]; exact join_perfect ne hp hq⟩
      · rw [show w q = v q by simp [w,qc]] at hq
        exact ⟨q,.down (List.get_mem _ _) hq⟩
    · rw [show w p = v p by simp [w,pc]] at hp
      exact ⟨p,.down (List.get_mem _ _) hp⟩

theorem rank_bound {t : Nat} (ban : ∀ c, ∃ y, Pure c y ∧ sz y ≤ t ∧ ¬ Emb y x) :
    ¬ Tall (3*t) x := by
  intro h
  obtain ⟨c,e⟩ := h.colored (fun _ => t) (by change t+t+t = 3*t; omega)
  obtain ⟨y,hy,le,no⟩ := ban c
  exact no (hy.short.trans ((perfect_mono c le).trans e))

end Binary
end Tree3

import Tree3.Marker
namespace Tree3.Binary
open Comb RT

variable {r : Nat} {c : Color} {x y : RT} {l m : List RT}

private theorem match_swap (x y : RT) (l : List RT) :
    Matches Emb (y::x::l) (x::y::l) := by
  let f : Fin (l.length+2) → Fin (l.length+2) :=
    Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))
  refine ⟨f,?_,?_⟩
  · have inv (i) : f (f i) = i := by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => induction i using Fin.cases <;> rfl
    exact fun i j h => (inv i).symm.trans ((congrArg f h).trans (inv j))
  · intro i
    induction i using Fin.cases with
    | zero => exact .refl _
    | succ i => induction i using Fin.cases <;> exact .refl _

theorem perm_matches (h : l.Perm m) : Matches Emb l m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ ih => exact .cons (.refl _) ih
  | swap => exact match_swap _ _ _
  | trans _ _ ih ik => exact Matches.trans (r := Emb) (fun _ _ _ => Emb.trans) ih ik

theorem perm_emb (c : Color) (h : l.Perm m) : Emb (node c l) (node c m) :=
  root_emb (perm_matches h)

theorem perm_size (c : Color) (h : l.Perm m) : sz (node c l) = sz (node c m) :=
  Nat.le_antisymm (perm_emb c h).size_le (perm_emb c h.symm).size_le

private theorem split_heavy (l : List RT) (r : Nat) :
    Light r l ∨ (∃ x xs, l.Perm (x::xs) ∧ Tall r x ∧ Light r xs) ∨
      ∃ i j, i ≠ j ∧ Tall r (l.get i) ∧ Tall r (l.get j) := by
  induction l with
  | nil => exact .inl (by simp [Light])
  | cons a l ih =>
    by_cases h : Tall r a
    · by_cases e : Light r l
      · exact .inr (.inl ⟨a,l,.refl _,h,e⟩)
      · have ex : ∃ x ∈ l, Tall r x := by
          apply Classical.byContradiction
          exact fun no => e fun x hx ht => no ⟨x,hx,ht⟩
        obtain ⟨x,hx,ht⟩ := ex
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
        exact .inr (.inr ⟨0,i.succ,Ne.symm (Fin.succ_ne_zero _),h,ht⟩)
    · have add (s : List RT) (h' : Light r s) : Light r (a::s) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact h
        · exact h' x hx
      rcases ih with hl|⟨x,xs,hp,ht,hs⟩|⟨i,j,ne,u,v⟩
      · exact .inl (add _ hl)
      · exact .inr (.inl ⟨x,a::xs,(hp.cons a).trans (.swap x a xs),ht,add _ hs⟩)
      · exact .inr (.inr ⟨i.succ,j.succ,fun e => ne (Fin.succ_inj.mp e),u,v⟩)

def factor (r : Nat) := 100*2^(4*r)

/-- Encoding invariant at a fixed source rank limit. -/
structure Codec (c : Color) (r : Nat) where
  f : RT → RT
  pure : ∀ x, ¬ Tall r x → Pure c (f x)
  rank : ∀ x, ¬ Tall r x → Rank (4*r) (f x)
  size : ∀ x, ¬ Tall r x → sz (f x) ≤ factor r * sz x
  reflect : ∀ x y, ¬ Tall r x → ¬ Tall r y → Emb (f x) (f y) → Emb x y

variable (E : Codec c r)

theorem Codec.light (h : Light r l) : Light (4*r+1) (l.map E.f) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact (E.rank _ (h _ ht)).2

theorem Codec.all_pure (h : Light r l) : All (Pure c) (l.map E.f) := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact E.pure _ (h _ ht)

theorem Codec.all_size (h : Light r l) : forestSize (l.map E.f) ≤ factor r * forestSize l := by
  induction l with
  | nil => simp [forestSize]
  | cons a l ih =>
    rw [List.map_cons,forestSize,forestSize,Nat.mul_add]
    exact Nat.add_le_add (E.size _ (h _ (by simp))) (ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)))

theorem Codec.recover (hl : Light r l) (hm : Light r m)
    (h : Matches Emb (l.map E.f) (m.map E.f)) : Matches Emb l m := by
  obtain ⟨f,inj,he⟩ := h
  let g (i : Fin l.length) : Fin m.length :=
    (f (i.cast (List.length_map E.f).symm)).cast (List.length_map E.f)
  refine ⟨g,?_,?_⟩
  · intro i j hij
    have eq := inj (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val hij))
    have ev := congrArg Fin.val eq
    exact Fin.ext ev
  · intro i
    apply E.reflect _ _ (hl _ (List.get_mem _ _)) (hm _ (List.get_mem _ _))
    have e := he (i.cast (List.length_map E.f).symm)
    simp only [List.get_eq_getElem,List.getElem_map] at e
    exact e

/-- The nonempty main table. Rearranging the children to put the heavy
one first is an implementation choice, justified in both directions. -/
inductive Spine {c : Color} {r : Nat} (E : Codec c r) : RT → RT → Prop where
  | last {a l} (hl : Light r l) :
      Spine E (node a l)
        (link c (4*r) a (l.map E.f) (perfect c (4*r+4)))
  | more {a l t x z} (hp : l.Perm (x::t)) (ht : Light r t) (rest : Spine E x z) :
      Spine E (node a l) (link c (4*r) a (t.map E.f) z)

theorem spine_exists (t : RT) (ht : ¬ Tall (r+1) t) : ∃ z, Spine E t z := by
  cases t with
  | node a l =>
    rcases split_heavy l r with hl|⟨x,t,hp,_,hs⟩|⟨i,j,ne,u,v⟩
    · exact ⟨_,.last hl⟩
    · have mem : x ∈ l := hp.mem_iff.mpr (by simp)
      obtain ⟨z,hz⟩ := spine_exists x (fun h => ht (.down mem h))
      exact ⟨_,.more hp hs hz⟩
    · exact False.elim (ht (.joint i j ne u v))
termination_by sz t
decreasing_by subst_vars; exact child_lt mem

end Tree3.Binary

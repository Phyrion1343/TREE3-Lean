import Tree3.Wqo

/-!
A lexicographic path order for ordinal terms. Head symbols use their
index and arity. Siblings are ordered in terms, unordered in TREE.
-/
namespace Phi

inductive T where
  | mk (tag : Nat) (args : List T)

open T
def T.args : T → List T | mk _ a => a
def T.tag : T → Nat | mk n _ => n

def Heads (r : T → T → Prop) (x y : T) :=
  x.tag < y.tag ∨ (x.tag = y.tag ∧ (x.args.length < y.args.length ∨
    (x.args.length = y.args.length ∧ List.Lex r x.args y.args)))

inductive Below : T → T → Prop where
  | edge {x y : T} (mem : x ∈ y.args) : Below x y
  | sub {x y z : T} (mem : y ∈ z.args) (lt : Below x y) : Below x z
  | top {x y : T} (dom : ∀ u ∈ x.args, Below u y)
      (r : T → T → Prop) (h : Heads r x y)
      (ok : ∀ a ∈ x.args, ∀ b ∈ y.args, r a b → Below a b) : Below x y

instance : LT T := ⟨Below⟩
instance : LE T := ⟨fun a b => a < b ∨ a = b⟩

variable {a b c : T} {xs ys zs : List T}

theorem lighter (h : a ∈ b.args) : sizeOf a < sizeOf b := by
  cases b with
  | mk n l =>
    change a ∈ l at h
    have := List.sizeOf_lt_of_mem h
    simp only [T.mk.sizeOf_spec]
    omega

theorem lex_map {r s : T → T → Prop}
    (h : List.Lex r xs ys) (f : ∀ x ∈ xs, ∀ y ∈ ys, r x y → s x y) :
    List.Lex s xs ys := by
  induction h with
  | nil => exact .nil
  | rel e => exact .rel (f _ List.mem_cons_self _ List.mem_cons_self e)
  | cons _ ih => exact .cons (ih fun x hx y hy => f x (by simp [hx]) y (by simp [hy]))

theorem Below.root (dom : ∀ u ∈ a.args, u < b) (h : Heads Below a b) : a < b :=
  Below.top dom Below h fun _ _ _ _ e => e

theorem split_lt (h : a < b) :
    (∃ v ∈ b.args, a ≤ v) ∨ ((∀ u ∈ a.args, u < b) ∧ Heads Below a b) := by
  cases h with
  | edge m => exact .inl ⟨_,m,.inr rfl⟩
  | sub m e => exact .inl ⟨_,m,.inl e⟩
  | top d _ c f =>
    refine .inr ⟨d,?_⟩
    rcases c with e|⟨e,z|⟨z,g⟩⟩
    · exact .inl e
    · exact .inr ⟨e,.inl z⟩
    · exact .inr ⟨e,.inr ⟨z,lex_map g f⟩⟩

theorem lex_comp (h : List.Lex Below xs ys) (g : List.Lex Below ys zs)
    (comp : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, x < y → y < z → x < z) :
    List.Lex Below xs zs := by
  induction h generalizing zs with
  | nil => cases g <;> exact .nil
  | rel r =>
    cases g with
    | rel s => exact .rel (comp _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self r s)
    | cons => exact .rel r
  | cons _ ih =>
    cases g with
    | rel s => exact .rel s
    | cons h =>
      exact .cons (ih h (fun x hx y hy z hz => comp x (by simp [hx]) y (by simp [hy]) z (by simp [hz])))

theorem lt_trans {a b c : T} (h : a < b) (g : b < c) : a < c := by
  rcases split_lt g with ⟨_,m,e|rfl⟩|⟨dom,k⟩
  · exact Below.sub m (lt_trans h e)
  · exact Below.sub m h
  · rcases split_lt h with ⟨_,m,e|rfl⟩|⟨d,j⟩
    · exact lt_trans e (dom _ m)
    · exact dom _ m
    · apply Below.root (fun x hx => lt_trans (d x hx) g)
      unfold Heads at j k ⊢
      rcases j with j|⟨e,j|⟨f,j⟩⟩ <;> rcases k with k|⟨p,k|⟨q,k⟩⟩ <;>
        try omega
      exact .inr ⟨e.trans p, .inr ⟨f.trans q,lex_comp j k (fun x hx y hy z hz l r => lt_trans l r)⟩⟩
termination_by sizeOf a + sizeOf b + sizeOf c
decreasing_by all_goals
  first | have h1 := lighter hx; have h2 := lighter hy; have h3 := lighter hz; omega
        | have := lighter hx; omega
        | have := lighter m; omega

private theorem amin (P : T → Prop) (h : ∃ x, Acc Below x ∧ P x) :
    ∃ x, Acc Below x ∧ P x ∧ ∀ y, P y → ¬ y < x := by
  obtain ⟨a,ha,hp⟩ := h
  induction ha with
  | intro a acc ih =>
    by_cases e : ∃ y, P y ∧ y < a
    · obtain ⟨y,hy,lt⟩ := e
      exact ih y lt hy
    · exact ⟨a,.intro a acc,hp,fun y hy hlt => e ⟨y,hy,hlt⟩⟩

theorem lmin (n : Nat) (P : List T → Prop)
    (hp : ∀ l, P l → l.length = n ∧ ∀ x ∈ l, Acc Below x)
    (h : ∃ l, P l) : ∃ l, P l ∧ ∀ m, P m → ¬ List.Lex Below m l := by
  induction n generalizing P with
  | zero =>
    obtain ⟨l,hl⟩ := h
    have := List.eq_nil_of_length_eq_zero (hp _ hl).1
    subst l
    exact ⟨_,hl, fun _ _ e => by cases e⟩
  | succ n ih =>
    have aux : ∃ x, Acc Below x ∧ ∃ xs, P (x::xs) := by
      obtain ⟨l,hl⟩ := h
      cases l with
      | nil => have := (hp _ hl).1; simp at this
      | cons x xs => exact ⟨x,(hp _ hl).2 _ List.mem_cons_self,xs,hl⟩
    obtain ⟨x,_,hx,mn⟩ := amin _ aux
    obtain ⟨l,hl,mi⟩ := ih (fun l => P (x::l)) (by
      intro l he
      have t := hp (x::l) he
      exact ⟨Nat.succ.inj t.1, fun y hy => t.2 _ (List.mem_cons_of_mem _ hy)⟩) hx
    refine ⟨_,hl,?_⟩
    intro m hm e
    cases e with
    | nil => have := (hp _ hm).1; simp at this
    | rel e => exact mn _ ⟨_,hm⟩ e
    | cons h => exact mi _ hm h

private def broken (a : T) := ¬ Acc Below a
private def minimal (a : T) := broken a ∧ ∀ x ∈ a.args, Acc Below x

private theorem shrink {a : T} (h : broken a) : ∃ b, minimal b ∧ b ≤ a := by
  by_cases p : ∃ b ∈ a.args, broken b
  · obtain ⟨b,m,hb⟩ := p
    obtain ⟨c,hc,e|rfl⟩ := shrink hb
    · exact ⟨c,hc,.inl (Below.sub m e)⟩
    · exact ⟨_,hc,.inl (Below.edge m)⟩
  · refine ⟨a,⟨h,?_⟩,.inr rfl⟩
    intro u hu
    apply Classical.byContradiction; intro k
    exact p ⟨u,hu,k⟩
termination_by sizeOf a
decreasing_by exact lighter m

theorem wf : WellFounded Below := by
  classical
  constructor
  intro a
  apply Classical.byContradiction; intro h
  obtain ⟨u,hu,_⟩ := shrink (a := a) h
  obtain ⟨n,⟨l,h1⟩,mn⟩ := Tree3.least_witness (fun n => ∃ l, minimal (mk n l))
    (by cases u; exact ⟨_,_,hu⟩)
  obtain ⟨len,h2,ml⟩ := Tree3.least_witness
    (fun k => ∃ l, minimal (mk n l) ∧ List.length l = k) ⟨_,_,h1,rfl⟩
  obtain ⟨xs,⟨m,e⟩,mi⟩ := lmin len (fun l => minimal (mk n l) ∧ l.length = len)
    (fun _ h => ⟨h.2,h.1.2⟩) h2
  apply m.1
  constructor
  intro b hb
  apply Classical.byContradiction; intro bad
  obtain ⟨c,hc,hcb⟩ := shrink (a := b) bad
  have lc : c < mk n xs := by
    rcases hcb with t|rfl
    · exact lt_trans t hb
    · exact hb
  rcases split_lt lc with ⟨x,hx,lt|rfl⟩|⟨_,heads⟩
  · exact hc.1 ((m.2 x hx).inv lt)
  · exact hc.1 (m.2 _ hx)
  · cases c with
    | mk j ys =>
      simp only [Heads,T.tag,T.args] at heads
      rcases heads with t|⟨rfl,t|⟨t,r⟩⟩
      · exact Nat.not_lt.mpr (mn _ ⟨_,hc⟩) t
      · have := ml _ ⟨ys,hc,rfl⟩
        omega
      · exact mi ys ⟨hc,t.trans e⟩ r

theorem irrefl (a : T) : ¬ a < a := by
  induction a using wf.induction with
  | h a ih => exact fun h => ih a h h

theorem lex_tri (xs ys : List T)
    (tri : ∀ x ∈ xs, ∀ y ∈ ys, x < y ∨ x = y ∨ y < x) :
    List.Lex Below xs ys ∨ xs = ys ∨ List.Lex Below ys xs := by
  induction xs generalizing ys with
  | nil => cases ys; exact .inr (.inl rfl); exact .inl .nil
  | cons x xs ih =>
    cases ys with
    | nil => exact .inr (.inr .nil)
    | cons y ys =>
      rcases tri x List.mem_cons_self y List.mem_cons_self with e|rfl|e
      · exact .inl (.rel e)
      · rcases ih ys (fun _ hx _ hy => tri _ (List.mem_cons_of_mem _ hx)
          _ (List.mem_cons_of_mem _ hy)) with h|rfl|h
        · exact .inl (.cons h)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.cons h))
      · exact .inr (.inr (.rel e))

theorem tri (a b : T) : a < b ∨ a = b ∨ b < a := by
  by_cases p : ∃ u ∈ a.args, b ≤ u
  · obtain ⟨u,m,e|rfl⟩ := p
    · exact .inr (.inr (Below.sub m e))
    · exact .inr (.inr (Below.edge m))
  by_cases q : ∃ v ∈ b.args, a ≤ v
  · obtain ⟨v,m,e|rfl⟩ := q
    · exact .inl (Below.sub m e)
    · exact .inl (Below.edge m)
  have d : ∀ x ∈ a.args, x < b := by
    intro x hx
    rcases tri x b with h|rfl|e
    · exact h
    · exact False.elim (p ⟨_,hx,.inr rfl⟩)
    · exact False.elim (p ⟨_,hx,.inl e⟩)
  have f : ∀ y ∈ b.args, y < a := by
    intro y hy
    rcases tri a y with h|rfl|e
    · exact False.elim (q ⟨_,hy,.inl h⟩)
    · exact False.elim (q ⟨_,hy,.inr rfl⟩)
    · exact e
  rcases Nat.lt_trichotomy a.tag b.tag with l|e|l
  · exact .inl (Below.root d (.inl l))
  · rcases Nat.lt_trichotomy a.args.length b.args.length with l|v|l
    · exact .inl (Below.root d (.inr ⟨e,.inl l⟩))
    · rcases lex_tri a.args b.args (fun x hx y hy => tri x y) with l|g|l
      · exact .inl (Below.root d (.inr ⟨e,.inr ⟨v,l⟩⟩))
      · right; left; cases a; cases b; simp only [T.tag] at e; simp only [T.args] at g; rw [e,g]
      · exact .inr (.inr (Below.root f (.inr ⟨e.symm,.inr ⟨v.symm,l⟩⟩)))
    · exact .inr (.inr (Below.root f (.inr ⟨e.symm,.inl l⟩)))
  · exact .inr (.inr (Below.root f (.inl l)))
termination_by sizeOf a + sizeOf b
decreasing_by all_goals
  first | have h1 := lighter hx; have h2 := lighter hy; omega
        | have := lighter hx; omega
        | have := lighter hy; omega

theorem refl (a : T) : a ≤ a := Or.inr rfl
theorem le_lt (e : a ≤ b) (f : b < c) : a < c := by
  rcases e with h|rfl; exact lt_trans h f; exact f
theorem lt_le (e : a < b) (f : b ≤ c) : a < c := by
  rcases f with h|rfl; exact lt_trans e h; exact e
theorem trans (e : a ≤ b) (f : b ≤ c) : a ≤ c := by
  rcases e with h|rfl; exact Or.inl (lt_le h f); exact f
theorem nlt (e : a ≤ b) : ¬ b < a := fun h => irrefl _ (le_lt e h)
theorem nle (e : a < b) : ¬ b ≤ a := fun h => nlt h e
theorem le_nlt (h : ¬ b < a) : a ≤ b := by
  rcases tri a b with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact False.elim (h e)
theorem lt_nle (h : ¬ b ≤ a) : a < b := by
  rcases tri a b with e|e|e
  · exact e
  · exact False.elim (h (Or.inr e.symm))
  · exact False.elim (h (Or.inl e))
theorem le_cases (a b : T) : a ≤ b ∨ b < a := by
  by_cases h : b < a; exact .inr h; exact .inl (le_nlt h)
theorem eq_of_le (h : a ≤ b) (g : b ≤ a) : a = b := by
  rcases h with l|e; exact False.elim (nlt g l); exact e

theorem min_witness (P : T → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨x,_,hx,e⟩ := amin P ⟨_,wf.apply t,ht⟩
  exact ⟨x,hx,fun y hy => le_nlt (e y hy)⟩

end Phi

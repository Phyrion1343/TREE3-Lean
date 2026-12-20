import Tree3.Result

namespace Tree3
open RT
abbrev Dir (t : RT) := Fin (kids t).length
abbrev below {t : RT} (i : Dir t) := (kids t).get i

/-- A vertex is a valid path of child slots. Equal sibling trees occupy
distinct directions. The empty path is the root. -/
inductive V : RT → Type where
  | root (t : RT) : V t
  | go {t : RT} (i : Dir t) (x : V (below (t := t) i)) : V t

namespace V
variable {s t u : RT}

def label {t : RT} : V t → Color
  | .root t => color t
  | .go _ x => label x

def lca {t : RT} : V t → V t → V t
  | .root _, _ => .root _
  | .go _ _, .root _ => .root _
  | .go i x, .go j y =>
    if h : j = i then .go i (lca x (h ▸ y)) else .root _

@[simp] theorem lca_root (x : V t) : lca (.root t) x = .root t := by cases x <;> rfl
@[simp] theorem root_lca (x : V t) : lca x (.root t) = .root t := by cases x <;> rfl
@[simp] theorem lca_same {i : Dir t} (x y : V (below (t := t) i)) :
    lca (go (t := t) i x) (go i y) = go i (lca x y) := by simp [lca]
theorem lca_diff {i j : Dir t} (e : i ≠ j) (x : V (below (t := t) i))
    (y : V (below (t := t) j)) : lca (go (t := t) i x) (go j y) = root t := by
  simp [lca,Ne.symm e]

@[simp] theorem label_go {i : Dir t} (x : V (below (t := t) i)) :
    label (go (t := t) i x) = label x := rfl

theorem go_inj {i : Dir t} : Function.Injective (go (t := t) i) := by
  intro x y e; cases e; rfl

structure Preserves (f : V s → V t) : Prop where
  inj : Function.Injective f
  tag : ∀ x, label (f x) = label x
  meet : ∀ x y, lca (f x) (f y) = f (lca x y)

def Copies (s t : RT) := ∃ f : V s → V t, Preserves f

theorem lift {i : Dir t} (h : Copies s (below (t := t) i)) : Copies s t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x => go i (f x),fun _ _ e => hf.inj (go_inj e),hf.tag,?_⟩
  intro x y; rw [lca_same,hf.meet]

def join (d : Dir s → Dir t)
    (f : ∀ i : Dir s, V (below (t := s) i) → V (below (t := t) (d i))) : V s → V t
  | root _ => root _
  | go i x => go (d i) (f i x)

theorem join_ok {d : Dir s → Dir t} (eq : color s = color t) (inj : Function.Injective d)
    {f : ∀ i : Dir s, V (below (t := s) i) → V (below (t := t) (d i))}
    (h : ∀ i, Preserves (f i)) : Preserves (join (s := s) (t := t) d f) := by
  constructor
  · intro x y e
    cases x <;> cases y <;> simp only [join] at e
    · rfl
    · contradiction
    · contradiction
    · rename_i i a j b
      have dij := (go.inj e).1
      have := inj dij; subst j
      rw [(h i).inj (go_inj e)]
  · intro x
    cases x with
    | root => exact eq.symm
    | go i a => exact (h i).tag a
  · intro x y
    cases x with
    | root => simp [join]
    | go i a =>
      cases y with
      | root => simp [join]
      | go j b =>
        by_cases e : i = j
        · subst j; simp only [join,lca_same,(h i).meet]
        · rw [join,join,lca_diff (fun he => e (inj he)),lca_diff e,join]

theorem of_emb (h : Emb s t) : Copies s t := by
  induction h with
  | @down x y z mem _ ih =>
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact lift (i := i) ih
  | @root c l m f inj _ ih =>
    obtain ⟨g,hg⟩ := Classical.skolem.mp ih
    exact ⟨_,join_ok (s := node c l) (t := node c m) (d := f) rfl inj (f := g) hg⟩

theorem same_subtree {i : Dir t} {x : V (below (t := t) i)} {y : V t}
    (e : lca (go (t := t) i x) y = go i x) : ∃ z, y = go (t := t) i z := by
  cases y with
  | root => contradiction
  | go j b =>
    by_cases ne : i = j
    · subst j; exact ⟨_,rfl⟩
    · rw [lca_diff ne] at e; contradiction

theorem factor {i : Dir t} {f : V s → V t} (hf : Preserves f)
    {x : V (below (t := t) i)} (e : f (root s) = go (t := t) i x) :
    Copies s (below (t := t) i) := by
  have sub (a : V s) : ∃ z, f a = go (t := t) i z := by
    apply same_subtree (x := x)
    rw [← e,hf.meet,lca_root]
  obtain ⟨g,hg⟩ := Classical.skolem.mp sub
  refine ⟨g,?_,?_,?_⟩
  · intro a b he
    apply hf.inj; rw [hg,hg,he]
  · intro a
    have h := hf.tag a; rwa [hg,label_go] at h
  · intro a b
    have h := hf.meet a b
    rw [hg,hg,hg,lca_same] at h; exact go_inj h

theorem to_emb {s t : RT} (h : Copies s t) : Emb s t := by
  obtain ⟨f,hf⟩ := h
  cases e : f (root s) with
  | go j x =>
    exact .down (List.get_mem (kids t) j) (to_emb (factor hf e))
  | root =>
    have eq : color s = color t := by
      have tag := hf.tag (root s); rw [e] at tag; exact tag.symm
    have sub (i : Dir s) : ∃ j : Dir t, ∃ y,
        f (go i (root _)) = go (t := t) j y := by
      cases h : f (go i (root _)) with
      | root => have := hf.inj (h.trans e.symm); contradiction
      | go j y => exact ⟨j,y,rfl⟩
    obtain ⟨d,hd⟩ := Classical.skolem.mp sub
    have inj : Function.Injective d := by
      intro i j he
      apply Classical.byContradiction; intro ne
      obtain ⟨a,ea⟩ := hd i; obtain ⟨b,eb⟩ := hd j
      have h := hf.meet (go i (root _)) (go j (root _))
      rw [lca_diff ne,e,ea,eb] at h
      generalize d i = r at he a h
      generalize d j = p at he b h
      subst p; rw [lca_same] at h; contradiction
    have ch (i : Dir s) : Emb (below (t := s) i) (below (t := t) (d i)) := by
      have hh : Preserves (fun z => f (go (t := s) i z)) :=
        ⟨fun _ _ e => go_inj (hf.inj e),fun z => hf.tag _,fun x y => by rw [hf.meet,lca_same]⟩
      obtain ⟨y,ey⟩ := hd i
      exact to_emb (factor (i := d i) hh ey)
    cases s; cases t
    exact Emb.node_iff.mpr (.inr ⟨eq,d,inj,ch⟩)
termination_by sz t
decreasing_by all_goals exact child_lt (List.get_mem _ _)

theorem emb_iff : Emb s t ↔ Copies s t := ⟨of_emb,to_emb⟩
end V
end Tree3

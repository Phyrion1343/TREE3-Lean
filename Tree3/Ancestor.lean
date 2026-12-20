import Tree3.Vertex

namespace Tree3.V
variable {s t : RT}

/-- The root-to-vertex prefix order, including the vertex itself. -/
inductive Anc : {t : RT} → V t → V t → Prop
  | top {t : RT} (b : V t) : Anc (root t) b
  | step {t : RT} {i : Dir t} {x y : V (below (t := t) i)} (h : Anc x y) :
      Anc (go (t := t) i x) (go i y)

variable {x y z : V t}

theorem Anc.refl (x : V t) : Anc x x := by
  induction x with
  | root => exact .top _
  | go _ _ ih => exact .step ih

theorem Anc.trans (h : Anc x y) (g : Anc y z) : Anc x z := by
  induction h with
  | top => exact .top _
  | step _ ih => cases g; exact .step (ih (by assumption))

theorem Anc.antisymm (h : Anc x y) (g : Anc y x) : x = y := by
  induction h with
  | top => cases g; rfl
  | step _ ih => cases g; rw [ih (by assumption)]

theorem lca_common (x y : V t) : Anc (lca x y) x ∧ Anc (lca x y) y := by
  induction x with
  | root => rw [lca_root]; exact ⟨.top _,.top _⟩
  | go i a ih =>
    cases y with
    | root => rw [root_lca]; exact ⟨.top _,.top _⟩
    | go j b =>
      by_cases e : i = j
      · subst j; rw [lca_same]
        exact ⟨.step (ih b).1,.step (ih b).2⟩
      · rw [lca_diff e]; exact ⟨.top _,.top _⟩

theorem lca_greatest (h : Anc z x) (k : Anc z y) : Anc z (lca x y) := by
  induction h with
  | top => exact .top _
  | step _ ih => cases k; rw [lca_same]; exact .step (ih (by assumption))

theorem anc_iff : Anc x y ↔ lca x y = x := by
  constructor
  · intro h
    exact (lca_common _ _).1.antisymm (lca_greatest (.refl x) h)
  · intro eq
    have h := (lca_common x y).2; rwa [eq] at h

/-- The image is nonempty and LCA-closed. The labelled prefix order on
the selected vertices is isomorphic to the one on the source. -/
def Induced (s t : RT) :=
  ∃ (S : V t → Prop) (f : V s → V t), (∃ x, S x) ∧
    (∀ x y, S x → S y → S (lca x y)) ∧
    Function.Injective f ∧ (∀ y, S y ↔ ∃ x, f x = y) ∧
    (∀ x, label (f x) = label x) ∧ (∀ x y, Anc x y ↔ Anc (f x) (f y))

theorem copies_iff_induced : Copies s t ↔ Induced s t := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun y => ∃ x, f x = y,f,⟨_,root _,rfl⟩,?_,h.inj,fun _ => Iff.rfl,h.tag,?_⟩
    · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,(h.meet x y).symm⟩
    · intro x y
      rw [anc_iff,anc_iff,h.meet]
      exact ⟨congrArg _,fun e => h.inj e⟩
  · rintro ⟨S,f,_,closed,inj,im,tag,ord⟩
    refine ⟨f,inj,tag,?_⟩
    intro x y
    obtain ⟨z,hz⟩ := (im _).mp (closed _ _ ((im _).mpr ⟨x,rfl⟩) ((im _).mpr ⟨y,rfl⟩))
    apply Anc.antisymm
    · obtain ⟨hx,hy⟩ := lca_common (f x) (f y)
      rw [← hz] at hx hy ⊢
      exact (ord _ _).mp (lca_greatest ((ord _ _).mpr hx) ((ord _ _).mpr hy))
    · obtain ⟨hx,hy⟩ := lca_common x y
      exact lca_greatest ((ord _ _).mp hx) ((ord _ _).mp hy)

theorem emb_iff_induced : Emb s t ↔ Induced s t := emb_iff.trans copies_iff_induced

end Tree3.V

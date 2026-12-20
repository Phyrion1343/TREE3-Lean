import Tree3.Visits

namespace Tree3
open RT Comb Binary Records

private theorem singleton_of_small {t : RT} (h : sz t ≤ 1) : ∃ c, t = leaf c := by
  cases t with
  | node c l =>
    have := length_le_size l
    rw [sz] at h
    rw [List.eq_nil_of_length_eq_zero (by omega : l.length = 0)]
    exact ⟨_,rfl⟩

private theorem two_of_small {t : RT} {a : Color} (h : sz t ≤ 2) (no : Absent a t) :
    ∃ b c, b ≠ a ∧ c ≠ a ∧ Emb t (up b (leaf c)) := by
  cases t with
  | node b l =>
    have ne : b ≠ a := by rintro rfl; exact no (leaf_node _ _)
    have hl := length_le_size l
    rw [sz] at h
    match l with
    | [] => exact ⟨b,b,ne,ne,leaf_node _ _⟩
    | [x] =>
      rw [forestSize] at h
      obtain ⟨c,rfl⟩ := singleton_of_small (t := x) (by omega)
      exact ⟨b,c,ne,by rintro rfl; exact no (sub_up _ _),.refl _⟩
    | _::_::_ => simp only [List.length_cons] at hl; omega

/-- The first two positions suffice to exclude one color and one two-letter
pattern on each remaining branch. A singleton at position two also suffices. -/
theorem early_bans {u l : List RT} (hu : 2 ≤ u.length) (h : Run sz Emb 1 (u++l)) :
    ∃ a b c, b ≠ a ∧ c ≠ a ∧ ∀ t ∈ l, Absent a t ∧ ¬ Emb (up b (leaf c)) t := by
  obtain ⟨run,_,no⟩ := h.split
  have h0 : 0 < u.length := by omega
  have h1 : 1 < u.length := by omega
  obtain ⟨a,ha⟩ := singleton_of_small ((Run.iff_indices.mp run).1 0 h0)
  have ban := List.pairwise_iff_getElem.mp run.pairwise 0 1 h0 h1 (by decide)
  rw [ha] at ban
  obtain ⟨b,c,nb,nc,he⟩ := two_of_small ((Run.iff_indices.mp run).1 1 h1) (a := a) ban
  refine ⟨a,b,c,nb,nc,?_⟩
  intro t ht
  have e := no _ (List.getElem_mem h0) _ ht
  rw [ha] at e
  exact ⟨e,fun k => no _ (List.getElem_mem h1) _ ht (he.trans k)⟩

/-- Local restrictions obtained from a longest sequence. All the hypotheses
refer to the remaining finite list, not to a maximum or a residue. -/
structure Restrictions (s : Nat) (l : List RT) : Prop where
  large : 10^16 ≤ s
  path : ∃ a b c, b ≠ a ∧ c ≠ a ∧ ∀ t ∈ l, Absent a t ∧ ¬ Emb (up b (leaf c)) t
  combs : ∀ c, ∃ y, World c y ∧ sz y ≤ s ∧ ∀ t ∈ l, ¬ Emb y t
  binary : ∃ γ, ∀ t ∈ l, ¬ TripleAt s (fun z => ¬ Pure γ z) t

theorem restricted_suffix {N : Nat} {seq : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb 1 seq) (eq : seq.length = N) (w : Visit World seq) :
    Restrictions w.pos w.l := by
  obtain ⟨⟨v⟩,_⟩ := visits_exist hn h eq
  have le := visits_ordered v w
  have big := Nat.le_trans (early_impossible hn h eq v) le
  refine ⟨big,?_,w.bans h,⟨v.c,?_⟩⟩
  · rw [w.whole] at h
    apply early_bans _ h
    rw [List.length_append,List.length_singleton]
    unfold Visit.pos at big; omega
  · intro t ht tri
    exact barred hn h eq v (v.suffix_subset w le ht) (tri.weaken le)

/-- The coding statement used in the reduction. Local constructs the code
from the two extraction results proved in Extract. -/
def SkeletonGoal : Prop :=
  ∀ s l, Restrictions s l → ∀ c : Color,
    ∃ (d : Nat) (C : Code d), 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧ Extraction C c s l

theorem seed_of_skeleton (H : SkeletonGoal) : SeedGoal := by
  intro N hn
  obtain ⟨seq,h,eq⟩ := reach_iff.mp hn.1
  obtain ⟨_,⟨w⟩⟩ := visits_exist hn h eq
  have rest := restricted_suffix hn h eq w
  obtain ⟨d,C,hd,bd,ex⟩ := H _ _ rest w.c
  rw [w.eq] at h eq
  exact ⟨w.c,w.u,w.x,w.l,d,C,h,eq,w.free,w.first,rest.large,hd,bd,ex⟩

theorem shape_of_skeleton (H : SkeletonGoal) : ShapeGoal :=
  shape_of_seedGoal (seed_of_skeleton H)

theorem digits_of_skeleton (H : SkeletonGoal) : TREE3 % (10^100) = C :=
  digits_of_seed (seed_of_skeleton H TREE3 tree3_spec)

theorem final_of_skeleton (H : SkeletonGoal) : FinalGoal :=
  final_of_seedGoal (seed_of_skeleton H)

end Tree3

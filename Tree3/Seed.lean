import Tree3.Triple

namespace Tree3
open Comb Records

/-- What the skeleton and extraction arguments must supply for an actual
suffix. The two thresholds need not coincide. -/
structure Extraction {d : Nat} (C : Code d) (c : Color) (s : Nat) (l : List RT) : Prop where
  valid : C.Valid (fun t => t ∈ l)
  budget : C.Budget (fun t => t ∈ l)
  three_out : ∀ t ∈ l, ¬ World c t → Many3 (Large C s t) →
    TripleAt s (fun z => ¬ World c z) t
  three_in : ∀ t ∈ l, World c t → ∀ i, s ≤ i → Many3 (Large C i t) →
    ∀ z, K c z → sz z ≤ i → Emb z t
  pair : ∀ t ∈ l, Outside c t → ∀ i, s ≤ i → Many2 (Large C i t) →
    ∃ f, Family i (Outside c) t f

/-- The seed condition proved from the skeleton in Reduction. Only the first occurrence of an
unrestricted monochromatic comb of one chosen color is used here. -/
def Seed (N : Nat) :=
  ∃ (c : Color) (u : List RT) (x : RT) (l : List RT) (d : Nat) (C : Code d),
    let s := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ (∀ y ∈ u, ¬ World c y) ∧
    World c x ∧ 10^16 ≤ s ∧ 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧ Extraction C c s l

def SeedGoal := ∀ N, IsTREE3 N → Seed N

theorem IsTREE3.has_leaf {N : Nat} {l : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb 1 l) (hl : l.length = N) (c : Color) : leaf c ∈ l := by
  apply Classical.byContradiction
  intro no
  have last : Run sz Emb (1+l.length) [leaf c] := .cons
    (show 1 ≤ 1+l.length by omega) (by simp) .nil
  have longer := h.append last (by
    intro y hy z hz e
    rw [List.mem_singleton] at hz; subst z
    exact no ((emb_leaf e) ▸ hy))
  have := hn.bound longer
  rw [List.length_append,List.length_singleton] at this; omega

private theorem norm (c : Color) :
    ∃ f : RT → RT, ∀ t, Emb t (f t) ∧ Emb (f t) t ∧
      (Fig c 2 t → K c (f t)) ∧ (Outside c t → f t = t) := by
  apply (Classical.skolem (p := fun t b => Emb t b ∧ Emb b t ∧
    (Fig c 2 t → K c b) ∧ (Outside c t → b = t))).mp
  intro t
  by_cases h : Fig c 2 t
  · obtain ⟨b,hb,he,hr⟩ := h.normalize (by decide)
    exact ⟨b,he,hr,fun _ => hb,fun ho => False.elim (outside_iff.mp ho h)⟩
  · exact ⟨t,.refl _,.refl _,fun ha => False.elim (h ha),fun _ => rfl⟩

private theorem records_from_code {c : Color} {i d : Nat} {l : List RT} {C : Code d}
    (hi : 0 < i) (hd : 0 < d) (cov : ∀ y ∈ l, K c y ∨ Outside c y)
    (valid : C.Valid (fun t => t ∈ l ∧ Outside c t))
    (lim : ∀ y ∈ l, Outside c y → ¬ Many3 (Large C i y))
    (pair : ∀ y ∈ l, Outside c y → Many2 (Large C i y) → ∃ f, Family i (Outside c) y f) :
    ExteriorRecords c d i l := by
  let P := fun t => t ∈ l ∧ Outside c t
  let bs := C.book P i
  have entries (S) (hs : S ∈ bs) : ∃ a, S = C.entry i P a := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs; exact ⟨_,rfl⟩
  have cover (y) (hy : y ∈ l) : K c y ∨ (Outside c y ∧ Hits bs y) :=
    (cov y hy).imp_right (fun ho => ⟨ho,book_hits C hi (P := P) ⟨hy,ho⟩⟩)
  constructor
  · refine ⟨bs,?_,Nat.le_of_eq (book_len ..),fun _ hy => (cover _ hy).imp_right And.right⟩
    intro S hs
    obtain ⟨_,rfl⟩ := entries S hs
    exact valid.planes hd (fun _ ht => lim _ ht.1 ht.2)
  · by_cases ex : ∃ t, P t ∧ Many2 (Large C i t)
    · obtain ⟨t,⟨ht,ho⟩,hm⟩ := ex
      exact .inr ⟨t,ht,pair t ht ho hm⟩
    left
    refine ⟨bs,?_,Nat.le_of_eq (book_len ..),cover⟩
    intro S hs
    obtain ⟨_,rfl⟩ := entries S hs
    exact valid.chains hd (fun _ ht hm => ex ⟨_,ht,hm⟩)

/-- Transfer the code to the normalized suffix after the first K item.
Every exterior item is unchanged by normalization. -/
private theorem bridge_records {c : Color} {s i d : Nat} {z : RT}
    {l t : List RT} {C : Code d} (ex : Extraction C c s l) (hd : 0 < d) (hi : 0 < i)
    (si : s ≤ i) (kz : K c z) (cz : sz z ≤ i)
    (cov : ∀ y ∈ t, K c y ∨ Outside c y)
    (sub : ∀ y ∈ t, Outside c y → y ∈ l)
    (avoid : ∀ y ∈ t, ¬ Emb z y)
    (none : ∀ y ∈ l, ¬ TripleAt s (fun b => ¬ World c b) y) :
    ExteriorRecords c d i t := by
  refine records_from_code (C := C) hi hd cov
    ⟨fun _ hy => ex.valid.bounded _ (sub _ hy.1 hy.2),
     fun _ hx _ hy => ex.valid.embed _ (sub _ hx.1 hx.2) _ (sub _ hy.1 hy.2)⟩ ?_ ?_
  · intro y hy ho hm
    have hy' := sub _ hy ho
    by_cases w : World c y
    · exact avoid _ hy (ex.three_in _ hy' w _ si hm _ kz cz)
    · have m3 : Many3 (Large C s y) := by
        obtain ⟨a,b,j,ha,hb,hj,ne⟩ := hm
        unfold Large at *
        exact ⟨a,b,j,by omega,by omega,by omega,ne⟩
      exact none _ hy' (ex.three_out _ hy' w m3)
  · exact fun _ hy ho => ex.pair _ (sub _ hy ho) ho _ si

theorem stage_of_seed {N : Nat} (hn : IsTREE3 N) (seed : Seed N) : Stage N := by
  obtain ⟨c,u,x,l,d,C,run,eq,free,_,big,hd,bound,ex⟩ := seed
  let s := 1+u.length
  have none := fun y hy => no_triple hn run eq rfl big free bound ex.valid ex.budget (t := y) hy
  have ft : FreeThree N c s := by
    refine ⟨u,run.split.1,rfl,?_,fun _ hy i z he => free _ hy (world_down (three_world c i z) he)⟩
    unfold s; rw [List.length_append,List.length_cons] at eq; omega
  have seen : leaf c ∈ x::l := by
    rcases List.mem_append.mp (hn.has_leaf run eq c) with h|h
    · exact False.elim (free _ h ⟨0,.tip⟩)
    · exact h
  have dich (y) (_ : y ∈ x::l) : Outside c y ∨ Fig c 2 y := by
    rw [outside_iff]; exact (Classical.em _).symm
  obtain ⟨v,a,t,split',ov,fa⟩ := first_other dich
    (fun h => outside_iff.mp (h _ seen) .tip)
  have subset : t ⊆ l := by
    cases v with
    | nil =>
      simp at split'
      rw [split'.2]; exact fun _ hy => hy
    | cons b v =>
      simp only [List.cons_append,List.cons.injEq] at split'
      rw [split'.2]
      exact fun _ hy => List.mem_append_right _ (List.mem_cons_of_mem a hy)
  let b := u++v
  have pre : All (Outside c) b := by
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact fun z hz e => free _ h (world_down (K_world hz) e)
    · exact ov _ h
  rw [split',← List.append_assoc] at run eq
  obtain ⟨rb,rt,cross⟩ := run.split
  obtain ⟨f,hf⟩ := norm c
  have normrun : Run sz Emb (1+b.length) (f a :: t.map f) :=
    rt.map f (fun _ _ => (hf _).2.1.size_le)
      (fun _ _ _ _ e => (hf _).1.trans (e.trans (hf _).2.1))
  have all : Run sz Emb 1 (b++f a::t.map f) := by
    apply rb.append normrun
    intro y hy z hz e
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (show z ∈ (a::t).map f from hz)
    exact cross _ hy _ hw (e.trans (hf _).2.1)
  have len : (b++f a::t.map f).length = N := by
    simp only [List.length_append,List.length_cons,List.length_map,b] at eq ⊢; exact eq
  have si : s ≤ 1+b.length := by unfold b s; rw [List.length_append]; omega
  have kz := (hf a).2.2.1 fa
  refine ⟨c,s,d,b,f a,t.map f,all,len,pre,kz,big,si,ft,hd,bound,
    bridge_records ex (by omega) (by omega) si kz normrun.uncons.1 ?_ ?_ normrun.uncons.2.1 none⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    by_cases hw' : Fig c 2 w
    · exact .inl ((hf _).2.2.1 hw')
    have ho := outside_iff.mpr hw'
    rw [(hf _).2.2.2 ho]; exact .inr ho
  · intro y hy ho
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    have out : Outside c w := fun z hz he => ho z hz ((hf _).2.1.trans he)
    rw [(hf _).2.2.2 out]; exact subset hw

theorem shape_of_seedGoal (h : SeedGoal) : ShapeGoal :=
  fun N hn => shape_of_stage hn (stage_of_seed hn (h N hn))

theorem digits_of_seed (h : Seed TREE3) : TREE3 % (10^100) = C :=
  digits_of_stage (stage_of_seed tree3_spec h)

theorem final_of_seedGoal (h : SeedGoal) : FinalGoal :=
  final_of_shape (shape_of_seedGoal h)
end Tree3

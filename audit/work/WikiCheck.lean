import WikiRepresent

namespace TreeAudit
open Tree3 Tree3.V
open Rooted (Inf Meets Wiki Maximum Attain)

variable {A B C : Rooted} {f : A.V → B.V}

theorem Iso.injective (e : Iso A B f) : Function.Injective f := by
  intro a b h
  apply A.anti
  · exact (e.order a b).mpr (h ▸ B.refl _)
  · exact (e.order b a).mpr (h ▸ B.refl _)

theorem Iso.inverse (e : Iso A B f) : ∃ g, Iso B A g := by
  obtain ⟨g,h⟩ := Classical.skolem.mp e.onto
  refine ⟨g,?_,?_,?_⟩
  · intro x
    rw [← e.label,h]
  · intro x y
    rw [e.order,h,h]
  · exact fun x => ⟨f x,e.injective (h _)⟩

theorem Iso.length (e : Iso A B f) : A.pts.length = B.pts.length := by
  have nd : (A.pts.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h h' => h (e.injective h')) A.nodup
  rw [← List.length_map (f := f)]
  apply Nat.le_antisymm
  · exact nd.length_le_of_subset (fun {_} _ => B.all _)
  · apply B.nodup.length_le_of_subset
    intro y _
    obtain ⟨x,rfl⟩ := e.onto y
    exact List.mem_map.mpr ⟨x,A.all x,rfl⟩

theorem Iso.meets (e : Iso A B f) : Meets Eq A B := by
  refine ⟨f,e.injective,fun x => (e.label x).symm,?_⟩
  intro z x y h
  refine ⟨(e.order _ _).mp h.1,(e.order _ _).mp h.2.1,?_⟩
  intro w
  obtain ⟨a,rfl⟩ := e.onto w
  intro hx hy
  exact (e.order _ _).mp (h.2.2 _ ((e.order _ _).mpr hx) ((e.order _ _).mpr hy))

theorem compose (a : Meets Eq A B) (b : Meets Eq B C) : Meets Eq A C := by
  obtain ⟨f,i,l,m⟩ := a
  obtain ⟨g,j,k,t⟩ := b
  exact ⟨fun x => g (f x),fun _ _ h => i (j h),fun x => (l x).trans (k (f x)),
    fun z x y h => t _ _ _ (m z x y h)⟩

theorem inf_lca {s : RT} (x y : V s) : (fromRT s).Inf (lca x y) x y :=
  ⟨(lca_common x y).1,(lca_common x y).2,fun _ a b => lca_greatest a b⟩

theorem unique {z x y : A.V} (p : A.Inf z x y) {w : A.V} (q : A.Inf w x y) : z = w :=
  A.anti (q.2.2 z p.1 p.2.1) (p.2.2 w q.1 q.2.1)

theorem copies_iff {s t : RT} : Meets Eq (fromRT s) (fromRT t) ↔ Copies s t := by
  constructor
  · rintro ⟨f,i,l,m⟩
    exact ⟨f,i,fun x => (l x).symm,fun x y => unique (inf_lca (f x) (f y)) (m _ _ _ (inf_lca x y))⟩
  · rintro ⟨f,h⟩
    refine ⟨f,h.inj,fun x => (h.tag x).symm,?_⟩
    intro z x y p
    have e : f z = lca (f x) (f y) :=
      (congrArg f (unique p (inf_lca x y))).trans (h.meet x y).symm
    rw [e]
    exact inf_lca _ _

theorem embedding_iff {s t : RT} :
    Wiki Eq (fromRT s) (fromRT t) ↔ Emb s t :=
  Rooted.wiki_iff.trans (copies_iff.trans emb_iff.symm)

/-- Equivalence at every length, with no assumption of existence of a maximum. -/
theorem attain_iff (n : Nat) : Attain (Meets Eq) n ↔ VertexReach n := by
  constructor
  · rintro ⟨x,h,bad⟩
    obtain ⟨s,hs⟩ := Classical.skolem.mp (fun i => represent (x i))
    obtain ⟨g,hg⟩ := Classical.skolem.mp hs
    refine ⟨s,?_,?_⟩
    · intro i
      change (fromRT (s i)).pts.length ≤ _
      rw [(hg i).length,Nat.add_comm]
      exact h i
    · rintro i j lt ⟨f,inj,tag,meet⟩
      obtain ⟨_,e⟩ := (hg i).inverse
      exact bad i j lt (compose e.meets
        (compose (copies_iff.mpr ⟨f,inj,tag,meet⟩) (hg j).meets))
  · rintro ⟨s,h,bad⟩
    refine ⟨fun i => fromRT (s i),?_,?_⟩
    · intro i; rw [Nat.add_comm]; exact h i
    · intro i j lt p
      obtain ⟨f,hf⟩ := copies_iff.mp p
      exact bad i j lt ⟨f,hf.inj,hf.tag,hf.meet⟩

theorem wiki_reach (n : Nat) : Attain (Wiki Eq) n ↔ Reach n := by
  have eq : Wiki Eq = Meets Eq := funext fun _ => funext fun _ => propext Rooted.wiki_iff
  rw [eq,attain_iff,vertex_reach_iff]

theorem maximum_iff (N : Nat) :
    Maximum (Meets Eq) N ↔ IsTREE3 N := by
  simp only [Maximum,IsTREE3,attain_iff,vertex_reach_iff]

/-- The literal answer, for independent vertex types and both definitions of embedding. -/
theorem standard_result :
    ∃ N : Nat, Maximum (Meets Eq) N ∧ Maximum (Wiki Eq) N ∧ N % (10^100) =
      7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 := by
  refine ⟨TREE3,(maximum_iff _).mpr tree3_spec,?_,tree3_mod⟩
  simp only [Maximum,wiki_reach]
  exact tree3_spec

def one (color : Fin 3) : Rooted where
  V := Unit
  pts := [()]
  nodup := by simp
  all := by simp
  label := fun _ => color
  anc := fun _ _ => True
  root := ()
  least := fun _ => trivial
  refl := fun _ => trivial
  trans := fun _ _ => trivial
  anti := fun _ _ => Subsingleton.elim _ _
  path := fun _ _ => Or.inl trivial

/-- A comparison allowing labels to increase gives a different relation. -/
theorem labels_differ : Wiki (· ≤ ·) (one 0) (one 1) ∧ ¬ Wiki Eq (one 0) (one 1) := by
  constructor
  · apply Rooted.wiki_iff.mpr
    exact ⟨fun u => u,fun _ _ h => h,fun _ => (show (0 : Fin 3) ≤ 1 by decide),
      fun _ _ _ _ => ⟨trivial,trivial,fun _ _ _ => trivial⟩⟩
  · rintro ⟨_,_,h,_⟩
    exact (show (0 : Fin 3) ≠ 1 by decide) (h ())

theorem ordered_bound {n : Nat} (h : Attain (Wiki (· ≤ ·)) n) : n ≤ TREE3 := by
  obtain ⟨x,len,bad⟩ := h
  apply tree3_spec.2 n
  apply (wiki_reach n).mp
  refine ⟨x,len,?_⟩
  rintro i j lt ⟨f,inj,eq,anc,sep⟩
  exact bad i j lt ⟨f,inj,fun a => Fin.le_of_eq (eq a),anc,sep⟩

/-- Literal one-based indexing. Expand the embedding here so the statement
can be inspected without decoding the recursive representation. -/
abbrev Position (n : Nat) := {i : Nat // 1 ≤ i ∧ i ≤ n}

def Admissible (n : Nat) : Prop :=
  ∃ t : Position n → Rooted,
    (∀ i, (t i).pts.length ≤ i.val) ∧
    ∀ i j, i.val < j.val → ¬ ∃ f : (t i).V → (t j).V,
      Function.Injective f ∧
      (∀ x, (t i).label x = (t j).label (f x)) ∧
      ∀ z x y, (t i).Inf z x y → (t j).Inf (f z) (f x) (f y)

theorem index_iff (n : Nat) : Admissible n ↔ Attain (Meets Eq) n := by
  constructor
  · rintro ⟨x,sz,bad⟩
    let pos (i : Fin n) : Position n := ⟨i.val + 1,by omega,by omega⟩
    exact ⟨fun i => x (pos i),fun i => sz (pos i),
      fun i j h => bad (pos i) (pos j) (Nat.succ_lt_succ h)⟩
  · rintro ⟨x,sz,bad⟩
    let ix (i : Position n) : Fin n := ⟨i.val - 1,by have := i.property; omega⟩
    refine ⟨fun i => x (ix i),?_,?_⟩
    · intro i
      have e : (ix i).val + 1 = i.val := Nat.sub_add_cancel i.property.1
      exact Nat.le_trans (sz (ix i)) (Nat.le_of_eq e)
    · intro i j h
      apply bad (ix i) (ix j)
      change i.val - 1 < j.val - 1
      have := i.property
      omega

theorem one_based_iff (n : Nat) : Admissible n ↔ Reach n :=
  (index_iff n).trans ((attain_iff n).trans (vertex_reach_iff n))

/-- Closed result, in natural arithmetic and with no tree-specific hypotheses. -/
theorem one_based_result :
    ∃ N : Nat, Admissible N ∧ (∀ n : Nat, Admissible n → n ≤ N) ∧
      Nat.mod N (Nat.pow 10 100) =
        7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  ⟨TREE3,(one_based_iff _).mpr tree3_spec.1,
    fun n h => tree3_spec.2 n ((one_based_iff n).mp h),tree3_mod⟩

/-- Even the two-entry sequence itself is valid under equality only. -/
theorem two_positions :
    let x : Fin 2 → Rooted := fun i => if i.val = 0 then one 0 else one 1
    (∀ i, (x i).pts.length ≤ i.val+1) ∧
    (∀ i j, i < j → ¬ Wiki Eq (x i) (x j)) ∧
    Wiki (· ≤ ·) (x 0) (x 1) := by
  intro x
  refine ⟨?_,?_,labels_differ.1⟩
  · intro i
    change (if i.val = 0 then one 0 else one 1).pts.length ≤ i.val + 1
    by_cases h : i.val = 0
    · rw [if_pos h]; exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [if_neg h]; exact Nat.succ_le_succ (Nat.zero_le _)
  · intro i j h
    have e : i = 0 := by omega
    have d : j = 1 := by omega
    subst i; subst j
    exact labels_differ.2

#check one_based_result
#print axioms one_based_iff
#print axioms one_based_result
#print axioms two_positions

#print axioms Rooted.wiki_iff
#print axioms represent
#print axioms embedding_iff
#print axioms attain_iff
#print axioms wiki_reach
#print axioms maximum_iff
#print axioms standard_result
#print axioms labels_differ
#print axioms ordered_bound

end TreeAudit

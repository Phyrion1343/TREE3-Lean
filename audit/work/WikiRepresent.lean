import WikiOrder

/-! Representation theorem for arbitrary finite rooted tree orders.
The enumeration in Rooted does not constrain the order of siblings. -/
namespace TreeAudit
open Tree3 Tree3.V Tree3.RT

theorem linearPath {s : RT} {x y z : V s} (h : Anc x z) (k : Anc y z) :
    Anc x y ∨ Anc y x := by
  induction h with
  | top => exact .inl (.top _)
  | step h ih =>
    cases k with
    | top => exact .inr (.top _)
    | step k => exact (ih k).imp Anc.step Anc.step

def fromRT (s : RT) : Rooted where
  V := V s
  pts := vertices s
  nodup := nodup_vertices s
  all := mem_vertices
  label := label
  anc := Anc
  root := root s
  least := Anc.top
  refl := Anc.refl
  trans := fun h k => h.trans k
  anti := fun h k => h.antisymm k
  path := fun h k => linearPath h k

structure Iso (A B : Rooted) (f : A.V → B.V) : Prop where
  label : ∀ x, B.label (f x) = A.label x
  order : ∀ x y, A.anc x y ↔ B.anc (f x) (f y)
  onto : ∀ y, ∃ x, f x = y

structure Real (T : Rooted) (v : T.V) (s : RT) (F : V s → T.V) : Prop where
  top : F (root s) = v
  labels : ∀ x, T.label (F x) = label x
  order : ∀ x y, Anc x y ↔ T.anc (F x) (F y)
  onto : ∀ y, T.anc v y → ∃ x, F x = y

theorem Real.inside {T : Rooted} {v : T.V} {s : RT} {F : V s → T.V}
    (h : Real T v s F) (x : V s) : T.anc v (F x) := by
  simpa only [h.top] using (h.order _ x).mp (.top x)

private def glue (T : Rooted) (v : T.V) (l : List RT)
    (g : ∀ i : Fin l.length, V (l.get i) → T.V) :
    V (node (T.label v) l) → T.V
  | .root _ => v
  | .go i a => g i a

private theorem combine {T : Rooted} {v : T.V} {l : List RT}
    (kid : Fin l.length → T.V) (inj : Function.Injective kid)
    (ch : ∀ i, T.Child v (kid i))
    (all : ∀ y, T.Child v y → ∃ i, kid i = y)
    (g : ∀ i : Fin l.length, V (l.get i) → T.V)
    (r : ∀ i, Real T (kid i) (l.get i) (g i)) :
    Real T v (node (T.label v) l) (glue T v l g) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro x
    cases x with
    | root => rfl
    | go i a => exact (r i).labels a
  · intro x y
    cases x with
    | root =>
      refine ⟨fun _ => ?_,fun _ => .top _⟩
      cases y with
      | root => exact T.refl v
      | go i a => exact T.trans (ch i).1 ((r i).inside a)
    | go i a =>
      cases y with
      | root =>
        constructor
        · intro h; cases h
        · intro h
          exact False.elim ((ch i).2.1 (T.anti (ch i).1 (T.trans ((r i).inside a) h)))
      | go j b =>
        by_cases e : i = j
        · subst j
          constructor
          · intro h; cases h; exact ((r i).order a b).mp (by assumption)
          · intro h; exact .step (((r i).order a b).mpr h)
        · constructor
          · intro h
            have bad := anc_iff.mp h
            rw [lca_diff e] at bad
            contradiction
          · intro h
            have ne : kid i ≠ kid j := fun e' => e (inj e')
            rcases T.path (T.trans ((r i).inside a) h) ((r j).inside b) with p|p
            · exact False.elim (Rooted.distinct (ch i) (ch j) ne p)
            · exact False.elim (Rooted.distinct (ch j) (ch i) (Ne.symm ne) p)
  · intro y hy
    by_cases e : v = y
    · exact ⟨.root _,e⟩
    · obtain ⟨z,hz,zy⟩ := Rooted.descend hy e
      obtain ⟨i,rfl⟩ := all z hz
      obtain ⟨a,ea⟩ := (r i).onto y zy
      exact ⟨.go i a,ea⟩

private theorem get_injective {α : Type} {l : List α} (h : l.Nodup) :
    Function.Injective l.get := by
  intro i j e
  have p := List.pairwise_iff_getElem.mp (show List.Pairwise (· ≠ ·) l from h)
  apply Fin.ext
  by_cases hi : i.val < j.val
  · exact False.elim (p i j i.isLt j.isLt hi e)
  by_cases hj : j.val < i.val
  · exact False.elim (p j i j.isLt i.isLt hj e.symm)
  omega

theorem representAt (T : Rooted) (n : Nat) (v : T.V) (L : List T.V)
    (len : L.length ≤ n) (cover : ∀ x, T.anc v x → x ∈ L) :
    ∃ s, ∃ F : V s → T.V, Real T v s F := by
  classical
  induction n generalizing L v with
  | zero =>
    obtain ⟨a,b,e⟩ := List.append_of_mem (cover _ (T.refl _))
    simp [e] at len
  | succ n ih =>
    obtain ⟨a,b,e⟩ := List.append_of_mem (cover _ (T.refl _))
    have short : (a ++ b).length ≤ n := by
      simp only [e,List.length_append,List.length_cons] at len ⊢
      omega
    let cs := T.pts.filter (fun x => decide (T.Child v x))
    have csok (x) : x ∈ cs ↔ T.Child v x := by simp [cs,T.all]
    have nd : cs.Nodup := List.Pairwise.filter _ T.nodup
    have make (i : Fin cs.length) : ∃ s, ∃ F : V s → T.V, Real T (cs.get i) s F := by
      have child := (csok _).mp (List.get_mem cs i)
      apply ih _ _ short
      intro x hx
      have ne : x ≠ v := by
        rintro rfl
        exact child.2.1 (T.anti child.1 hx)
      have hh := cover x (T.trans child.1 hx)
      simpa only [e,List.mem_append,List.mem_cons,ne,false_or] using hh
    obtain ⟨trees,ts⟩ := Classical.skolem.mp make
    let l := List.ofFn trees
    have eq : l.length = cs.length := List.length_ofFn
    let kid (i : Fin l.length) := cs.get (i.cast eq)
    have ok (i : Fin l.length) : ∃ g : V (l.get i) → T.V, Real T (kid i) (l.get i) g := by
      have gi : l.get i = trees (i.cast eq) := List.getElem_ofFn (f := trees) (i := i.val) i.isLt
      rw [gi]
      exact ts (i.cast eq)
    obtain ⟨g,hg⟩ := Classical.skolem.mp ok
    refine ⟨_,_,combine kid ?_ ?_ ?_ g hg⟩
    · intro i j h
      exact Fin.ext (congrArg (@Fin.val cs.length) (get_injective nd (show cs.get (i.cast eq) = cs.get (j.cast eq) from h)))
    · intro i
      exact (csok _).mp (List.get_mem cs (i.cast eq))
    · intro y hy
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((csok _).mpr hy)
      exact ⟨j.cast eq.symm,rfl⟩

theorem represent (T : Rooted) : ∃ s : RT, ∃ f, Iso (fromRT s) T f := by
  obtain ⟨s,F,h⟩ := representAt T T.pts.length T.root T.pts (Nat.le_refl _) (fun x _ => T.all x)
  exact ⟨s,F,h.labels,h.order,fun y => h.onto y (T.least _)⟩

end TreeAudit

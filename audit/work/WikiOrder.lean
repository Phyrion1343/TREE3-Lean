import Tree3Standalone

/-! Independent statement of the finite problem. A tree is specified only
by a finite vertex type, its ancestor order, a root and the labels. -/

namespace TreeAudit
abbrev Rule := Fin 3 → Fin 3 → Prop

structure Rooted where
  V : Type
  pts : List V
  nodup : pts.Nodup
  all : ∀ x, x ∈ pts
  label : V → Fin 3
  anc : V → V → Prop
  root : V
  least : ∀ x, anc root x
  refl : ∀ x, anc x x
  trans : ∀ {x y z}, anc x y → anc y z → anc x z
  anti : ∀ {x y}, anc x y → anc y x → x = y
  path : ∀ {x y z}, anc x z → anc y z → anc x y ∨ anc y x

namespace Rooted

def Inf (T : Rooted) (z x y : T.V) : Prop :=
  T.anc z x ∧ T.anc z y ∧ ∀ w, T.anc w x → T.anc w y → T.anc w z

def Child (T : Rooted) (x y : T.V) : Prop :=
  T.anc x y ∧ x ≠ y ∧ ∀ z, T.anc x z → T.anc z y → z = x ∨ z = y

def Separate (T : Rooted) (v x y : T.V) : Prop :=
  ∃ i j, T.Child v i ∧ T.Child v j ∧ i ≠ j ∧ T.anc i x ∧ T.anc j y

/-- Wikipedia's descendant condition and separate directions for distinct
immediate children. The label comparison is explicitly parameterized. -/
def Wiki (R : Rule) (T U : Rooted) : Prop :=
  ∃ f : T.V → U.V, Function.Injective f ∧
    (∀ x, R (T.label x) (U.label (f x))) ∧
    (∀ x y, T.anc x y → U.anc (f x) (f y)) ∧
    ∀ v x y, T.Child v x → T.Child v y → x ≠ y → U.Separate (f v) (f x) (f y)

/-- Inf-preserving and label-preserving embeddings when R is equality. -/
def Meets (R : Rule) (T U : Rooted) : Prop :=
  ∃ f : T.V → U.V, Function.Injective f ∧
    (∀ x, R (T.label x) (U.label (f x))) ∧
    ∀ z x y, T.Inf z x y → U.Inf (f z) (f x) (f y)

def Attain (E : Rooted → Rooted → Prop) (n : Nat) :=
  ∃ x : Fin n → Rooted,
    (∀ j, (x j).pts.length ≤ j.val+1) ∧
    ∀ i j, i < j → ¬ E (x i) (x j)

def Maximum (E : Rooted → Rooted → Prop) (N : Nat) :=
  Attain E N ∧ ∀ n, Attain E n → n ≤ N

variable {T U : Rooted} {x y z u v : T.V} {R : Rule}

private theorem extremum {α : Type} (P : α → Prop) (r : α → α → Prop)
    (total : ∀ a b, P a → P b → r a b ∨ r b a)
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (l : List α) (hit : ∃ a ∈ l, P a) :
    ∃ a, P a ∧ ∀ b ∈ l, P b → r a b := by
  classical
  induction l with
  | nil => simp at hit
  | cons a l ih =>
    by_cases nonempty : ∃ b ∈ l, P b
    · obtain ⟨b,pb,best⟩ := ih nonempty
      by_cases take : P a ∧ r a b
      · refine ⟨a,take.1,?_⟩
        intro c hc pc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact (total _ _ pc pc).elim id id
        · exact trans take.2 (best _ hc pc)
      · refine ⟨b,pb,?_⟩
        intro c hc pc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact (total _ _ pc pb).resolve_left (fun e => take ⟨pc,e⟩)
        · exact best _ hc pc
    · have pa : P a := by
        obtain ⟨b,hb,pb⟩ := hit
        rcases List.mem_cons.mp hb with rfl|h
        · exact pb
        · exact False.elim (nonempty ⟨_,h,pb⟩)
      refine ⟨a,pa,?_⟩
      intro c hc pc
      rcases List.mem_cons.mp hc with rfl|h
      · exact (total _ _ pc pc).elim id id
      · exact False.elim (nonempty ⟨_,h,pc⟩)

theorem exists_inf (T : Rooted) (x y : T.V) : ∃ z, T.Inf z x y := by
  obtain ⟨z,⟨a,b⟩,e⟩ := extremum (fun w => T.anc w x ∧ T.anc w y)
    (fun i j => T.anc j i) (fun _ _ u v => T.path v.1 u.1)
    (fun h k => T.trans k h) T.pts ⟨_,T.all _,T.least _,T.least _⟩
  exact ⟨z,a,b,fun w hw kw => e w (T.all _) ⟨hw,kw⟩⟩

theorem descend (h : T.anc x y) (ne : x ≠ y) : ∃ i, T.Child x i ∧ T.anc i y := by
  obtain ⟨i,⟨xi,ni,iy⟩,e⟩ := extremum (fun w => T.anc x w ∧ x ≠ w ∧ T.anc w y)
    T.anc (fun _ _ a b => T.path a.2.2 b.2.2) (fun h k => T.trans h k) T.pts
    ⟨y,T.all _,h,ne,T.refl y⟩
  refine ⟨i,⟨xi,ni,?_⟩,iy⟩
  intro z xz zi
  by_cases hz : z = x
  · exact .inl hz
  · exact .inr (T.anti zi (e z (T.all _) ⟨xz,Ne.symm hz,T.trans zi iy⟩))

theorem distinct (h : T.Child v x) (k : T.Child v y) (ne : x ≠ y) : ¬ T.anc x y := by
  intro e
  exact ne ((k.2.2 x h.1 e).resolve_left (Ne.symm h.2.1))

theorem Separate.inf (s : T.Separate v x y) : T.Inf v x y := by
  obtain ⟨i,j,a,b,ne,ix,jy⟩ := s
  refine ⟨T.trans a.1 ix,T.trans b.1 jy,?_⟩
  intro w wx wy
  rcases T.path wx ix with wi|iw
  · rcases T.path wi a.1 with wv|vw
    · exact wv
    · rcases a.2.2 w vw wi with rfl|e
      · exact T.refl _
      · subst w
        rcases T.path wy jy with ij|ji
        · exact False.elim (distinct a b ne ij)
        · exact False.elim (distinct b a (Ne.symm ne) ji)
  · rcases T.path (T.trans iw wy) jy with ij|ji
    · exact False.elim (distinct a b ne ij)
    · exact False.elim (distinct b a (Ne.symm ne) ji)

theorem Inf.split (e : T.Inf v x y) (hx : v ≠ x) (hy : v ≠ y) : T.Separate v x y := by
  obtain ⟨i,hi,ix⟩ := descend e.1 hx
  obtain ⟨j,hj,jy⟩ := descend e.2.1 hy
  refine ⟨i,j,hi,hj,?_,ix,jy⟩
  rintro rfl
  exact hi.2.1 (T.anti hi.1 (e.2.2 i ix jy))

theorem wiki_iff : Wiki R T U ↔ Meets R T U := by
  constructor
  · rintro ⟨f,inj,lab,anc,sep⟩
    refine ⟨f,inj,lab,?_⟩
    intro v x y e
    refine ⟨anc _ _ e.1,anc _ _ e.2.1,?_⟩
    intro w wx wy
    by_cases ex : v = x
    · subst x; exact wx
    by_cases ey : v = y
    · subst y; exact wy
    obtain ⟨i,j,hi,hj,ne,ix,jy⟩ := e.split ex ey
    obtain ⟨a,b,ha,hb,ab,ai,bj⟩ := sep _ _ _ hi hj ne
    have s : U.Separate (f v) (f x) (f y) :=
      ⟨a,b,ha,hb,ab,U.trans ai (anc _ _ ix),U.trans bj (anc _ _ jy)⟩
    exact s.inf.2.2 w wx wy
  · rintro ⟨f,inj,lab,meets⟩
    refine ⟨f,inj,lab,?_,?_⟩
    · intro x y h
      exact (meets x x y ⟨T.refl _,h,fun _ e _ => e⟩).2.1
    · intro v x y hx hy ne
      have e : T.Separate v x y := ⟨_,_,hx,hy,ne,T.refl _,T.refl _⟩
      exact (meets v x y e.inf).split (fun h => hx.2.1 (inj h)) (fun h => hy.2.1 (inj h))

end Rooted
end TreeAudit

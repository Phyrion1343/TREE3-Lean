import ExactRecursion

/-! The combinatorial part of the FGH construction. All embedding tests use
Tree3.Emb, including its descent constructor. -/
namespace Tree3.Position
open RT Comb Binary Exact

def mark := up 1 (line 0 2)
def frame (u v : RT) := node 0 [mark,u,v]
def box (a x : RT) := node 0 [a,a,x]
def tagged (t : RT) := node 0 [leaf 1,t]
def game (u a x : RT) := frame u (tagged (box a x))

variable {u v U V a b x y : RT}

theorem mark_one : Emb (leaf 1) mark := leaf_node _ _

theorem below {t : RT} {l : List RT} {c : Color} (h : t ∈ l) :
    Emb t (node c l) := .down h (.refl _)

theorem mark_frame (u v : RT) : Emb mark (frame u v) := below (by simp)

theorem safe_of_plain (h : Absent 1 u) : ¬ Emb mark u :=
  fun he => h (mark_one.trans he)

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

/-- One branch is forced by the distinguished four-vertex tree.
The other branches cannot switch because exactly one is monochrome. -/
theorem frame_reflect (hu : Absent 1 U) (hv : ¬ Emb mark V)
    (hv1 : Emb (leaf 1) v) (h : Emb (frame u v) (frame U V)) :
    Emb u U ∧ Emb v V := by
  have hum := safe_of_plain hu
  rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨_,f,hf,r⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · have lt := child_lt (y := frame u v) (x := mark) (by simp [frame,kids])
      exact False.elim ((Nat.not_le.mpr lt) e.size_le)
    · exact False.elim (hum ((mark_frame _ _).trans e))
    · exact False.elim (hv ((mark_frame _ _).trans e))
  · have h0 : f 0 = 0 := by
      have e := r 0
      rcases three (f 0) with z|z|z
      · exact z
      · rw [z] at e; exact False.elim (hum e)
      · rw [z] at e; exact False.elim (hv e)
    have h2 : f 2 = 2 := by
      have e := r 2
      rcases three (f 2) with z|z|z
      · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) (hf (z.trans h0.symm)))
      · rw [z] at e; exact False.elim (hu (hv1.trans e))
      · exact z
    have h1 : f 1 = 1 := by
      rcases three (f 1) with z|z|z
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (hf (z.trans h0.symm)))
      · exact z
      · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (hf (z.trans h2.symm)))
    have r1 := r 1
    have r2 := r 2
    rw [h1] at r1
    rw [h2] at r2
    exact ⟨r1,r2⟩

theorem tagged_reflect (h : Emb (tagged a) (tagged b)) : Emb a b := by
  have ha : Emb a (tagged a) := below (by simp)
  rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨_,f,hf,r⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · have hh := e.size_le
      simp [leaf,sz,forestSize] at hh
    · exact ha.trans e
  · have f2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have e := r 1
    rcases f2 (f 1) with z|z
    · rw [z] at e
      have e0 := r 0
      rcases f2 (f 0) with w|w
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (hf (w.trans z.symm)))
      · rw [w] at e0
        exact Emb.trans (show Emb a (leaf 1) from e) e0
    · rw [z] at e; exact e

private theorem box_not_fig (d : Nat) : ¬ Fig 0 d (box a x) := by
  intro h
  cases h

private theorem image3 (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    (f 0 = 0 ∨ f 0 = 1 ∨ f 1 = 0 ∨ f 1 = 1) ∧ (f 2 = 2 ∨ f 0 = 2 ∨ f 1 = 2) := by
  have ne01 : f 0 ≠ f 1 := fun e => (by decide : (0 : Fin 3) ≠ 1) (hf e)
  have ne02 : f 0 ≠ f 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (hf e)
  have ne12 : f 1 ≠ f 2 := fun e => (by decide : (1 : Fin 3) ≠ 2) (hf e)
  omega

/-- The counter can only increase under embedding. At equal counters,
the two duplicate children cancel and the payload must embed. -/
theorem box_reflect (hy : K 0 y) (h : Emb (box a x) (box b y)) :
    Emb a b ∧ (a = b → Emb x y) := by
  have ha : Emb a (box a x) := below (by simp)
  have sub (e : Emb (box a x) b) : Emb a b ∧ (a = b → Emb x y) := by
    refine ⟨ha.trans e,?_⟩
    rintro rfl
    have lt := child_lt (y := box a x) (x := a) (by simp [box,kids])
    exact False.elim ((Nat.not_le.mpr lt) e.size_le)
  rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨_,f,hf,r⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact sub e
    · exact sub e
    · exact False.elim (box_not_fig 2 ((K_fig hy).down e))
  · have g := image3 f hf
    constructor
    · rcases g.1 with z|z|z|z
      · have e := r 0; rw [z] at e; exact e
      · have e := r 0; rw [z] at e; exact e
      · have e := r 1; rw [z] at e; exact e
      · have e := r 1; rw [z] at e; exact e
    · rintro rfl
      have h2 := r 2
      rcases three (f 2) with z|z|z
      · rw [z] at h2
        rcases g.2 with w|w|w
        · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (z.symm.trans w))
        · have e := r 0; rw [w] at e; exact (show Emb x a from h2).trans e
        · have e := r 1; rw [w] at e; exact (show Emb x a from h2).trans e
      · rw [z] at h2
        rcases g.2 with w|w|w
        · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (z.symm.trans w))
        · have e := r 0; rw [w] at e; exact (show Emb x a from h2).trans e
        · have e := r 1; rw [w] at e; exact (show Emb x a from h2).trans e
      · rw [z] at h2; exact h2

theorem plain_fig {c : Color} (ne : c ≠ 0) (hx : K 0 x) : Absent c x := by
  intro e
  have h := (K_fig hx).down e
  cases h
  exact ne rfl

theorem safe_node {l : List RT} (h : All (fun t => ¬ Emb mark t) l) :
    ¬ Emb mark (node 0 l) := by
  intro he
  rcases Emb.node_iff.mp he with ⟨t,ht,e⟩|⟨e,_⟩
  · exact h t ht e
  · exact (by decide : (1 : Color) ≠ 0) e

theorem safe_tagged (ha : ¬ Emb mark a) (hx : K 0 x) :
    ¬ Emb mark (tagged (box a x)) := by
  have hx' := safe_of_plain (plain_fig (by decide) hx)
  have h1 : ¬ Emb mark (leaf 1) := by
    intro h
    have := h.size_le
    exact (by decide : ¬ (4 ≤ 1)) this
  have h2 : ¬ Emb mark (box a x) := by
    apply safe_node
    simp [All,ha,hx']
  apply safe_node
  simp [All,h1,h2]

theorem game_reflect (hu : Absent 1 U) (hb : ¬ Emb mark b)
    (hy : K 0 y) (h : Emb (game u a x) (game U b y)) :
    Emb u U ∧ Emb a b ∧ (a = b → Emb x y) := by
  have r := frame_reflect hu (safe_tagged hb hy) (below (by simp)) h
  exact ⟨r.1, box_reflect hy (tagged_reflect r.2)⟩

theorem game_eligible (hu : Absent 2 u) (ha : Absent 2 a)
    (hx : K 0 x) : Eligible (game u a x) := by
  have hx' : Absent 2 x := plain_fig (by decide) hx
  have h1 : Absent 2 (leaf 1) := absent_leaf (by decide)
  have hm : Absent 2 mark :=
    absent_up (by decide) (absent_up (by decide)
      (absent_up (by decide) (absent_leaf (by decide))))
  have h2 : Absent 2 (box a x) := by
    apply absent_node (by decide)
    simp [All,ha,hx']
  have h3 : Absent 2 (tagged (box a x)) := by
    apply absent_node (by decide)
    simp [All,h1,h2]
  constructor
  · apply absent_node (by decide)
    simp [All,hm,hu,h3]
  · intro h
    cases h

theorem game_size (u a x : RT) : sz (game u a x) = sz x + (8 + sz u + 2*sz a) := by
  unfold game frame tagged box
  simp only [sz,forestSize,show sz mark = 4 by rfl,show sz (leaf 1) = 1 by rfl]
  omega

end Tree3.Position

import Tree3.Degree
namespace Tree3
open RT Comb Binary Grid

def paint (c : Color) : RT → RT
  | node _ l => node c (l.map (paint c))

theorem Emb.paint_mono {a b : RT} (e : Emb a b) (c : Color) : Emb (paint c a) (paint c b) := by
  induction e with
  | @down x y z mem _ ih =>
    cases z with
    | node d l =>
      rw [paint]
      exact .down (List.mem_map.mpr ⟨_,mem,rfl⟩) ih
  | @root d l m f inj _ ih =>
    rw [paint,paint]
    let g (i : Fin (l.map (paint c)).length) : Fin (m.map (paint c)).length :=
      (f (i.cast (List.length_map _))).cast (List.length_map _).symm
    refine .root g ?_ ?_
    · intro i j he
      have hev := congrArg Fin.val he
      have eq := inj (Fin.ext hev)
      have ev := congrArg Fin.val eq
      exact Fin.ext ev
    · intro i
      simp only [List.get_eq_getElem,List.getElem_map]
      exact ih (i.cast (List.length_map _))

theorem paint_wrap (c : Color) (n : Nat) (x : RT) :
    paint c (wrap c n x) = wrap c n (paint c x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrap,up,paint,List.map_cons,List.map_nil,ih]

namespace Brush
def branch (c d : Color) (t : RT) := pair c (leaf d) t

def brush (c d : Color) : Nat → RT
  | 0 => leaf c
  | n+1 => branch c d (brush c d n)

def mixed (c d : Color) (k : Nat) (p : Pair) :=
  wrap c k (branch c d (wrap c p.1 (branch c d (line c p.2))))

variable {c d : Color} {m n s : Nat} {x t : RT}

theorem brush_sub (c d : Color) (le : m ≤ n) : Emb (brush c d m) (brush c d n) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (pair_r _ _ _)

theorem unroll (e : Emb t (brush c d n)) (k : Nat) :
    Emb (wrap c k t) (brush c d (n+k)) := by
  induction k with
  | zero => exact e
  | succ k ih => exact root_emb (Matches.skip _ (Matches.cons ih (Matches.nil _)))

theorem growing (c d : Color) (s : Nat) :
    Emb (mixed c d s (s,s)) (brush c d (3*s+2)) := by
  have h : Emb (line c s) (brush c d s) := by
    have u := unroll (c := c) (d := d) (n := 0) (t := leaf c) (.refl _) s
    rw [Nat.zero_add] at u; exact u
  have add {y : RT} {k : Nat} (e : Emb y (brush c d k)) :
      Emb (branch c d y) (brush c d (k+1)) := pair_mono (.refl _) e
  rw [show 3*s+2 = s+1+s+1+s by omega]
  exact unroll (add (unroll (add h) s)) s

theorem mixed_paint (c d : Color) (k : Nat) (p : Pair) :
    paint c (mixed c d k p) = two c (pt k p) := by
  simp only [mixed,branch,pair,line,paint_wrap,paint,leaf,List.map_cons,List.map_nil]
  rfl

theorem mixed_iff {i j : Nat} {p q : Pair} (e : Emb (mixed c d i p) (mixed c d j q)) :
    i ≤ j ∧ dom2 p q := by
  have h := e.paint_mono c
  rw [mixed_paint,mixed_paint] at h
  exact pt_dom.mp (two_iff.mp h)

theorem mixed_size (c d : Color) (k : Nat) (p : Pair) :
    sz (mixed c d k p) = k+p.1+p.2+5 := by
  simp only [mixed,branch,size_wrap,size_pair,size_line,show sz (leaf d) = 1 by rfl]
  omega

theorem compress (c d : Color) (s k : Nat) (p : Pair) :
    Fits s (mixed c d k p) (mixed c d s (s,s)) := by
  have step {a b : RT} (n : Nat) (f : Fits s a b) :
      Fits s (wrap c n (branch c d a)) (wrap c s (branch c d b)) :=
    (Fits.wrap_cut s n _ _).trans
      ((Fits.pair_mono (Fits.of_emb (.refl _)) f).wrap_mono _)
  exact step k (step p.1 (Fits.wrap_cut s p.2 _ _))

theorem mixed_out (γ : Color) (h : c ≠ d) (k : Nat) (p : Pair) :
    ¬ Pure γ (mixed c d k p) := by
  intro hp
  have root : Pure γ (branch c d (wrap c p.1 (branch c d (line c p.2)))) :=
    hp.down (sub_wrap _ _ _)
  by_cases eq : c = γ
  · subst γ; exact root.absent (Ne.symm h) (pair_l _ _ _)
  · exact root.absent eq (leaf_node _ _)

theorem triple (γ : Color) (ne : c ≠ d) (h : Emb (brush c d (3*s+2)) t) :
    TripleAt s (fun z => ¬ Pure γ z) t := by
  have fam (i : Nat) (hi : i ≤ 1) : Family s (fun z => ¬ Pure γ z) t (mixed c d i) := by
    refine ⟨mixed_out γ ne i,?_,?_,?_⟩
    · intro p; rw [mixed_size]; omega
    · intro p q bad e
      obtain ⟨_,a,b⟩ := mixed_iff e
      omega
    · intro p z hz e
      exact ((compress c d s i p _ hz e).trans (growing _ _ _)).trans h
  exact ⟨_,_,fam 1 (by decide),fam 0 (by decide),fun _ _ e => by have := (mixed_iff e).1; omega⟩

theorem universal {n : Nat} (h : Fig c n t) : Emb t (brush c c (sz t)) := by
  induction h with
  | tip => exact leaf_node _ _
  | @stem d t _ ih =>
    rw [show sz (up c t) = sz t+1 by simp [up,sz,forestSize]]
    exact root_emb (Matches.skip _ (Matches.cons ih (Matches.nil _)))
  | @left d t _ ih =>
    have h : Emb (fork c t) (brush c c (sz t+1)) := pair_mono (.refl _) ih
    exact h.trans (brush_sub _ _ (by rw [size_fork]; omega))
  | @right d t _ ih =>
    have h : Emb (fork c t) (brush c c (sz t+1)) := pair_mono (.refl _) ih
    apply (swap_emb _ _ _).trans (h.trans (brush_sub _ _ ?_))
    simp only [sz,forestSize,leaf]; omega

end Brush
open Brush

def NoBrush (s : Nat) (t : RT) := ∀ c d, ¬ Emb (brush c d (3*s+2)) t

theorem Restrictions.brush {s : Nat} {l : List RT} (h : Restrictions s l) :
    ∀ t ∈ l, NoBrush s t := by
  intro t ht c d e
  by_cases eq : c = d
  · subst d
    obtain ⟨y,⟨n,fig⟩,le,no⟩ := h.combs c
    exact no t ht (((universal fig).trans (brush_sub _ _ (by omega))).trans e)
  · obtain ⟨γ,ban⟩ := h.binary
    exact ban _ ht (triple γ eq e)
end Tree3

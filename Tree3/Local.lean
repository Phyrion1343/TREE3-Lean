import Tree3.Inside

namespace Tree3
open Comb Records Book

/-- Two local extraction statements. Their types contain no reference to
TREE, longest sequences, tower heights or decimal numerals. -/
def ExtractPair : Prop :=
  ∀ (c : Color) (i : Nat) (t : RT) (w : Word),
    10^16 ≤ i → TreeWord t w → Outside c t → 2 ≤ bigCount i w →
      ∃ f, Family i (Outside c) t f

def ExtractTriple : Prop :=
  ∀ (c : Color) (i : Nat) (t : RT) (w : Word),
    10^16 ≤ i → TreeWord t w → ¬ World c t → 3 ≤ bigCount i w →
      TripleAt i (fun z => ¬ World c z) t

theorem skeleton_of_local (pairs : ExtractPair) (triples : ExtractTriple) : SkeletonGoal := by
  intro s l res c
  classical
  have hs := res.large
  have hx (x : RT) : ∃ w, x ∈ l → TreeWord x w ∧ w.length ≤ dim s := by
    by_cases h : x ∈ l
    · obtain ⟨w,hw⟩ := word_bounded hs (res.bounded x h)
      exact ⟨w,fun _ => hw⟩
    · exact ⟨[],fun hx => False.elim (h hx)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp hx
  obtain ⟨valid,bud⟩ := good_code (f := f) (P := fun t => t ∈ l) (d := dim s) hf
  obtain ⟨low,high⟩ := dim_bounds hs
  refine ⟨dim s,code (dim s) f,low,high,valid,bud,?_,?_,?_⟩
  · intro t ht out cnt
    exact triples c s _ _ hs (hf _ ht).1 out (count3 (by omega) cnt)
  · intro t ht hw i hi cnt
    exact inside (by omega) (hf _ ht).1 hw (count3 (by omega) cnt)
  · intro t ht out i hi cnt
    exact pairs c i _ _ (by omega) (hf _ ht).1 out (count2 (by omega) cnt)

theorem shape_of_local (pairs : ExtractPair) (triples : ExtractTriple) : ShapeGoal :=
  shape_of_skeleton (skeleton_of_local pairs triples)

theorem digits_of_local (pairs : ExtractPair) (triples : ExtractTriple) :
    TREE3 % (10^100) =
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  digits_of_skeleton (skeleton_of_local pairs triples)

theorem final_of_local (pairs : ExtractPair) (triples : ExtractTriple) : FinalGoal :=
  final_of_skeleton (skeleton_of_local pairs triples)

end Tree3

import Tree3.Extract

namespace Tree3

theorem skeleton : SkeletonGoal :=
  skeleton_of_local extract_pair extract_triple

theorem shape (N : Nat) (h : IsTREE3 N) : ∃ m, 110 ≤ m ∧ N + 1 = 4 * tower m :=
  shape_of_skeleton skeleton N h

theorem tree3_mod :
    TREE3 % (10^100) =
    7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  digits_of_local extract_pair extract_triple

theorem final_result : ∃ N, IsTREE3 N ∧ N % (10^100) = C :=
  final_of_skeleton skeleton

theorem mod_of_maximum {N : Nat} (h : IsTREE3 N) : N % (10^100) = C := by
  obtain ⟨m,hm,e⟩ := shape N h
  exact decimal hm e

end Tree3

import Tree3.Card

namespace Tree3
open V

/-- Vertex-level version of the problem, indexed from zero. The quantifier
over f does not fix the image of the root or order the target directions. -/
def VertexReach (n : Nat) : Prop :=
  ∃ x : Fin n → RT,
    (∀ i, (vertices (x i)).length ≤ 1 + i.val) ∧
    ∀ i j, i < j → ¬ ∃ f : V (x i) → V (x j),
      Function.Injective f ∧ (∀ a, label (f a) = label a) ∧
        ∀ a b, lca (f a) (f b) = f (lca a b)

theorem vertex_reach_iff (n : Nat) : VertexReach n ↔ Reach n := by
  constructor
  · rintro ⟨x,len,bad⟩
    let y := fun i => if h : i < n then x ⟨i,h⟩ else RT.node 0 []
    refine ⟨y,?_,?_⟩
    · intro i hi
      simpa only [y,dif_pos hi,size_vertices] using len ⟨i,hi⟩
    · intro i j ij hj e
      have hi := Nat.lt_trans ij hj
      simp only [y,dif_pos hi,dif_pos hj] at e
      obtain ⟨f,hf⟩ := of_emb e
      exact bad ⟨i,hi⟩ ⟨j,hj⟩ ij ⟨f,hf.inj,hf.tag,hf.meet⟩
  · rintro ⟨x,len,bad⟩
    refine ⟨fun i => x i.val,fun i => by rw [size_vertices]; exact len _ i.isLt,?_⟩
    rintro i j ij ⟨f,inj,tag,meet⟩
    exact bad _ _ ij j.isLt (to_emb ⟨f,inj,tag,meet⟩)

/-- The maximum exists and has the claimed decimal ending, in the
vertex-level formulation. -/
theorem vertex_result :
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      N % 10^100 =
      7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943 :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n h => tree3_spec.2 n ((vertex_reach_iff _).mp h),tree3_mod⟩

end Tree3

import Tree3.Existence
import Tree3.Tail
import Tree3.Decimal

namespace Tree3
open Comb

theorem reach_iff {n : Nat} : Reach n ↔ ∃ l, Run sz Emb 1 l ∧ l.length = n := by
  constructor
  · rintro ⟨x,c,b⟩
    refine ⟨List.ofFn (fun i : Fin n => x i.val),Run.iff_indices.mpr ⟨?_,?_⟩,List.length_ofFn⟩
    · intro i hi
      rw [List.getElem_ofFn]
      exact c i (by simpa using hi)
    · rw [List.pairwise_iff_getElem]
      intro i j _ hj lt
      rw [List.getElem_ofFn,List.getElem_ofFn]
      exact b i j lt (by simpa using hj)
  · rintro ⟨l,h,rfl⟩
    let x := fun i : Nat => l[i]?.getD (RT.node 0 [])
    have f (i) (hi : i < l.length) : x i = l[i] := by simp [x,hi]
    refine ⟨x,?_,?_⟩
    · intro i hi
      rw [f i hi]; exact (Run.iff_indices.mp h).1 i hi
    · intro i j hij hj
      have hi := Nat.lt_trans hij hj
      rw [f i hi,f j hj]
      exact List.pairwise_iff_getElem.mp h.pairwise i j hi hj hij

/-- An outside tree cannot occur as a subshape of any allowed tail tree.
This formulation is invariant under permutations of child slots. -/
def Outside (c : Color) (x : RT) := ∀ y, K c y → ¬ Emb x y

def ShapeGoal := ∀ N, IsTREE3 N → ∃ m, 110 ≤ m ∧ N+1 = 4*tower m

def FinalGoal := ∃ N, IsTREE3 N ∧ N % (10^100) = C

/-- Structural condition before stable partition, with positions starting at 1.
No optimality, tower identity or arithmetic is built into this condition. -/
def Frontier (N : Nat) : Prop :=
  ∃ (c : Color) (u l : List RT), Run sz Emb 1 (u++l) ∧ (u++l).length = N ∧
    2^32 ≤ 1+u.length ∧ All (Outside c) u ∧
    (∀ y ∈ l, K c y ∨ (Outside c y ∧ sz y ≤ 1+u.length))

def FrontierGoal := ∀ N, IsTREE3 N → Frontier N

theorem IsTREE3.bound {N : Nat} (hn : IsTREE3 N) {l : List RT} (h : Run sz Emb 1 l) :
    l.length ≤ N := hn.2 _ (reach_iff.mpr ⟨_,h,rfl⟩)

theorem IsTREE3.compete {N : Nat} {c : Color} {u : List RT}
    (hn : IsTREE3 N) (h : Run sz Emb 1 u) (ho : All (Outside c) u) :
    Dominates c (1+u.length) (N+1) := by
  intro l hl kl
  have b := hn.bound (h.append hl (fun _ hx _ hy => ho _ hx _ (kl _ hy)))
  rw [List.length_append] at b
  omega

theorem shape_of_frontier {N : Nat} (hn : IsTREE3 N) (h : Frontier N) :
    ∃ m, 110 ≤ m ∧ N+1 = 4*tower m := by
  obtain ⟨c,u,l,run,eq,hk,hu,cases'⟩ := h
  obtain ⟨ru,rl,cross⟩ := run.split
  let P := fun t => Outside c t ∧ sz t ≤ 1+u.length ∧ t ∈ l
  have cov (y) (hy : y ∈ l) : P y ∨ K c y := by
    rcases cases' _ hy with h | ⟨ho,hb⟩
    · exact .inr h
    · exact .inl ⟨ho,hb,hy⟩
  obtain ⟨v,t,len,rv,rt,pv,kt⟩ := rl.partition cov (fun _ _ e => e.2.1)
  have newrun := ru.append rv (fun x hx y hy => cross x hx y (pv _ hy).2.2)
  have newout : All (Outside c) (u++v) := fun x hx =>
    (List.mem_append.mp hx).elim (hu _) (fun hv => (pv _ hv).1)
  have best := hn.compete newrun newout
  rw [List.length_append] at eq
  rw [List.length_append,← Nat.add_assoc] at best
  have total : 1+u.length+v.length+t.length = N+1 := by omega
  rw [← total] at best ⊢
  exact K_shape (by omega) rt kt best

theorem shape_of_frontierGoal (h : FrontierGoal) : ShapeGoal :=
  fun N hn => shape_of_frontier hn (h N hn)

theorem digits_of_frontier (h : Frontier TREE3) : TREE3 % (10^100) = C := by
  obtain ⟨_,hm,he⟩ := shape_of_frontier tree3_spec h
  exact decimal hm he

theorem final_of_shape (h : ShapeGoal) : FinalGoal := by
  obtain ⟨_,hm,he⟩ := h TREE3 tree3_spec
  exact ⟨TREE3,tree3_spec,decimal hm he⟩

theorem final_of_frontierGoal (h : FrontierGoal) : FinalGoal :=
  final_of_shape (shape_of_frontierGoal h)

end Tree3

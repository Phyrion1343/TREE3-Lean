import Phi.Index
import Phi.Seed
import Phi.FiniteWindow

/-! Bounds on the three-label TREE value. Addition here is ordinal
addition. The exponent two on the upper function denotes composition. -/
namespace Tree3
open Phi

theorem tree3_fgh :
    let α := ordinalSum (φω 3) (φω 0)
    f α 3 < TREE3 ∧ TREE3 < f α (f α 3) := by
  dsimp only
  rw [ordinary_Λ]
  exact ⟨Seed.lower,upper⟩

theorem tree3_fgh_strong (z : Nat) (h : f (φω 1) 3 ≤ z) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) z := by
  rw [ordinary_Λ]
  rw [φω_eq,f_small (.high _) (high_lt (by decide))] at h
  exact upper_strong z h

/-- Independent of the recursive presentation of tree embedding in the
statement. This uses the actual vertex, label and LCA specification. -/
theorem vertex_fgh :
    let α := ordinalSum (φω 3) (φω 0)
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      f α 3 < N ∧ N < f α (f α 3) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh⟩

/-- All sufficiently large outer arguments work, with an explicit
threshold involving only finite-arity φ and the first common fixed point. -/
theorem tree3_fgh_threshold (z : Nat)
    (h : f three (f (φ [next (multiple (φω 0) 4)]) (f three 3)) ≤ z) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) z := by
  rw [ordinary_Λ]
  rw [β_eq,f_small three_nf (three_low _),
    f_small β_nf (lt_trans β_lt (lt_trans (τ_small 2).lt (high_lt (by decide))))] at h
  exact upper_threshold z h

/-- Both comparisons between upper bounds are strict comparisons of
natural numbers, including the change of input in the outer function. -/
theorem tree3_fgh_tighter :
    let α := ordinalSum (φω 3) (φω 0)
    let d := φ [next (multiple (φω 0) 4)]
    let z := f three (f d (f three 3))
    f α 3 < TREE3 ∧ TREE3 < f α z ∧
      f α z < f α (f (next d) 3) ∧ f α (f (next d) 3) < f α (f (φω 1) 3) := by
  dsimp only
  refine ⟨tree3_fgh.1,tree3_fgh_threshold _ (Nat.le_refl _),?_⟩
  have low := lt_trans (τ_small 2).lt (high_lt (show 1 < 3 by decide))
  have e := lt_trans β_lt low
  rw [ordinary_Λ,Λ_eq,β_eq,f_small three_nf (three_low _),f_small β_nf e,
    f_small β_nf.next ((lim_S _).closed (.high _) β_nf e),
    φω_eq,f_small (.high _) (high_lt (by decide))]
  exact ⟨target_lt launch,target_lt (by have := next_cover; have := previous_gap; omega)⟩

/-- The strengthened two-sided bound for the vertex formulation. -/
theorem vertex_fgh_tighter :
    let α := ordinalSum (φω 3) (φω 0)
    let d := φ [next (multiple (φω 0) 4)]
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      f α 3 < N ∧ N < f α (f three (f d (f three 3))) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),
    tree3_fgh_tighter.1,tree3_fgh_tighter.2.1⟩

end Tree3

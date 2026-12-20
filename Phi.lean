import Phi.Index
import Phi.Seed
import Phi.Early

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

end Tree3

import Phi.Twice
import Phi.Early

namespace Phi
open Tree3

theorem θ_eq : φ [multiple (φω 0) 3] = θ := block_power_eq (by decide)
theorem θ_B : θ < B := lt_trans θ_β (lt_trans β_lt
  (lt_trans (τ_small 2).lt (high_lt (by decide))))

theorem at_V : F three (F V first) ≤ F (next V) 3 := by
  have e := two_cover (NF.high 0) (lim_S 0) (three_low 0) (by rw [wt_S]; decide)
  change F V first ≤ F V (F V 3) at e
  have a : first < F V first := F_gt _ _
  have big := first_huge
  have le := Nat.le_trans (three_mono e)
    (F_le three_nf (.high 0) (.inl (three_low 0)) (by have := three_cost; omega))
  rw [F,hier_succ _ _ (.high 0)]
  exact Nat.le_trans le (Nat.le_of_lt (F_gt _ _))

theorem VV_eq : ordinalSum (φω 0) (φω 0) = V ⊞ V := by
  have t := multiple_eq 2
  rw [multiple, multiple_eq, blocks, blocks,(NF.high 0).addZ,φω_eq] at t
  rw [φω_eq]
  rw [blocks,blocks,blocks,(NF.high 0).addZ] at t
  exact t

theorem VV_B : V ⊞ V < B := add_lt (.high 0) (.high 0) (.high 3) V_lt V_lt (.high 3)

theorem VV_gap : 12*F (next V) 3+16 ≤ F (V ⊞ V) 3 := by
  have p := (NF.high 0).next
  have h : next V < V ⊞ V := add_left_lt (.high 0) .unit (.high 0)
    (op_high (by simp [Z_lt (Atom.high _)]))
  have k := F_le p.next ((NF.high 0).add (.high 0)) (next_le p ((NF.high 0).add (.high 0)) h)
    (x := 3) (by have := p.next_wt; have s := (NF.high 0).next_wt; rw [wt_S] at s; omega)
  apply Nat.le_trans _ k
  rw [F,hier_succ _ _ p]
  apply Nat.le_trans _ (second (F_gt _) (by decide))
  change 12*F (next V) 3+16 ≤ F (next V) (F (next V) 3)
  have lo := lt_trans (three_low 0) (NF.high 0).lt_next
  have b : first ≤ F (next V) 3 := F_le three_nf p (.inl lo) (by have := three_cost; omega)
  have := first_huge
  have := surplus p (.inl lo) (n := F (next V) 3) (by omega)
  unfold V at *
  omega

theorem cutoff_lt : target cubic < target (F (next θ) 3) := target_lt cubic_gap
theorem previous_lt : target (F (next θ) 3) < target threshold := target_lt cutoff_gap

end Phi

namespace Tree3
open Phi

/-- A concise interval using the same outer function and the same input. -/
theorem tree3_fgh_interval :
    let V₀ := φω 0
    let α := ordinalSum (φω 3) V₀
    let d := φ [multiple V₀ 3]
    f α (f (ordinalSum V₀ V₀) 3) < TREE3 ∧ TREE3 < f α (f (next d) 3) := by
  dsimp only
  rw [ordinary_Λ,θ_eq,VV_eq,f_small ((NF.high 0).add (.high 0)) VV_B,
    f_small θ_nf.next ((lim_S 3).closed (.high 3) θ_nf θ_B)]
  exact ⟨by rw [Λ_eq]; exact Seed.lower_double (Nat.le_refl _),
    upper_cubic _ (by have := cubic_gap; omega)⟩

theorem tree3_fgh_below (x : Nat) (h : x ≤ f (ordinalSum (φω 0) (φω 0)) 3) :
    f (ordinalSum (φω 3) (φω 0)) x < TREE3 := by
  rw [ordinary_Λ,Λ_eq]
  rw [VV_eq,f_small ((NF.high 0).add (.high 0)) VV_B] at h
  exact Seed.lower_double h

theorem tree3_fgh_next_lower :
    let V₀ := φω 0
    let α := ordinalSum (φω 3) V₀
    f α 3 < f α (f (next V₀) 3) ∧
      f α (f (next V₀) 3) < f α (f (ordinalSum V₀ V₀) 3) ∧
      f α (f (ordinalSum V₀ V₀) 3) < TREE3 := by
  dsimp only
  refine ⟨?_,?_,tree3_fgh_interval.1⟩
  · rw [ordinary_Λ,Λ_eq,φω_eq,f_small (NF.high 0).next
      ((lim_S 3).closed (.high 3) (.high 0) V_lt)]
    have h : first ≤ F (next Phi.V) 3 := F_le three_nf (NF.high 0).next
      (.inl (lt_trans (three_low 0) (NF.high 0).lt_next)) (by have := three_cost; omega)
    exact target_lt (by have := first_huge; unfold Phi.V at h; omega)
  · rw [ordinary_Λ,Λ_eq,VV_eq,φω_eq,f_small (NF.high 0).next
      ((lim_S 3).closed (.high 3) (.high 0) V_lt),f_small ((NF.high 0).add (.high 0)) VV_B]
    exact target_lt VV_gap

/-- Every argument up to 500 applications of F_V to 3 is too small. -/
theorem tree3_fgh_floor (x : Nat) (h : x ≤ iter (f (φω 0)) 500 3) :
    f (ordinalSum (φω 3) (φω 0)) x < TREE3 := by
  rw [ordinary_Λ,Λ_eq]
  rw [φω_eq,f_small (.high _) V_lt] at h
  exact Seed.lower_steps (Nat.le_refl _) h

/-- A controlled index at or below V cannot replace the previous middle
index in this particular upper-bound expression. -/
theorem tree3_fgh_exclusion (a : T) (n : NF a) (le : a ≤ φω 0)
    (w : wt a ≤ 1+3*(f three 3+1)) :
    f (ordinalSum (φω 3) (φω 0)) (f three (f a (f three 3))) < TREE3 := by
  rw [φω_eq] at le
  rw [f_small three_nf (three_low _)] at w
  rw [ordinary_Λ,Λ_eq,f_small three_nf (three_low _),f_small n (le_lt le V_lt)]
  have k := Nat.le_trans (three_mono (F_le n (.high 0) le w)) at_V
  rw [show F (next Phi.V) 3 = iter (F Phi.V) 4 3 from hier_succ _ _ (.high 0) 3] at k
  exact Seed.lower_steps (by decide : 4 ≤ 500) k

theorem tree3_fgh_comparison :
    let α := ordinalSum (φω 3) (φω 0)
    let d := φ [multiple (φω 0) 3]
    let b := φ [next (multiple (φω 0) 4)]
    let z := f three (f d (f d 3))
    TREE3 < f α z ∧ f α z < f α (f (next d) 3) ∧
      f α (f (next d) 3) < f α (f three (f b (f three 3))) := by
  dsimp only
  have low := lt_trans β_lt (lt_trans (τ_small 2).lt (high_lt (show 1 < 3 by decide)))
  rw [ordinary_Λ,θ_eq,β_eq,f_small three_nf (three_low _),f_small θ_nf θ_B,
      f_small θ_nf.next ((lim_S 3).closed (.high 3) θ_nf θ_B),f_small β_nf low]
  refine ⟨upper_cubic _ (Nat.le_refl _),?_⟩
  rw [Λ_eq]
  exact ⟨cutoff_lt,previous_lt⟩

theorem vertex_fgh_interval :
    let V₀ := φω 0
    let α := ordinalSum (φω 3) V₀
    let d := φ [multiple V₀ 3]
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      f α (f (ordinalSum V₀ V₀) 3) < N ∧ N < f α (f (next d) 3) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh_interval⟩

end Tree3

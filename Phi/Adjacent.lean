import Phi.Interval
import Phi.Offsets

/-! At input 3 the two indices are consecutive. The sharper interval
uses the same index V·3 on both sides and varies its argument. -/
namespace Phi
open Tree3

theorem γ_B : γ < B := lt_trans γ_θ θ_B
theorem κ_B : κ < B := lt_trans κ_γ γ_B
theorem κ_succ_B : next κ < B := (lim_S 3).closed (.high 3) κ_nf κ_B
theorem γ_eq : φ [multiple (φω 0) 2] = γ := block_power_eq (by decide)

theorem double_triple : 12*F (V ⊞ V) 3+16 ≤ F κ 3 := by
  have n := (NF.high 0).add (NF.high 0)
  have h : V ⊞ V < κ := by
    have p := blocks_inc 2
    rw [show blocks 2 = V ⊞ V by rw [blocks,blocks,blocks,(NF.high 0).addZ]] at p
    exact p
  exact index_gap n κ_nf (lt_trans (three_low _)
    (by have t := add_left_lt (NF.high 0) .zero (NF.high 0) (Z_lt (.high 0))
        rw [(NF.high 0).addZ] at t; exact t)) h
    (by have t := wt_add (NF.high 0) (NF.high 0); rw [wt_S] at t; have := n.next_wt; unfold V; omega)

theorem triple_input : target (F κ 3) < target (F κ 5000) := by
  have h := limit_room κ_nf κ_spec.1 three_κ wt_κ (x := 3) (y := 5000) (by decide) (by decide)
  exact target_lt (by have := F_gt three (F κ 3); omega)

theorem sharp_bridge : target sharp < target (F κ (F (next V) 3)) := by
  have h := limit_room κ_nf κ_spec.1 three_κ wt_κ
    (by have := first_huge; have := F_gt V first; omega : 3 ≤ F V first) V_next_room
  change 32*F three sharp+32 ≤ _ at h
  exact target_lt (by have := F_gt three sharp; omega)

theorem bridge_next : target (F κ (F (next V) 3)) < target (F (next κ) 3) := by
  have t := double_triple
  have u := VV_gap
  have h := limit_room κ_nf κ_spec.1 three_κ wt_κ
    (x := F (next V) 3) (y := F κ 3)
    (by have := V_next_room; omega) (by omega)
  have := inner_gap κ_nf three_κ
  have := F_gt three (F κ (F (next V) 3))
  have := F_gt three (F κ (F κ 3))
  exact target_lt (by omega)

end Phi

namespace Tree3
open Phi

/-- The upper index is strictly below the square even before evaluation. -/
theorem tree3_fgh_indices :
    let v := φω 0
    let d := multiple v 3
    let sq := φ [multiple v 2]
    next d < sq ∧ sq < φ [multiple v 3] := by
  dsimp only
  rw [γ_eq,θ_eq,multiple_eq]
  exact ⟨γ_lim.closed γ_nf κ_nf κ_γ,γ_θ⟩

theorem tree3_fgh_triple_below (x : Nat) (h : x ≤ f (multiple (φω 0) 3) 5000) :
    f (ordinalSum (φω 3) (φω 0)) x < TREE3 := by
  rw [ordinary_Λ,Λ_eq]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B] at h
  exact Seed.Triple.lower (x := 5000) (by decide) h

theorem tree3_fgh_triple_above (x : Nat)
    (h : f (multiple (φω 0) 3) (f (φω 0) (f three 3)) ≤ x) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) x := by
  rw [ordinary_Λ]
  rw [multiple_eq,show blocks 3 = κ from rfl,φω_eq,f_small κ_nf κ_B,f_small (.high _) V_lt,
    f_small three_nf (three_low _)] at h
  change sharp ≤ x at h
  exact upper_cutoff x (by have := tight_gap; omega)

/-- Both sides have the same two outer indices. -/
theorem tree3_fgh_window :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let d := multiple v 3
    f α (f d 5000) < TREE3 ∧ TREE3 < f α (f d (f v (f three 3))) :=
  ⟨tree3_fgh_triple_below _ (Nat.le_refl _),tree3_fgh_triple_above _ (Nat.le_refl _)⟩

theorem vertex_fgh_window :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let d := multiple v 3
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      f α (f d 5000) < N ∧ N < f α (f d (f v (f three 3))) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh_window⟩

/-- Direct numerical comparisons, including the proposed square index. -/
theorem tree3_fgh_refinement :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let d := multiple v 3
    let H := fun x => f α (f d x)
    let sq := φ [multiple v 2]
    let cube := φ [multiple v 3]
    f α (f (ordinalSum v v) 3) < H 3 ∧ H 3 < H 5000 ∧
    H 5000 < TREE3 ∧ TREE3 < H (f v (f three 3)) ∧
    H (f v (f three 3)) < H (f (next v) 3) ∧
    H (f (next v) 3) < f α (f (next d) 3) ∧
    f α (f (next d) 3) < f α (f sq 3) ∧
    f α (f sq 3) < f α (f three (f cube (f cube 3))) := by
  dsimp only
  have w := tree3_fgh_window
  dsimp only at w
  rw [VV_eq,γ_eq,θ_eq,f_small ((NF.high 0).add (.high 0)) VV_B,
    f_small γ_nf γ_B,f_small θ_nf θ_B]
  rw [ordinary_Λ,Λ_eq,multiple_eq,show blocks 3 = κ from rfl,
    f_small κ_nf κ_B,φω_eq,f_small (.high _) V_lt,f_small three_nf (three_low _)] at w ⊢
  rw [f_small κ_nf.next κ_succ_B,
    f_small (NF.high 0).next ((lim_S 3).closed (.high 3) (.high 0) V_lt)]
  exact ⟨target_lt double_triple,triple_input,w.1,w.2,sharp_bridge,bridge_next,
    target_lt square_gap,target_lt square_cubic⟩

theorem tree3_fgh_adjacent :
    let α := ordinalSum (φω 3) (φω 0)
    let d := multiple (φω 0) 3
    f α (f d 3) < TREE3 ∧ TREE3 < f α (f (next d) 3) := by
  dsimp only
  obtain ⟨_,a,b,c,d,e,_⟩ := tree3_fgh_refinement
  exact ⟨Nat.lt_trans a b,Nat.lt_trans c (Nat.lt_trans d e)⟩

/-- Every larger normal index in the defined segment gives an upper
bound in this template. There is no norm condition on that side. -/
theorem tree3_fgh_above_index (a : T) (n : NF a) (top : a ≤ ordinalSum (φω 3) (φω 0))
    (large : multiple (φω 0) 3 < a) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) (f a 3) := by
  rw [ordinary_Λ] at top ⊢
  rw [multiple_eq] at large
  have k : F (next κ) 3 ≤ f a 3 := by
    have w : wt (next κ) ≤ 1+3*(3+1) := by have := wt_κ; have := κ_nf.next_wt; omega
    rcases le_cases B a with hi|lo
    · obtain ⟨b,h,l,rfl⟩ := interval n top hi
      rw [f_shift h (v_le_B l)]
      exact F_G κ_nf.next κ_succ_B w h
    · rw [f_small n lo]
      exact F_le κ_nf.next n (next_le κ_nf n large) w
  exact upper_cutoff _ (by have := new_gap; omega)

/-- Fixed input 3 permits a comparison for normal indices of norm ≤ 13. -/
theorem tree3_fgh_boundary (a : T) (n : NF a) (top : a ≤ ordinalSum (φω 3) (φω 0))
    (cost : wt a ≤ 13) :
    let α := ordinalSum (φω 3) (φω 0)
    let d := multiple (φω 0) 3
    (f α (f a 3) < TREE3 ↔ a ≤ d) ∧ (TREE3 < f α (f a 3) ↔ d < a) := by
  dsimp only
  rcases le_cases a (multiple (φω 0) 3) with small|large
  · have h : f (ordinalSum (φω 3) (φω 0)) (f a 3) < TREE3 := by
      apply tree3_fgh_triple_below
      rw [multiple_eq,show blocks 3 = κ from rfl] at small ⊢
      rw [f_small n (le_lt small κ_B),f_small κ_nf κ_B]
      have t := limit_room κ_nf κ_spec.1 three_κ wt_κ (x := 3) (y := 5000) (by decide) (by decide)
      have e := F_le n κ_nf small (x := 3) cost
      have := F_gt three (F κ 3)
      omega
    exact ⟨⟨fun _ => small,fun _ => h⟩,⟨fun e => (Nat.lt_asymm h e).elim,
      fun l => (nlt small l).elim⟩⟩
  · have h := tree3_fgh_above_index a n top large
    exact ⟨⟨fun e => (Nat.lt_asymm h e).elim,fun l => (nle large l).elim⟩,
      ⟨fun _ => large,fun _ => h⟩⟩

end Tree3

import Phi.Adjacent
import Phi.Address
import Phi.Legs

/-! Both sides have the same H(x) = f_{B+V}(f_{V·3}(x)).
The finite-index bound is unconditional. The sharper numerical
specialization takes only the upper half of the weak tree theorem. -/
namespace Phi
open Tree3 Position Classical

theorem weak_lower : 844424930131960 ≤ weak := by
  obtain ⟨l,h,e⟩ := Seed.Legs.long_seed
  refine Finite.weak_spec.2 _ ⟨0,l,h.1,?_,e⟩
  intro x p y a
  obtain ⟨m,n⟩ := h.2 x p
  have colors : ∀ i : Color, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases colors (color y) with b|b|b
  · exact b
  · exact (m ((root_leaf b).trans a)).elim
  · exact (n ((root_leaf b).trans a)).elim

theorem weak_exact (h : Address.Upper 844424930131960) : weak = 844424930131960 :=
  Nat.le_antisymm (Address.upper h) weak_lower

/-- On this finite interval every factor in the overhead recurrence
is bounded by the same power of two. -/
theorem overhead_linear {n : Nat} (e : n+1 ≤ 2^50) :
    overhead n ≤ 2^(6+208*n) := by
  induction n with
  | zero => exact Nat.le_refl 64
  | succ n ih =>
    have b : (n+2)^4 ≤ 2^200 := Nat.pow_le_pow_left e 4
    have g : 1+overhead n ≤ 2^(6+208*n+1) := by
      have := ih (by omega)
      have := Nat.two_pow_pos (6+208*n)
      rw [Nat.pow_succ]; omega
    rw [overhead]
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show 100 ≤ 2^7 by decide) b) g)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact pow2 (by omega)

theorem room_linear {n k : Nat} (e : reserve ≤ n) (u : n+3 ≤ 2^50)
    (b : 25+208*(2+n) ≤ k) : 32*startArg+32 ≤ 2^k := by
  have g := overhead_linear (n := 2+reserve) (by omega)
  have t : ∀ j : Nat, 0 < j → 32*(8192*j)+32 ≤ j*524288 := by intro j h; omega
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32 start_overhead) _)
  apply Nat.le_trans (t _ (overhead_pos (2+reserve)))
  rw [show 524288 = 2^19 by decide]
  apply Nat.le_trans (Nat.mul_le_mul_right (2^19) g)
  rw [← Nat.pow_add]
  exact pow2 (by omega)

theorem small_room (h : Address.Upper 844424930131960) {k : Nat}
    (d : 25+208*(2+844424930131976) ≤ k) : 32*startArg+32 ≤ 2^k := by
  have e := Address.upper h
  have t : reserve ≤ 844424930131976 := by unfold reserve; omega
  exact room_linear t (by decide) d

theorem small_gap (h : Address.Upper 844424930131960) {k : Nat}
    (d : 25+208*(2+844424930131976) ≤ k) : 32*cutoff+32 ≤ F κ (2^k) :=
  Nat.le_trans cutoff_bound <| limit_room κ_nf κ_spec.1 three_κ wt_κ (x := startArg)
    (by have := reserve_lt; have := reserve_big; omega) (small_room h d)

theorem first_compare {n : Nat} (le : n ≤ 2^58) : 32*2^n+32 ≤ first := by
  have eq : F two 3 = 63 := by have := F_two 3; omega
  have u : 2^64 ≤ F two 63 := F_exp (by decide)
  have d := F_exp (x := F two 63) (by omega)
  have g : 32*2^n+32 ≤ 2^(n+6) := by
    rw [Nat.pow_add]
    have := Nat.two_pow_pos n
    omega
  have k := Nat.le_trans g (Nat.le_trans (pow2 (by omega)) d)
  change _ ≤ F three 3
  rw [F,three,hier_succ _ _ two_nf]
  change _ ≤ F two (F two (F two (F two 3)))
  rw [eq]
  exact Nat.le_trans k (Nat.le_of_lt (F_gt _ _))

theorem H_lt {x y : Nat} (a : 3 ≤ x) (l : 32*x+32 ≤ y) :
    target (F κ x) < target (F κ y) := by
  have k := limit_room κ_nf κ_spec.1 three_κ wt_κ a l
  exact target_lt (by have := F_gt three (F κ x); omega)

theorem three_four : 32*first+32 ≤ F four 50 := by
  have q := four_step 49
  change _ ≤ F four 50 at q
  have j : first ≤ F four 49 := Nat.le_trans (three_mono (show 3 ≤ 49 by decide))
      (F_le three_nf four_nf (.inl three_nf.lt_next) (by have := three_cost; omega))
  have g := surplus three_nf (refl _) (n := F four 49) (by have := first_huge; omega)
  omega

end Phi

namespace Tree3
open Phi

theorem tree3_fgh_seed_below {u x : Nat} (h : u ≤ 17233161839417)
    (p : x ≤ f (multiple (φω 0) 3) u) :
    f (ordinalSum (φω 3) (φω 0)) x < TREE3 := by
  rw [ordinary_Λ,Λ_eq]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B] at p
  obtain ⟨w,r,e⟩ := Seed.Legs.long_seed
  exact Seed.Triple.lower_from (x := u) r (by omega) p

theorem tree3_fgh_finite_above {x : Nat} (p : f (multiple (φω 0) 3) (f four 50) ≤ x) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) x := by
  rw [ordinary_Λ]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B,f_small four_nf four_B] at p
  change reduced ≤ x at p
  exact upper_cutoff x (by have := finite_gap; omega)

theorem tree3_fgh_finite_window :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 17233161839417 < TREE3 ∧ TREE3 < H (f four 50) :=
  ⟨tree3_fgh_seed_below (Nat.le_refl _) (Nat.le_refl _),tree3_fgh_finite_above (Nat.le_refl _)⟩

theorem vertex_fgh_finite_window :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      H 17233161839417 < N ∧ N < H (f four 50) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh_finite_window⟩

theorem tree3_fgh_inputs :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 5000 < H 17233161839417 ∧ H 17233161839417 < TREE3 ∧ TREE3 < H (f four 50) ∧
    H (f four 50) < H (f v (f three 3)) := by
  dsimp only
  obtain ⟨l,r⟩ := tree3_fgh_finite_window
  refine ⟨?_,l,r,?_⟩
  · rw [ordinary_Λ,Λ_eq,multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B]
    exact H_lt (by decide) (by decide)
  · rw [ordinary_Λ,Λ_eq,multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B,
      φω_eq,f_small (.high _) V_lt,f_small three_nf (three_low _),f_small four_nf four_B]
    exact target_lt reduced_gap

theorem tree3_fgh_weak_above (h : Address.Upper 844424930131960) {x : Nat}
    (p : f (multiple (φω 0) 3) (2^(2^58)) ≤ x) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) x := by
  rw [ordinary_Λ]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B] at p
  have aux (m : Nat) : m ≤ 32*m+32 := by omega
  exact upper_cutoff x (Nat.le_trans (aux _) (Nat.le_trans (small_gap h (k := 2^58) (by decide)) p))

theorem tree3_fgh_weak_window (h : Address.Upper 844424930131960) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 17233161839417 < TREE3 ∧ TREE3 < H (2^(2^58)) :=
  ⟨tree3_fgh_finite_window.1,tree3_fgh_weak_above h (Nat.le_refl _)⟩

theorem vertex_fgh_weak_window (h : Address.Upper 844424930131960) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      H 17233161839417 < N ∧ N < H (2^(2^58)) :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh_weak_window h⟩

theorem tree3_fgh_input_order {n : Nat} (lo : 2 ≤ n) (hi : n ≤ 2^58) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H (2^n) < H (f three 3) ∧ H (f three 3) < H (f four 50) := by
  dsimp only
  rw [ordinary_Λ,Λ_eq,multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B,
    f_small three_nf (three_low _),f_small four_nf four_B]
  have k : 3 ≤ 2^n := Nat.le_trans (show 3 ≤ 2^2 by decide)
    (pow2 lo)
  exact ⟨H_lt k (first_compare hi),H_lt
    (by change 3 ≤ first; have := first_huge; omega) three_four⟩

end Tree3

import Tree3.Result

/-! TREE(3) is a Mersenne number with an even exponent. -/
namespace Tree3

/-- Read the exponent directly from the tower shape. -/
theorem tree3_mersenne_shape :
    ∃ h : Nat, 109 ≤ h ∧ TREE3 = 2 ^ (tower h + 2) - 1 := by
  obtain ⟨m,hm,e⟩ := shape TREE3 tree3_spec
  cases m with
  | zero => omega
  | succ h =>
    refine ⟨h,by omega,?_⟩
    rw [tower] at e
    rw [Nat.pow_add, Nat.mul_comm]
    change TREE3 = 4 * 2 ^ tower h - 1
    omega

/-- In particular the exponent is even and greater than two. -/
theorem tree3_mersenne :
    ∃ p : Nat, 2 < p ∧ 2 ∣ p ∧ TREE3 = 2 ^ p - 1 := by
  obtain ⟨h,hh,e⟩ := tree3_mersenne_shape
  refine ⟨tower h + 2,by have := tower_gt h; omega,?_,e⟩
  cases h with
  | zero => omega
  | succ i =>
    have pos : 0 < tower i := Nat.lt_of_le_of_lt (Nat.zero_le _) (tower_gt i)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [tower,hj,Nat.pow_succ]
    exact ⟨2^j + 1,by omega⟩

private theorem four_pow (k : Nat) : ∃ a : Nat, 4^k = 3*a + 1 ∧ k ≤ a := by
  induction k with
  | zero => exact ⟨0,rfl,Nat.le_refl _⟩
  | succ k ih =>
    obtain ⟨a,e,le⟩ := ih
    rw [Nat.pow_succ,e]
    exact ⟨4*a+1,by omega,by omega⟩

/-- A proper factor, obtained without using the decimal residue. -/
theorem tree3_composite : ∃ q : Nat, 1 < q ∧ TREE3 = 3*q := by
  obtain ⟨p,hp,⟨k,rfl⟩,e⟩ := tree3_mersenne
  rw [Nat.pow_mul] at e
  change TREE3 = 4^k - 1 at e
  obtain ⟨a,eq,le⟩ := four_pow k
  exact ⟨a,by omega,by omega⟩

end Tree3

import Std

/-! Numerical estimates for the residual construction in Phi.Residual.
Phi.Length proves the corresponding hierarchy bound. -/
namespace Tree3.Position

def overhead : Nat → Nat
  | 0 => 64
  | d+1 => 100 * (d+2)^4 * (1 + overhead d)

theorem overhead_pos (d : Nat) : 0 < overhead d := by
  cases d with
  | zero => decide
  | succ d =>
    rw [overhead]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)

theorem overhead_bound (d : Nat) : overhead d ≤ 2^(20*(d+1)^2) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have a : 100 * (d+2)^4 ≤ 2^(7+(d+1)*4) := by
      rw [Nat.pow_add, Nat.pow_mul]
      exact Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_left (show (d+1)+1 ≤ 2^(d+1) from Nat.lt_two_pow_self) 4)
    have b : 1+overhead d ≤ 2^(20*(d+1)^2+1) := by
      have := Nat.two_pow_pos (20*(d+1)^2)
      rw [Nat.pow_succ]
      omega
    rw [overhead]
    apply Nat.le_trans (Nat.mul_le_mul a b)
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

theorem double_exponent (x : Nat) (hx : 48 ≤ x) :
    32*(x+1)^2 ≤ 2^x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hx
  clear hx
  induction j with
  | zero => decide
  | succ j ih =>
    rw [← Nat.add_assoc]
    have hx : 48 ≤ 48+j := by omega
    generalize 48+j = x at ih hx ⊢
    have h : 48*x ≤ x*x := Nat.mul_le_mul_right x hx
    rw [Nat.pow_succ 2]
    simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega

theorem upper_budget {w M i x d v : Nat}
    (hw : 1 ≤ w) (hi : 1 ≤ i) (hm : 1 ≤ M)
    (start : 16*(w+M*i+1) ≤ x) (hd : d ≤ w+M*i) (hv : v ≤ overhead d) :
    16*(v+(M*overhead d)*(i+1)+1) ≤ 2^(32*(x+1)^2) ∧
      2^(32*(x+1)^2) ≤ 2^(2^x) := by
  have hmi : M ≤ M*i := Nat.le_mul_of_pos_right M hi
  have hx : 48 ≤ x := by omega
  have hs := overhead_pos d
  refine ⟨?_,Nat.pow_le_pow_right (by decide) (double_exponent x hx)⟩
  have a : 16*(v+(M*overhead d)*(i+1)+1) ≤ overhead d * (2*x) := by
    have h : 16*(1+M*(i+1)+1) ≤ 2*x := by rw [Nat.mul_add M,Nat.mul_one]; omega
    apply Nat.le_trans _ (Nat.mul_le_mul_left (overhead d) h)
    rw [← Nat.mul_assoc (overhead d), Nat.mul_comm (overhead d) 16, Nat.mul_assoc 16]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add (overhead d),Nat.mul_add (overhead d),Nat.mul_one,
      ← Nat.mul_assoc (overhead d),Nat.mul_comm (overhead d) M]
    omega
  have b : 2*x ≤ 2^(x+1) := by
    rw [Nat.pow_succ]
    have : x < 2^x := Nat.lt_two_pow_self
    omega
  apply Nat.le_trans a
  apply Nat.le_trans (Nat.mul_le_mul (overhead_bound d) b)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have le : (d+1)^2 ≤ (x+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have h : x+1 ≤ (x+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem initial_upper {w M i : Nat} (hw : w ≤ 120) (hM : M ≤ 2) (hi : i ≤ 7) :
    16*(w+M*i+1) ≤ 2160 ∧ 8*w+13 ≤ 2160 := by
  have := Nat.mul_le_mul hM hi
  omega

end Tree3.Position

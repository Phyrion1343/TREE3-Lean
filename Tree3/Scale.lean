import Tree3.Wqo
import Tree3.Potential

namespace Tree3.Comb
open Grid

theorem coarse_scale {v : Nat} (hv : 1 ≤ v) :
    (v+1)*2^(9*v*v+v+1) ≤ 2^(12*v*v) := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show v+1 ≤ 2^v from Nat.lt_two_pow_self))
  rw [← Nat.pow_add]
  apply exp_mono
  have h : v ≤ v*v := by simpa using Nat.mul_le_mul_left v hv
  rw [Nat.mul_assoc,Nat.mul_assoc]
  omega

set_option maxRecDepth 4096 in
private theorem room {n : Nat} (hn : 32 ≤ n) : n+6+9*(2*n+10)*(2*n+10) < 2^n := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    rw [Nat.pow_succ,show 9*(2*n.succ+10)*(2*n.succ+10) =
      36*(n*n)+432*n+1296 by grind]
    rw [show 9*(2*n+10)*(2*n+10) = 36*(n*n)+360*n+900 by grind] at ih
    omega

theorem cutoff {v : Nat} (hv : 2^32 ≤ v) :
    ∃ r, 5 ≤ r ∧ r < v ∧ 12*v*v < 2^(r-3) ∧
      (v+1)*2^(9*r*r+v+1) < 2^(2*v-4) := by
  obtain ⟨n,hn,hmin⟩ := least_witness (fun n => v < 2^n) ⟨v,Nat.lt_two_pow_self⟩
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    have h32 : 32 ≤ n := by
      apply Nat.le_of_not_gt
      intro lt
      have := exp_mono lt
      omega
    have lo : 2^n ≤ v := Nat.le_of_not_gt fun h => Nat.not_succ_le_self n (hmin n h)
    let r := 2*n+10
    have hroom : n+6+9*r*r < 2^n := room h32
    have hr : 5 ≤ r := by unfold r; omega
    have hr' : r < v := by
      have hh : r ≤ 9*r*r := by
        have := Nat.mul_le_mul_right r (show 1 ≤ 9*r by omega)
        simpa using this
      omega
    refine ⟨r,hr,hr',?_,?_⟩
    · have h := Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.le_of_lt hn)
      rw [← Nat.pow_add] at h
      rw [show r-3 = (n+1+(n+1))+5 by unfold r; omega,
          Nat.pow_add _ _ 5,Nat.mul_assoc]
      have : 0 < 2^(n+1+(n+1)) := Nat.two_pow_pos _
      omega
    · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show v+1 ≤ 2^n.succ from hn))
      rw [← Nat.pow_add]
      apply Nat.lt_of_not_ge
      intro he
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
      omega

end Tree3.Comb

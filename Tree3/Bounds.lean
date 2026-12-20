import Tree3.Growth

namespace Tree3.Records
open Grid

def cap (d i : Nat) := (202*i)^d
def height (m : Nat) := 2^(5*m*m)

theorem tower_exp (n : Nat) : 2^n ≤ tower n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n =>
    rw [tower]
    exact exp_mono (tower_gt n)

set_option maxRecDepth 4096 in
theorem exp_space {n : Nat} (h : 54 ≤ n) :
    10000000000*(5*(n+1)*(n+1)) ≤ 2^n := by
  induction h with
  | refl => decide
  | @step n h ih =>
    have hn : 54 ≤ n := h
    have hl : 54*n ≤ n*n := Nat.mul_le_mul_right _ hn
    have bound : 5*(n.succ+1)*(n.succ+1) ≤ 2*(5*(n+1)*(n+1)) := by
      rw [show 5*(n.succ+1)*(n.succ+1) = 5*(n*n)+20*n+20 by grind,
          show 5*(n+1)*(n+1) = 5*(n*n)+10*n+5 by grind]
      omega
    rw [Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound) (by omega)

private theorem sq_large {m : Nat} (hm : 54 ≤ m) : 54*m ≤ m*m :=
  Nat.mul_le_mul_right _ hm

theorem cap_bound {d i m : Nat} (hm : 54 ≤ m) (hd : d ≤ m) (hi : i ≤ 2^m) :
    cap d i ≤ 2^(2*m*m) := by
  have step : 202*i ≤ 2^(2*m) := by
    have le : 8+m ≤ 2*m := by omega
    apply Nat.le_trans _ (exp_mono le)
    rw [Nat.pow_add]
    omega
  unfold cap
  apply Nat.le_trans (Nat.pow_le_pow_left step d)
  rw [← Nat.pow_mul]
  exact exp_mono (Nat.mul_le_mul_left _ hd)

theorem scale_bound {q b i m : Nat} (hm : 54 ≤ m) (hi : i ≤ 2^m)
    (hq : q ≤ 2^(2*m*m)) (hb : b ≤ 2^(2*m*m)+i+1) :
    b+1+scale q b*(i+2) ≤ height m := by
  let A := 2^(2*m*m)
  have big := sq_large hm
  have iA : i+2 ≤ A := by
    have ha := exp_mono (show m+2 ≤ 2*m*m by rw [Nat.mul_assoc]; omega)
    rw [Nat.pow_add] at ha
    have := Nat.two_pow_pos m
    unfold A
    omega
  have bA : b+1 ≤ 2*A := by unfold A at *; omega
  have qA : q ≤ A := hq
  have sA : scale q b ≤ 14*A := by unfold scale; omega
  have square : A ≤ A*A := by
    have h := Nat.mul_le_mul_left A (show 1 ≤ A by omega)
    simpa using h
  have h := Nat.mul_le_mul sA iA
  rw [Nat.mul_assoc 14] at h
  have last : 16*(A*A) ≤ height m := by
    unfold A height
    rw [show 16 = 2^4 by decide,← Nat.pow_add,← Nat.pow_add]
    apply exp_mono
    rw [Nat.mul_assoc 2 m,Nat.mul_assoc 5 m]
    omega
  omega

theorem large_start {s d : Nat} (hs : 10^16 ≤ s) (hd : d ≤ 2^(10000*s*s)) :
    height d < tower (s-6) := by
  have sp := exp_space (n := s-8) (by omega)
  have h : 2*(10000*s*s)+3 < 2^(s-8) := by
    have hh : s ≤ 2*(s-8+1) := by omega
    have le := Nat.mul_le_mul hh hh
    have a : s ≤ s*s := by simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [show 2*(s-8+1)*(2*(s-8+1)) = 4*((s-8+1)*(s-8+1)) by grind] at le
    rw [Nat.mul_assoc 5] at sp
    rw [Nat.mul_assoc 10000]; omega
  have mid : 5*d*d < tower (s-7) := by
    rw [show s-7 = s-8+1 by omega,tower]
    have lt := Nat.lt_of_lt_of_le h (tower_exp _)
    apply Nat.lt_of_le_of_lt _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr lt)
    have hsq := Nat.mul_le_mul hd hd
    rw [Nat.pow_add,show 2*(10000*s*s) = 10000*s*s + 10000*s*s by omega,
      Nat.pow_add,Nat.mul_assoc 5]
    omega
  unfold height
  rw [show s-6 = s-7+1 by omega,tower]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr mid

theorem choose_m {d i : Nat} (hd : 54 ≤ d) (hi : 2^d < i) :
    ∃ m, d ≤ m ∧ i ≤ 2^m ∧ 10000000000*(5*m*m) ≤ i ∧ height m ≤ tower (i-12) := by
  obtain ⟨n,hn,hmin⟩ := least_witness (fun n => i ≤ 2^n)
    ⟨i,Nat.le_of_lt Nat.lt_two_pow_self⟩
  have dn : d < n := Nat.lt_of_not_ge (fun le => Nat.not_le_of_gt hi (Nat.le_trans hn (exp_mono le)))
  cases n with
  | zero => omega
  | succ n =>
    have low : 2^n < i := Nat.lt_of_not_ge (fun le => Nat.not_succ_le_self n (hmin n le))
    have sp := exp_space (n := n) (by omega)
    have big := sq_large (m := n+1) (by omega)
    refine ⟨n+1,by omega,hn,by omega,?_⟩
    apply Nat.le_trans _ (tower_exp _)
    apply exp_mono
    rw [Nat.mul_assoc 5] at sp ⊢
    omega
end Tree3.Records

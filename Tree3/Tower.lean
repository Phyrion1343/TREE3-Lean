import Std

namespace Tree3

def tower : Nat → Nat
  | 0 => 1
  | n+1 => 2 ^ tower n

theorem tower_gt (n : Nat) : n < tower n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [tower]
    exact Nat.lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem tower_strict {i j : Nat} (h : i < j) : tower i < tower j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have e : tower j < tower (j+1) := by rw [tower]; exact Nat.lt_two_pow_self
    by_cases hij : i = j
    · exact hij ▸ e
    · exact Nat.lt_trans (ih (by omega)) e

theorem tower_mono {i j : Nat} (h : i ≤ j) : tower i ≤ tower j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strict h)

end Tree3

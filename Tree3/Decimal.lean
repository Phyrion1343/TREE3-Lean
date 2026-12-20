import Tree3.Tower

namespace Tree3

def M : Nat := 10 ^ 100
def C : Nat :=
  7690275548760900376071959421557083648485131366514498280582114787490400639413352394460301413731794943
def R : Nat :=
  4422568887190225094017989855389270912121282841628624570145528696872600159853338098615075353432948736

/-- Binary exponentiation. The fuel is an upper bound on the bit length. -/
def powRem : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | k+1, a, e, m =>
    let b := powRem k (a*a % m) (e/2) m
    if e % 2 = 0 then b else (a*b) % m

theorem powRem_spec (k a e m : Nat) (h : e < 2^k) : powRem k a e m = a^e % m := by
  induction k generalizing a e with
  | zero =>
    rw [Nat.pow_zero] at h
    simp [show e = 0 by omega, powRem]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rw [powRem, ih _ _ (by omega), ← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
    split
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mul_mod_mod, ← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem certificate : powRem 332 2 R M = R := by decide +kernel

set_option exponentiation.threshold 400 in
theorem fixed : 2^R % M = R := (powRem_spec 332 2 R M (by decide)).symm.trans certificate

theorem certificate_bounds : 100 ≤ R ∧ R < M ∧ 2^100 ∣ R ∧
    4*R = M+C+1 ∧ C < M := by decide +kernel

private theorem lift5 (p k c : Nat) (h : p = k*5) :
    (1+p*c)^5 = 1 + (p*5)*(c + 2*p*c^2 + 2*p^2*c^3 + p^3*c^4 + k*p^3*c^5) := by
  subst p
  grind

theorem period (j : Nat) : ∃ c, 2^(4*5^j) = 1 + 5^(j+1) * c := by
  induction j with
  | zero => exact ⟨3, rfl⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    rw [Nat.pow_succ 5 j, ← Nat.mul_assoc, Nat.pow_mul, hc, Nat.pow_succ 5 (j+1)]
    exact ⟨_, lift5 _ (5^j) c (Nat.pow_succ _ _)⟩

private theorem add_period (j d k x : Nat) (hx : d ∣ 2^x) :
    2^(x + k*(4*5^j)) % (d*5^(j+1)) = 2^x % (d*5^(j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c,hc⟩ := period j
    rw [Nat.succ_mul, ← Nat.add_assoc, Nat.pow_add, hc, Nat.mul_add, Nat.mul_one]
    have hh : d ∣ 2^(x+k*(4*5^j)) := by
      rw [Nat.pow_add]
      exact Nat.dvd_mul_right_of_dvd hx _
    obtain ⟨b,hb⟩ := hh
    rw [hb, show d*b*(5^(j+1)*c) = d*5^(j+1)*(b*c) by ac_rfl,
        Nat.add_mul_mod_self_left, ← hb]
    exact ih

/-- The prefactor d can be changed at the last step, avoiding a CRT lemma. -/
theorem lift_mod {j d x y : Nat} (h : x % (4*5^j) = y % (4*5^j))
    (hx : d ∣ 2^x) (hy : d ∣ 2^y) :
    2^x % (d*5^(j+1)) = 2^y % (d*5^(j+1)) := by
  obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp h
  rw [← add_period j d a x hx, e, add_period j d b y hy]

private theorem reduce_fixed {m : Nat} (h : m ∣ M) : 2^R % m = R % m := by
  rw [← Nat.mod_mod_of_dvd (2^R) h, fixed]

private theorem four_dvd {n : Nat} (h : 2 ≤ n) : 4 ∣ 2^n := Nat.pow_dvd_pow 2 h

private theorem approx (j : Nat) (hj : j ≤ 100) (l : Nat) (hl : j+4 ≤ l) :
    tower l % (4*5^j) = R % (4*5^j) := by
  induction j generalizing l with
  | zero =>
    cases l with
    | zero => omega
    | succ n =>
      have ht := tower_gt n
      rw [tower, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_zero_of_dvd (four_dvd (by omega))]
      rfl
  | succ j ih =>
    cases l with
    | zero => omega
    | succ n =>
      have ht := tower_gt n
      have hd : 4*5^(j+1) ∣ M := by
        unfold M
        rw [show 10 = 2*5 by decide, Nat.mul_pow]
        exact Nat.mul_dvd_mul (four_dvd (by decide)) (Nat.pow_dvd_pow _ hj)
      rw [tower]
      exact (lift_mod (ih (by omega) n (by omega)) (four_dvd (by omega))
        (four_dvd (by decide))).trans (reduce_fixed hd)

theorem tower_stable (l : Nat) (hl : 110 ≤ l) : tower l % M = R := by
  cases l with
  | zero => omega
  | succ n =>
    have ht := tower_gt n
    have h := lift_mod (approx 99 (by decide) n (by omega))
      (Nat.pow_dvd_pow 2 (show 100 ≤ tower n by omega))
      (Nat.pow_dvd_pow 2 (show 100 ≤ R by decide))
    have hm : 2^100 * 5^(99+1) = M := by decide
    rw [hm] at h
    exact h.trans fixed

theorem decimal {N m : Nat} (hm : 110 ≤ m) (hs : N+1 = 4*tower m) :
    N % (10^100) = C := by
  have h : (N+1) % M = (M+C+1) % M := by
    rw [hs, ← certificate_bounds.2.2.2.1, Nat.mul_mod 4 (tower m),
        tower_stable m hm, Nat.mul_mod 4 R, Nat.mod_eq_of_lt certificate_bounds.2.1]
  obtain ⟨u,v,h'⟩ := Nat.mod_eq_mod_iff.mp h
  change N % M = C
  calc
    _ = C % M := Nat.mod_eq_mod_iff.mpr ⟨u,v+1,by rw [Nat.succ_mul]; omega⟩
    _ = C := Nat.mod_eq_of_lt certificate_bounds.2.2.2.2

end Tree3

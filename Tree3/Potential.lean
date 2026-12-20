import Tree3.Tower

namespace Tree3.Grid

def iter : Nat → Nat → Nat
  | 0, v => v
  | w+1, v => iter w (2^v)

theorem iter_add (w q v : Nat) : iter (w+q) v = iter w (iter q v) := by
  induction q generalizing v with
  | zero => rfl
  | succ q ih => exact ih _

theorem iter_tower (w n : Nat) : iter w (tower n) = tower (w+n) := by
  induction w generalizing n with
  | zero => simp [iter]
  | succ w ih =>
    rw [iter, show 2^tower n = tower (n+1) by rfl, ih, Nat.succ_add, Nat.add_succ]

theorem iter_lower (w v : Nat) : v+w ≤ iter w v := by
  induction w generalizing v with
  | zero => exact Nat.le_refl _
  | succ w ih =>
    rw [iter]
    have := ih (2^v)
    have : v < 2^v := Nat.lt_two_pow_self
    omega

theorem exp_mono {u v : Nat} (h : u ≤ v) : 2^u ≤ 2^v :=
  Nat.pow_le_pow_right (by decide) h

theorem iter_mono (w : Nat) {u v : Nat} (h : u ≤ v) : iter w u ≤ iter w v := by
  induction w generalizing u v with
  | zero => exact h
  | succ w ih => exact ih (exp_mono h)

theorem iter_exp (q v : Nat) : iter (q+1) v = 2^iter q v := by
  rw [Nat.add_comm,iter_add]
  rfl

theorem twice_le_exp (n : Nat) : 2*n ≤ 2^n := by
  cases n with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega

theorem slack (d a : Nat) (ha : 1 ≤ a) : d+a ≤ 2^d * a := by
  have h := Nat.mul_le_mul_right a (show d+1 ≤ 2^d from Nat.lt_two_pow_self)
  have h' := Nat.mul_le_mul_left d ha
  rw [Nat.add_mul,Nat.one_mul] at h
  rw [Nat.mul_one] at h'
  omega

private theorem square (q : Nat) (hq : 1 ≤ q) : (q+1)*(q+1)+4 ≤ 2^q * 4 := by
  induction hq with
  | refl => decide
  | @step q h ih =>
    have he : q < 2^q := Nat.lt_two_pow_self
    rw [Nat.pow_succ]
    rw [show (q.succ+1)*(q.succ+1) = (q+1)*(q+1)+2*q+3 by grind]
    omega

theorem fine_charge (q z e : Nat) (hq : 1 ≤ q) (hz : 1 ≤ z) :
    z+1+q+(e+q*(z+q))+3 ≤ 2^q * (z+e+3) := by
  have a := square q hq
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hz
  have b := Nat.mul_le_mul_right v (show q+1 ≤ 2^q from Nat.lt_two_pow_self)
  have c := Nat.mul_le_mul_right e (show 1 ≤ 2^q from Nat.two_pow_pos _)
  subst z
  rw [show 1+v+1+q+(e+q*(1+v+q))+3 =
          (q+1)*(q+1)+4+(q+1)*v+1*e by grind,
      show 2^q*(1+v+e+3) = 2^q*4+2^q*v+2^q*e by grind]
  omega

def fine (m n e : Nat) := 2^m * (n-m+e+3)
def rough (m n e : Nat) := 2^m * (n+e+3)

theorem fine_step {m m' n e e' q : Nat} (hm : m = m'+q) (hn : m < n)
    (hq : 0 < q) (he : e' ≤ e+q*(n-m+q)) :
    fine m' (n+1) e' ≤ fine m n e := by
  unfold fine
  rw [show 2^m = 2^m' * 2^q by rw [hm,Nat.pow_add],Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (by omega) (fine_charge q (n-m) e hq (by omega))

theorem fine_start {m n e : Nat} (h : m ≤ n) :
    fine m (n+1) e ≤ 2^n*(4+e) := by
  unfold fine
  rw [show 2^n = 2^m * 2^(n-m) by rw [← Nat.pow_add, Nat.add_sub_of_le h],
      Nat.mul_assoc, show n+1-m+e+3 = n-m+(4+e) by omega]
  exact Nat.mul_le_mul_left _ (slack _ _ (by omega))

private theorem extra (m : Nat) (hm : 0 < m) : 3*m+5 ≤ 2^m * 4 := by
  induction hm with
  | refl => decide
  | step _ ih => rw [Nat.pow_succ]; omega

def Lower (m n e P : Nat) : Prop :=
  m+4 ≤ P ∧ n+e+3 ≤ P ∧ (0 < m → m+2*(n+e)+3 ≤ P)

theorem fine_lower {m n e : Nat} (hn : m < n) : Lower m n e (fine m n e) := by
  have aux := slack m (n-m+e+3) (by omega)
  unfold Lower fine
  refine ⟨by omega,by omega,?_⟩
  intro hm
  have a := extra m hm
  have b := Nat.mul_le_mul_right (n-m+e-1) (exp_mono hm)
  rw [show n-m+e+3 = 4+(n-m+e-1) by omega, Nat.mul_add (2^m) 4]
  omega

theorem rough_lower {m n e : Nat} (hn : 0 < n) : Lower m n e (rough m n e) := by
  have aux := slack m (n+e+3) (by omega)
  unfold Lower rough
  refine ⟨by omega,by omega,?_⟩
  intro hm
  have a := extra m hm
  have b := Nat.mul_le_mul_right (n+e-1) (exp_mono hm)
  rw [show n+e+3 = 4+(n+e-1) by omega, Nat.mul_add (2^m) 4]
  omega

theorem single_fine {n m e P : Nat} (h : m ≤ n+1) (hp : n+e+3 ≤ P) :
    fine m (n+2) e ≤ 2^P := by
  apply Nat.le_trans (fine_start (e := e) h)
  have a : 4+e ≤ 2^(e+2) := by
    rw [Nat.pow_add]; have : e < 2^e := Nat.lt_two_pow_self; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.pow_add]
  exact exp_mono (by omega)

theorem single_rough {m n e P : Nat} (h : Lower m n e P) (hn : 0 < n) (hm : 0 < m) :
    rough (m+1*(n+1)) (n+1+1) e ≤ 2^P := by
  have a : n+1+1+e+3 ≤ 2^(n+e+2) := by
    rw [Nat.pow_add]; have : n+e < 2^(n+e) := Nat.lt_two_pow_self; omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [← Nat.pow_add]
  have := h.2.2 hm
  exact exp_mono (by omega)

/-- B(q,4+v) in natural-number coordinates. -/
private def B (q v : Nat) := 2*v+5+q*(v+2+q)

private theorem B_bound (k v : Nat) : B (k+2) v ≤ iter (k+1) (4+v) := by
  induction k with
  | zero =>
    change 2*v+5+2*(v+2+2) ≤ 2^(4+v)
    rw [Nat.pow_add]
    have : v < 2^v := Nat.lt_two_pow_self
    omega
  | succ k ih =>
    rw [iter_exp]
    apply Nat.le_trans _ (exp_mono ih)
    apply Nat.le_trans _ (twice_le_exp _)
    unfold B
    rw [show (k.succ+2)*(v+2+(k.succ+2)) =
      (k+2)*(v+2+(k+2))+v+2*k+7 by grind]
    have a := Nat.mul_le_mul_left (k+2) (show 2 ≤ v+2+(k+2) by omega)
    omega

theorem multi_rough {m n e P q : Nat} (h : Lower m n e P) (hq : 2 ≤ q) :
    rough (m+q*(n+q)) (n+q+1) e ≤ iter q P := by
  obtain ⟨a,b,_⟩ := h
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 4 ≤ P by omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_comm] at hk
  subst P q
  rw [iter_exp]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self))
  rw [← Nat.pow_add]
  apply exp_mono
  apply Nat.le_trans _ (B_bound k v)
  have h := Nat.mul_le_mul_left (k+2) (show n ≤ v+1 by omega)
  unfold B
  rw [Nat.mul_add (k+2) n,Nat.mul_add (k+2) (v+2)]
  rw [Nat.mul_add (k+2) v]
  rw [Nat.mul_add] at h
  omega

end Tree3.Grid

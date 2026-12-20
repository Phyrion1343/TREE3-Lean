import Phi.Encode

namespace Phi
open T Classical Tree3 Position
variable {a b c u v d : T} {x y z i j q : Nat}

structure Small (n : Nat) (a : T) : Prop where
  nf : NF a
  lt : a < S n

theorem Small.zero (n) : Small n Z := ⟨.zero,Z_lt (.high _)⟩
theorem Small.add (h : Small i a) (k : Small i b) : Small i (a ⊞ b) :=
  ⟨h.nf.add k.nf,add_lt h.nf k.nf (.high _) h.lt k.lt (.high _)⟩
theorem Small.sub (h : Small i a) (k : NF b) (l : b < a) : Small i b :=
  ⟨k,lt_trans l h.lt⟩
theorem Small.base (h : Small 0 a) : a < B := lt_trans h.lt (high_lt (by decide))

def pow (a : T) := op [a]
theorem NF.pow (h : NF a) : NF (Phi.pow a) := .term (.inl rfl) (by simp [h])
theorem Small.pow (h : Small i a) : Small i (Phi.pow a) :=
  ⟨h.nf.pow,op_high (by simp [h.lt])⟩
theorem wt_pow (a) : wt (pow a) = 1 + wt a := by simp [pow,wt_op,wts]
theorem pow_lt (l : a < b) : pow a < pow b :=
  op_less ⟨rfl,.rel l⟩ (by simp [Bdd]; exact lt_trans l (op_lt List.mem_cons_self))

noncomputable def many (a : T) : Nat → T
  | 0 => Z
  | n+1 => many a n ⊞ pow a
theorem Small.many (h : Small i a) (k) : Small i (Phi.many a k) := by
  induction k with
  | zero => exact .zero _
  | succ k ih => exact ih.add h.pow

theorem many_lt (ha : Small i a) (hb : Small i b) (l : a < b) (k) :
    many a k < pow b := by
  induction k with
  | zero => exact Z_lt (.op _)
  | succ k ih => exact add_lt (ha.many k).nf ha.pow.nf hb.pow.nf ih (pow_lt l) (.op _)

theorem wt_many (ha : Small i a) (k) : wt (many a k) ≤ 1+k*(wt a+2) := by
  induction k with
  | zero => simp [many]
  | succ k ih =>
    rw [many,Nat.succ_mul]
    have h := wt_add (ha.many k).nf ha.pow.nf
    rw [wt_pow] at h
    omega

theorem wt_tail (ha : NF a) (hb : NF b) : wt a ≤ wt (a ⊞ b) := by
  have e := add_cost ha hb
  rw [(ha.add hb).cost,ha.cost,hb.cost] at e
  by_cases z : a = Z
  · rw [z,wt_Z]; exact wt_pos _
  rw [if_neg z] at e
  split at e <;> split at e <;> omega

theorem wt_arg (ha : NF a) (hb : NF b) : wt b ≤ wt (a ⊞ pow b) := by
  rw [comm]; have h := wt_tail hb.pow ha; rw [wt_pow] at h; omega

def cap (u a : T) (x : Nat) := 48 + x + wt u + wt a
def budget (n : Nat) := 2^(16*n^2)

theorem budget_big (n) : n < budget n := by
  cases n with
  | zero => decide
  | succ n =>
    apply Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n := n+1))
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.pow_two]
    have := Nat.le_mul_of_pos_left (n+1) (show 0 < n+1 by omega); omega

theorem pay {n m e : Nat} (hn : 48 ≤ n) (he : e ≤ 8 + 3*space n)
    (h : budget n ≤ q) (hm : m ≤ 32*(n+1)^2) :
    ∃ p, q = p+e ∧ 5 ≤ p ∧ budget m ≤ 2^(tower (p-3)+2) + e := by
  have hs : 16*space n ≤ budget n := by
    have a : 1 ≤ n^2 := Nat.pow_pos (by omega)
    unfold space budget
    rw [show 16 = 2^4 by decide,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change 4+4*n^2 ≤ 16*n^2
    omega
  have v : 2*n+16 ≤ space n := by
    apply Nat.le_trans _ (Nat.lt_two_pow_self (n := 4*n^2))
    rw [Nat.pow_two]
    have := Nat.mul_le_mul_right n hn
    omega
  refine ⟨q-e,by omega,by omega,?_⟩
  apply Nat.le_add_right_of_le
  apply Nat.pow_le_pow_right (by decide)
  have w := Nat.le_trans hm (double_exponent n hn)
  calc
    16*m^2 ≤ 16*(2^n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
    _ = 2^(4+n*2) := by rw [Nat.pow_add,Nat.pow_mul]
    _ ≤ 2^(q-e-3) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_add_right_of_le (Records.tower_exp _)

def Bounds (u a : T) (ss : List Code) :=
  ∀ s ∈ ss, ∃ v b, Small 0 v ∧ Small 3 b ∧ s.outer = C v ∧ s.inner = C b ∧
    v ≤ u ∧ (v = u → b ≤ a)

def Finish (u a : T) (x last : Nat) :=
  ∀ q, budget (cap u a x) ≤ q → ∃ ss z, Trace q ss z ∧ Bounds u a ss ∧ last < z

def Path (u a : T) (x : Nat) (v b : T) (y : Nat) :=
  ∀ last, Finish v b y last → Finish u a x last

theorem Path.join (h : Path u a x v b y) (k : Path v b y c d z) :
    Path u a x c d z := fun n e => h n (k n e)

theorem stop (u a x) : Finish u a x x := by
  intro q h
  have := Nat.lt_of_lt_of_le (budget_big _) h
  exact ⟨[],q,.nil _,by simp [Bounds],by unfold cap at this; omega⟩

theorem move (hu : Small 0 u) (ha : Small 3 a)
    (l : v < u ∨ (v = u ∧ b < a))
    (k : cap v b y ≤ 32*(cap u a x+1)^2) : Path u a x v b y := by
  intro last rest q hq
  have p := safe hu.nf hu.base
  have r := safe ha.nf ha.lt
  let s : Code := ⟨C u,C a,p.1 hu.lt,p.2.1,r.2.2,r.2.1⟩
  have ec : s.cost ≤ 8+3*space (cap u a x) := by
    have i := Nat.le_trans (size_bound hu.nf hu.base) (space_mono
      (show wt u ≤ cap u a x by unfold cap; omega))
    have j := Nat.le_trans (size_bound ha.nf ha.lt) (space_mono
      (show wt a ≤ cap u a x by unfold cap; omega))
    change 8 + sz (C u) + 2*sz (C a) ≤ _
    omega
  obtain ⟨w,e,gw,bud⟩ := pay (by unfold cap; omega) ec hq k
  obtain ⟨ss,z,tr,bounds,hz⟩ := rest _ bud
  refine ⟨s::ss,z,.step e gw ?_ tr,?_,hz⟩
  · intro t m bad
    obtain ⟨i,j,hi,hj,eo,ei,lv,lb⟩ := bounds t m
    rw [eo,ei] at bad
    have pu := reflect hu.nf hi.nf hu.base hi.base bad.1
    rcases l with lt|⟨rfl,lt⟩
    · exact nlt (trans pu lv) lt
    · have pa := reflect ha.nf hj.nf ha.lt hj.lt bad.2
      exact nlt (trans pa (lb (eq_of_le lv pu))) lt
  · intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨u,a,hu,ha,rfl,rfl,refl _,fun _ => refl _⟩
    obtain ⟨i,j,hi,hj,eo,ei,lv,lb⟩ := bounds t m
    refine ⟨i,j,hi,hj,eo,ei,?_,?_⟩
    · exact trans lv (l.elim Or.inl (fun h => .inr h.1))
    · rintro rfl
      rcases l with lt|⟨rfl,lt⟩
      · exact (nlt lv lt).elim
      · exact trans (lb rfl) (.inl lt)

theorem basic_cost {p m n : Nat} (h : n ≤ p) (u : m ≤ 10*(p+1)+(n+1)*(p+1)) :
    m ≤ 32*(p+1)^2 := by
  rw [Nat.pow_two]
  have := Nat.mul_le_mul_right (p+1) (Nat.succ_le_succ h)
  have := Nat.le_mul_of_pos_left (p+1) (show 0 < p+1 by omega)
  simp only [Nat.succ_eq_add_one] at *
  omega
end Phi

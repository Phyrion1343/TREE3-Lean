import Phi.Length
import Phi.Index

/-! Short towers above the first common fixed point.
The bottom argument has to be shifted because φ[V] = V. -/
namespace Phi
open Classical

def τ : Nat → T
  | 0 => V
  | k+1 => pow (τ k)

noncomputable def tower : Nat → T
  | 0 => next (φω 0)
  | k+1 => φ [tower k]

theorem τ_small (k) : Small 1 (τ k) := by
  induction k with
  | zero => exact ⟨.high _,high_lt (by decide)⟩
  | succ k ih => exact ih.pow

theorem τ_nf (k) : NF (τ k) := (τ_small k).nf
theorem τ_atom (k) : Atom (τ k) := by cases k with
  | zero => exact .high _
  | succ => exact .op _

theorem τ_step (k) : τ k < τ (k+1) := op_lt List.mem_cons_self
theorem τ_le {i j} (e : i ≤ j) : τ i ≤ τ j := by
  induction e with
  | refl => exact refl _
  | step h ih => exact .inl (le_lt ih (τ_step _))

theorem τ_lim (k) : Lim (τ k) :=
  limit_atom (τ_nf _) (τ_atom _) (lt_le (op_high (by simp [Z_lt (Atom.high _)])) (τ_le (Nat.zero_le k)))

theorem wt_τ (k) : wt (τ k) = k+1 := by
  induction k with
  | zero => exact wt_S _
  | succ k ih => rw [τ,wt_pow,ih]; omega

private theorem unary_strict {a b} (ha : NF a) (hb : NF b) (p : a < b) :
    φ [a] < φ [b] := φ_strict (p := []) (by simp [Normal]) ha hb p

private theorem unary_min {a b} (ha : NF a) (hb : NF b) (s : Atom b)
    (p : ∀ t, NF t → t < a → φ [t] < b) : φ [a] ≤ b :=
  (φ_enumerates (p := []) (by simp [Normal]) ha).2 b
    ⟨⟨hb,(principal hb).mpr s,by intros; simp_all⟩,p⟩

private theorem unary_bound {a} (ha : NF a) (e : a < φ [a])
    (p : ∀ x, NF x → x < a → pow x < φ [a]) :
    pow a ≤ φ [a] := by
  have q := (φ_enumerates (p := []) (by simp [Normal]) ha).1.1
  refine (op_minimum (l := [a]) (.inl rfl) (by simp [Normal,ha])).2 _
    ⟨q.1,q.2.1,by simp [Bdd,e],?_⟩
  rintro ys r n (p|⟨len,f⟩) _
  · have := List.length_pos_iff.mpr (reg_ne r)
    change ys.length < 1 at p; omega
  · obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
    have nx := (normCONS.mp n).1
    have lt : x < a := by
      cases f with
      | rel p => exact p
      | cons z => cases z
    exact p _ nx lt

private theorem unary_lower {a} (ha : NF a) (h : Lim a) (e : a < φ [a]) :
    pow a ≤ φ [a] := by
  apply unary_bound ha e
  intro x nx lt
  exact le_lt (op_bound (l := [x]) (.inl rfl) (by simp [Normal,nx]))
    (unary_strict nx.next ha (h.closed ha nx lt))

private theorem tower_aux (k) : tower (k+1) = τ (k+1) ∧ NF (tower k) ∧ tower k < τ (k+1) := by
  have v : φ [V] = V := (high_common 0).2 0
  induction k with
  | zero =>
    simp only [tower,φω_eq]
    refine ⟨?_,(NF.high 0).next,(τ_lim 1).closed (τ_nf 1) (.high 0) (τ_step 0)⟩
    refine eq_of_le (unary_min (NF.high 0).next (τ_nf 1) (τ_atom 1) ?_)
      (op_bound (l := [V]) (.inl rfl) (by simp [Normal,V]; exact .high _))
    intro x nx l
    have p : x ≤ V := le_nlt fun t => nlt (next_le (.high _) nx t) l
    rcases p with p|rfl
    · exact lt_trans (unary_strict nx (.high _) p) (by rw [v]; exact τ_step 0)
    · rw [v]; exact τ_step 0
  | succ k ih =>
    have h := τ_nf (k+1)
    have m := τ_lim (k+1)
    rw [tower,ih.1]
    refine ⟨?_,h,τ_step _⟩
    refine eq_of_le (unary_min h h.pow (.op _) ?_) (unary_lower h m ?_)
    · intro x nx lt
      exact le_lt (eval_aux [x] (by simp) (by simp [Normal,nx])).2.2
        (pow_lt (m.closed h nx lt))
    · have u := unary_strict ih.2.1 h ih.2.2
      rw [show φ [tower k] = τ (k+1) from ih.1] at u
      exact u

theorem tower_eq (k) : tower (k+1) = τ (k+1) := (tower_aux k).1

/-- V repeated n times, in ordinary ordinal addition. -/
noncomputable def multiple (x : T) : Nat → T
  | 0 => Z
  | n+1 => ordinalSum x (multiple x n)

noncomputable def blocks : Nat → T
  | 0 => Z
  | n+1 => V ⊞ blocks n

theorem blocks_nf (n) : NF (blocks n) := by
  induction n with
  | zero => exact .zero
  | succ n ih => exact (NF.high 0).add ih

theorem blocks_le {n m} (e : n ≤ m) : blocks n ≤ blocks m := by
  induction e with
  | refl => exact refl _
  | step _ ih => exact trans ih (le_add' (.high 0) (blocks_nf _))

theorem blocks_parts (n) : parts (blocks n) = List.replicate n V := by
  induction n with
  | zero => exact parts_Z
  | succ n ih =>
    rw [blocks,factors (.high 0) (blocks_nf n),parts_S,ih,List.singleton_append,
      List.replicate_succ,sort_eq]
    refine List.pairwise_cons.mpr ⟨?_,ih ▸ (blocks_nf n).ordered.1⟩
    intro b m
    rw [(List.mem_replicate.mp m).2]
    exact refl _

theorem multiple_eq (n) : multiple (φω 0) n = blocks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [multiple,ih,φω_eq,ordinalSum,blocks_parts]
    have t := (blocks_nf (n+1)).unpack
    rw [blocks_parts,List.replicate_succ] at t
    cases n with
    | zero => exact t
    | succ n =>
      rw [List.replicate_succ]
      simp only [parts_S,List.takeWhile_cons,decide_eq_true (refl V),if_true,
        List.takeWhile_nil,List.singleton_append]
      exact t

theorem blocks_lt {b} (hb : NF b) (p : Atom b) (e : V < b) (n) : blocks n < b := by
  induction n with
  | zero => exact Z_lt p
  | succ n ih => exact add_lt (.high _) (blocks_nf _) hb e ih p

theorem blocks_V : V < blocks 4 := by
  have h := add_left_lt (NF.high 0) .zero (NF.high 0) (Z_lt (.high 0))
  rw [(NF.high 0).addZ] at h
  have e : blocks 2 = V ⊞ V := by rw [blocks,blocks,blocks,(NF.high 0).addZ]
  exact lt_le (by rw [e]; exact h : V < blocks 2) (blocks_le (by decide))

theorem blocks_lim : Lim (blocks 4) := by
  refine ⟨fun e => nlt (NF.high 0).zle (e ▸ blocks_V),?_⟩
  rintro ⟨b,h,e⟩
  have m : unit ∈ parts (blocks 4) := by rw [e,next_parts h]; simp
  rw [blocks_parts] at m
  exact (show unit ≠ V by intro e; cases e) (List.mem_replicate.mp m).2

noncomputable def β := pow (next (blocks 4))
theorem β_nf : NF β := (blocks_nf 4).next.pow
theorem V_β : V < β := lt_trans blocks_V (lt_trans (blocks_nf 4).lt_next (op_lt List.mem_cons_self))
theorem β_lim : Lim β := limit_atom β_nf (.op _)
  (lt_trans (op_high (by simp [Z_lt (Atom.high _)])) V_β)
theorem β_lt : β < τ 2 := pow_lt ((τ_lim 1).closed (τ_nf _) (blocks_nf 4)
  (blocks_lt (τ_nf 1) (τ_atom 1) (τ_step 0) 4))
theorem wt_β : wt β ≤ 11 := by
  have k (n) : wt (blocks (n+1)) ≤ 2*n+1 := by
    induction n with
    | zero => rw [blocks,blocks,(NF.high 0).addZ,wt_S]; decide
    | succ n ih =>
      have t := wt_add (NF.high 0) (blocks_nf (n+1))
      rw [wt_S] at t
      rw [blocks]; unfold V; omega
  rw [β,wt_pow]
  have : wt (blocks 4) ≤ 7 := k 3
  have := (blocks_nf 4).next_wt
  omega

private theorem four_eq : φ [blocks 4] = pow (blocks 4) := by
  have h := blocks_nf 4
  refine eq_of_le (unary_min h h.pow (.op _) ?_) (unary_lower h blocks_lim ?_)
  · intro x nx lt
    exact le_lt (eval_aux [x] (by simp) (by simp [Normal,nx])).2.2
      (pow_lt (blocks_lim.closed h nx lt))
  · have t := unary_strict (NF.high 0) h blocks_V
    rw [show φ [S 0] = V from (high_common 0).2 0] at t
    have q := (eval_aux [blocks 4] (by simp) (by simp [Normal,h])).1
    exact blocks_lt q.1 q.2.1 t 4

theorem β_eq : φ [next (multiple (φω 0) 4)] = β := by
  rw [multiple_eq]
  have h := blocks_nf 4
  have m (x) (hx : NF x) (e : x < next (blocks 4)) : x ≤ blocks 4 :=
    le_nlt fun l => nlt (next_le h hx l) e
  have k := unary_strict h h.next h.lt_next
  rw [four_eq] at k
  refine eq_of_le (unary_min h.next β_nf (.op _) ?_)
    (unary_bound h.next (le_lt (next_le h h.pow (op_lt List.mem_cons_self)) k) ?_)
  · intro x hx e
    have s := pow_lt h.lt_next
    rcases m x hx e with p|rfl
    · have j := unary_strict hx h p
      rw [four_eq] at j
      exact lt_trans j s
    · rw [four_eq]; exact s
  · intro x hx e
    rcases m x hx e with p|rfl
    · exact lt_trans (pow_lt p) k
    · exact k

/-- The ranks needed before and after the first forest of length at
most three. Neither exponent includes a successor step. -/
noncomputable def γ := pow (blocks 2)
noncomputable def θ := pow (blocks 3)

theorem γ_nf : NF γ := (blocks_nf 2).pow
theorem θ_nf : NF θ := (blocks_nf 3).pow
theorem blocks_inc (n) : blocks n < blocks (n+1) := by
  have t := add_left_lt (blocks_nf n) NF.zero (NF.high 0) (Z_lt (.high 0))
  rw [(blocks_nf n).addZ,comm] at t
  exact t
theorem V_γ : V < γ := le_lt (le_add (.high 0) (blocks_nf 1)) (op_lt List.mem_cons_self)
theorem γ_θ : γ < θ := pow_lt (blocks_inc 2)
theorem θ_β : θ < β := pow_lt (lt_trans (blocks_inc 3) (blocks_nf 4).lt_next)
theorem γ_lim : Lim γ := limit_atom γ_nf (.op _)
  (lt_trans (op_high (by simp [Z_lt (Atom.high _)])) V_γ)
theorem θ_lim : Lim θ := limit_atom θ_nf (.op _)
  (lt_trans (op_high (by simp [Z_lt (Atom.high _)])) (lt_trans V_γ γ_θ))

theorem short_wt (n) : wt (pow (blocks (n+1))) ≤ 2*n+2 := by
  induction n with
  | zero => rw [wt_pow,blocks,blocks,(NF.high 0).addZ,wt_S]; decide
  | succ n ih =>
    have e := wt_add (NF.high 0) (blocks_nf (n+1))
    rw [wt_S] at e
    rw [wt_pow] at ih
    rw [wt_pow,blocks]; unfold V; omega

theorem block_power_eq {n} (s : 2 ≤ n) :
    φ [multiple (φω 0) n] = pow (blocks n) := by
  have lo : V < blocks n := lt_le (by
    have t := blocks_inc 1
    rw [show blocks 1 = V by rw [blocks,blocks,(NF.high 0).addZ]] at t
    exact t) (blocks_le s)
  have l : Lim (blocks n) := by
    refine ⟨fun e => nlt (NF.high 0).zle (e ▸ lo),?_⟩
    rintro ⟨b,h,e⟩
    have m : unit ∈ parts (blocks n) := by rw [e,next_parts h]; simp
    rw [blocks_parts] at m
    exact (show unit ≠ V by intro e; cases e) (List.mem_replicate.mp m).2
  rw [multiple_eq]
  have h := blocks_nf n
  refine eq_of_le (unary_min h h.pow (.op _) ?_) (unary_lower h l ?_)
  · intro x nx lt
    exact le_lt (eval_aux [x] (by simp) (by simp [Normal,nx])).2.2
      (pow_lt (l.closed h nx lt))
  · have t := unary_strict (NF.high 0) h lo
    rw [show φ [S 0] = V from (high_common 0).2 0] at t
    have q := (eval_aux [blocks n] (by simp) (by simp [Normal,h])).1
    exact blocks_lt q.1 q.2.1 t n

end Phi

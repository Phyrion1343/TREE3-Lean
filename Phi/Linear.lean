import Phi.FiniteWindow
import Phi.StarSeed

/-! A linear bound on the input of H. The rank D lies below V·3.
One successor step above D absorbs the internal cost of the residual
calculus. This does not require global monotonicity of the hierarchy. -/
namespace Phi
open Tree3 Position Classical Seed.Triple
variable {x y : Nat} {a d : T}

/-- A linear bound for the actual norm of the initial residual ordinal,
as well as for the control parameter of the subsequent descent. -/
theorem mono_linear {c : Color} {t : RT} (h : Mono c t) :
    ∃ a, a < diag (max 2 (sz t-1)) ∧ wt a ≤ 40*sz t-24 ∧
      Rate Tree (Tree.cut (Mono c) t) a (5*sz t-3) := by
  obtain ⟨a,w,l,s,k⟩ := mono_narrow h (j := max 2 (sz t-1)) (by omega) (by omega)
  exact ⟨a,l,by have := k.wt; omega,k.weaken s⟩

theorem inner_floor (h : NF d) (lo : blocks 2 < d) (hi : d < κ) : 6 ≤ wt d := by
  obtain ⟨b,k,rfl⟩ := strip_blocks 2 h hi (.inl lo)
  have ne : b ≠ Z := by
    intro z
    rw [z,(blocks_nf _).addZ] at lo
    exact irrefl _ lo
  have p := add_cost (blocks_nf 2) k.nf
  rw [two_mass,h.cost,k.nf.cost,if_neg ne] at p
  have := offset_cost k.nf k.lt ne
  split at p <;> omega

theorem κ_cost : wt κ = 5 := by
  have m : mass κ = 6 := by rw [κ,mass,blocks_parts]; rfl
  rw [κ_nf.cost] at m
  split at m <;> omega

theorem below_κ (h : NF a) (lo : blocks 2 < a) (hi : a ≤ κ)
    (cost : wt a ≤ 3*x+8) : F a x ≤ F κ x := by
  apply hier_le_of (s := false) (f := Nat.succ) (fun _ => Nat.lt_succ_self _) h κ_nf hi
  intro d hd lim lt u
  have z : 5 ≤ wt d := by
    rcases u with e|rfl
    · have := inner_floor hd (lt_trans lo lt) e; omega
    · rw [κ_cost]; omega
  exact fs_max hd lim (by simp) ⟨h,lt,by omega⟩

theorem above_unit_cost (h : NF a) (l : unit < a) (u : a < V) : 3 ≤ wt a := by
  cases h with
  | zero => exact (nlt NF.unit.zle l).elim
  | high i => exact (nlt (high_mono (by omega)) u).elim
  | @term xs reg g =>
    rw [wt_op]
    cases xs with
    | nil => contradiction
    | cons x xs =>
      by_cases z : x = Z
      · subst x
        rcases reg with r|r
        · subst xs; exact (irrefl _ l).elim
        · contradiction
      have := offset_cost (normCONS.mp g).1 (lt_trans (op_lt List.mem_cons_self) u) z
      rw [wts]; omega
  | @sum a b _ _ _ _ _ => rw [wt_plus]; have := wt_pos a; have := wt_pos b; omega

theorem above_D_cost (h : NF d) (lo : D < d) (hi : d < κ) : 7 ≤ wt d := by
  obtain ⟨b,k,rfl⟩ := strip_blocks 2 h hi (.inl (lt_trans two_D lo))
  have l : unit < b := lt_nle fun e => nlt (add_le_left (blocks_nf 2) k.nf .unit e)
    (lt_trans (add_left_lt (blocks_nf 2) .unit (diagNF _) (diag_gt _)) lo)
  have ne : b ≠ Z := fun e => nlt NF.unit.zle (e ▸ l)
  have p := add_cost (blocks_nf 2) k.nf
  rw [two_mass,h.cost,k.nf.cost,if_neg ne] at p
  have := above_unit_cost k.nf l k.lt
  split at p <;> omega

/-- Raising the second argument from zero to one costs just one unit. -/
theorem cheap_above {j : Nat} (p : 1 ≤ j) :
    ∃ a, NF a ∧ diag j < a ∧ a < V ∧ wt a = 2*j+4 := by
  cases j with
  | zero => omega
  | succ j =>
    let a := op (unit :: unit :: List.replicate j Z)
    have k : unit < a := op_lt List.mem_cons_self
    have u : unit < V := op_high (by simp [Z_lt (Atom.high _)])
    refine ⟨a,.term (.inr (Atom.op _).ne) (normCONS.mpr ⟨.unit,diag_norm j⟩),?_,?_,?_⟩
    · rw [diag,List.replicate_succ]
      refine op_less ⟨rfl,.cons (.rel (Z_lt (.op _)))⟩ ?_
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact k
      rcases List.mem_cons.mp m with rfl|m
      · exact Z_lt (.op _)
      rw [(List.mem_replicate.mp m).2]; exact Z_lt (.op _)
    · apply op_high
      intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact u
      exact lt_trans (op_lt m) (diag_hi _ _)
    · have t := wt_diag j
      simp only [a,diag,wt_op,List.length_cons,List.length_replicate,wts,wt_unit] at t ⊢
      omega

theorem step_D (cost : 2*arityCap ≤ 3*x) : F (next D) x ≤ F κ x := by
  obtain ⟨a,n,l,r,w⟩ := cheap_above (by have := cap_big; omega : 1 ≤ arityCap)
  let c := blocks 2 ⊞ a
  have k : NF c := (blocks_nf 2).add n
  have u : c < κ := by
    have j := add_left_lt (blocks_nf 2) n (.high 0) r
    rwa [blocks_add] at j
  have b : D < c := add_left_lt (blocks_nf 2) (diagNF _) n l
  have p : wt c ≤ wt κ + 3*(x+1) := by
    have h := wt_add (blocks_nf 2) n
    have := two_weight
    rw [κ_cost]; unfold c; omega
  obtain ⟨g,t,_⟩ := fs_spec false κ_nf κ_spec.1 x
  have m := next_le D_nf g (lt_le b (fs_max κ_nf κ_spec.1 (by simp) ⟨k,u,p⟩))
  rw [F,hier_lim _ _ κ_nf κ_spec.1]
  apply hier_le_of (s := false) (f := Nat.succ) (fun _ => Nat.lt_succ_self _) D_nf.next g m
  intro d hd lim lt v
  have := above_D_cost hd (lt_trans D_nf.lt_next lt) (le_lt v t)
  exact fs_max hd lim (by simp) ⟨D_nf.next,lt,by have := D_nf.next_wt; have := D_cost; omega⟩

theorem linear_room (big : 48 ≤ x) (width : reserve ≤ 5*x) :
    32*startArg+32 ≤ F D x := by
  have g := F_le two_nf D_nf (.inl (lt_trans two_nf.lt_next three_D))
    (x := x) (by have := NF.unit.next_wt; rw [wt_unit] at this; unfold two; omega)
  have m := Nat.mul_le_mul_right (x+1) (show 65536 ≤ 2^(x+1) from pow2 (i := 16) (by omega))
  rw [← F_two] at m
  unfold startArg; omega

theorem linear_gap (cost : 2*arityCap ≤ 3*x) : 32*cutoff+32 ≤ F κ x := by
  have b := reserve_big
  have w := cost
  unfold arityCap at w
  have room := linear_room (x := x) (by omega) (by omega)
  apply Nat.le_trans _ (step_D cost)
  rw [F,hier_succ _ _ D_nf]
  apply Nat.le_trans _ (second (F_gt _) (by omega))
  exact limit_room_core D_nf D_lim three_D (by have := D_room; omega)
    (by have := reserve_lt; omega) room

theorem linear_weak_gap (h : Address.Upper 844424930131960) (lo : 187649984473770 ≤ x) :
    32*cutoff+32 ≤ F κ x := by
  apply linear_gap
  have e := Address.upper h
  unfold arityCap reserve; omega

private theorem iter_gap {g : Nat → Nat} (step : ∀ i j, 4 ≤ i → i+(y-x) ≤ j →
    g i+(y-x) ≤ g j) (grow : ∀ i, i < g i) {m n i j : Nat}
    (h : m ≤ n) (lo : 4 ≤ i) (d : i+(y-x) ≤ j) :
    iter g m i+(y-x) ≤ iter g n j := by
  induction m generalizing n i j with
  | zero =>
    rw [iter]
    exact Nat.le_trans d (Nat.le_trans (Nat.le_add_right _ _) (gain g grow n j))
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [iter,iter]
      exact ih (by omega) (by have := grow i; omega) (step i j lo d)

/-- A gap at least the norm plus four is preserved. This lemma is
local to the norm-maximal fundamental sequences used by F. -/
theorem F_far (ha : NF a) (lo : 4 ≤ x) (gap : x+wt a+4 ≤ y) :
    F a x+(y-x) ≤ F a y := by
  induction a using wf.induction generalizing x y with
  | h a ih =>
    by_cases z : a = Z
    · rw [z,F,hier_zero]; omega
    by_cases s : ∃ b, Prev a b
    · obtain ⟨b,h,rfl⟩ := s
      rw [F,hier_succ _ _ h,hier_succ _ _ h]
      apply iter_gap (x := x) (y := y) (m := x+1) (n := y+1) (j := y) _ (F_gt b) (by omega) lo (by omega)
      intro i j u v
      have := h.pred_wt
      have t := @ih b h.lt_next i j h u (by omega)
      omega
    have l : Lim a := ⟨z,s⟩
    have k : unit < a := by
      have t := l.closed ha .zero (ha.pos z)
      rw [show next Z = unit from NF.unit.Zadd] at t
      exact t
    have m : three < a := l.closed ha two_nf (l.closed ha NF.unit k)
    let b := fs false a x
    obtain ⟨g,t,w⟩ := fs_spec false ha l x
    have u : three ≤ b := fs_max ha l (by simp) ⟨three_nf,m,by have := three_cost; omega⟩
    have r := surplus g u (n := y) (by omega)
    have v := @ih b t x (F b y) g lo (by unfold b at *; omega)
    have p := F_le g.next ha (next_le g ha t) (x := y) (by have := g.next_wt; omega)
    have eq : F a x = F b x := hier_lim _ _ ha l _
    apply Nat.le_trans _ p
    rw [F,hier_succ _ _ g]
    apply Nat.le_trans _ (second (F_gt _) (by omega))
    change F a x + (y-x) ≤ F b (F b y)
    unfold b at *; omega

theorem H_increasing (lo : 4 ≤ x) (lt : x < y) :
    target (F κ x) < target (F κ y) := by
  obtain ⟨g,t,w⟩ := fs_spec false κ_nf κ_spec.1 x
  let b := fs false κ x
  have u : three ≤ b := fs_max κ_nf κ_spec.1 (by simp)
    ⟨three_nf,three_κ,by have := three_cost; omega⟩
  have l : blocks 2 ≤ b := fs_max κ_nf κ_spec.1 (by simp)
    ⟨blocks_nf 2,blocks_inc 2,by have := two_weight; omega⟩
  have r := surplus g u (n := y) (by omega)
  have v := F_far g lo (y := F b y) (by have := wt_κ; unfold b at *; omega)
  have s := surplus g u (n := F b (F b y)) (by have := F_gt b (F b y); unfold b at *; omega)
  have eq : F κ x = F b x := hier_lim _ _ κ_nf κ_spec.1 _
  apply target_lt
  apply Nat.le_trans _ (below_κ g.next (le_lt l g.lt_next) (next_le g κ_nf t)
    (by have := wt_κ; have := g.next_wt; omega))
  rw [F,hier_succ _ _ g]
  have it (n) (h : 2 ≤ n) : F b (F b (F b n)) ≤ iter (F b) (n+1) n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 2,iter,iter,iter]
    exact Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _)
  apply Nat.le_trans _ (it y (by omega))
  change 12*F κ x+16 ≤ F b (F b (F b y))
  unfold b at *
  omega

end Phi

namespace Phi

theorem weak_cap : weak+5 ≤ F four 48 := by
  obtain ⟨c,l,r,h,e⟩ := Finite.weak_spec.1
  have k : 4+l.length+1 ≤ F four 48 := Finite.weak_upper r h
  omega

theorem cap_eq : arityCap = (weak+5)/3 := by
  have := weak_cap
  have := weak_lower
  unfold arityCap reserve; omega

end Phi

namespace Tree3
open Phi

/-- The lower bound is internal to this project. -/
theorem tree3_fgh_star_below {u x : Nat} (lo : u ≤ 187649984473766)
    (p : x ≤ f (multiple (φω 0) 3) u) :
    f (ordinalSum (φω 3) (φω 0)) x < TREE3 := by
  rw [ordinary_Λ,Λ_eq]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B] at p
  exact Seed.Triple.star_lower lo p

/-- Uniform in the actual monochromatic maximum. -/
theorem tree3_fgh_linear_above {u x : Nat} (cost : 2*((weak+5)/3) ≤ 3*u)
    (p : f (multiple (φω 0) 3) u ≤ x) :
    TREE3 < f (ordinalSum (φω 3) (φω 0)) x := by
  rw [ordinary_Λ]
  rw [multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B] at p
  rw [← cap_eq] at cost
  have := linear_gap cost
  exact upper_cutoff x (by omega)

theorem tree3_fgh_linear :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 187649984473766 < TREE3 ∧ TREE3 < H ((2*((weak+5)/3)+2)/3) :=
  ⟨tree3_fgh_star_below (Nat.le_refl _) (Nat.le_refl _),
    tree3_fgh_linear_above (by omega) (Nat.le_refl _)⟩

theorem tree3_fgh_linear_finite :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 187649984473766 < TREE3 ∧ TREE3 < H ((2*(f four 48/3)+2)/3) := by
  refine ⟨tree3_fgh_linear.1,tree3_fgh_linear_above ?_ (Nat.le_refl _)⟩
  rw [f_small four_nf four_B]
  have := weak_cap; omega

theorem tree3_fgh_linear_window (h : Address.Upper 844424930131960) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 187649984473766 < TREE3 ∧ TREE3 < H 187649984473770 := by
  have t := tree3_fgh_linear
  rw [weak_exact h] at t
  exact t

theorem vertex_fgh_linear_window (h : Address.Upper 844424930131960) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    ∃ N, VertexReach N ∧ (∀ n, VertexReach n → n ≤ N) ∧
      H 187649984473766 < N ∧ N < H 187649984473770 :=
  ⟨TREE3,(vertex_reach_iff _).mpr tree3_spec.1,
    fun n p => tree3_spec.2 n ((vertex_reach_iff n).mp p),tree3_fgh_linear_window h⟩

theorem tree3_fgh_input_range (h : Address.Upper 844424930131960) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    (∀ u, u ≤ 187649984473766 → H u < TREE3) ∧
    (∀ u, 187649984473770 ≤ u → TREE3 < H u) := by
  constructor
  · exact fun _ lo => tree3_fgh_star_below lo (Nat.le_refl _)
  · intro u hi
    exact tree3_fgh_linear_above (by rw [weak_exact h]; omega) (Nat.le_refl _)

theorem tree3_H_strict {x y : Nat} (lo : 4 ≤ x) (lt : x < y) :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H x < H y := by
  dsimp only
  rw [ordinary_Λ,Λ_eq,multiple_eq,show blocks 3 = κ from rfl,f_small κ_nf κ_B]
  exact H_increasing lo lt

theorem tree3_fgh_linear_order :
    let v := φω 0
    let α := ordinalSum (φω 3) v
    let H := fun x => f α (f (multiple v 3) x)
    H 17233161839417 < H 187649984473766 ∧
    H 187649984473770 < H (2^(2^58)) := by
  have q : 48 ≤ 2^58 := by decide
  generalize 2^58 = k at *
  have p (n : Nat) (lo : 48 ≤ n) :=
    tree3_H_strict (x := 187649984473770) (y := 2^n) (by decide)
      (Nat.lt_of_lt_of_le (by decide : 187649984473770 < 2^48) (pow2 lo))
  exact ⟨tree3_H_strict (by decide) (by decide),p k q⟩

end Tree3

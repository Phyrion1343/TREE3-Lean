import Phi.Rows
import Phi.Offsets
import Phi.Compare
namespace Phi
open Tree3 Position Classical

noncomputable def E := mf (next V)
noncomputable def first := F three 3
noncomputable def secondArg := F β first
noncomputable def threshold := F three secondArg
noncomputable def κ := blocks 3
def scale := overhead 20 + 2^100
def warm := 1000000*scale
noncomputable def four := next three
def Mono (d : Color) (x : RT) := ∀ t, Emb t x → color t = d
def WeakLength (n : Nat) := ∃ (c : Color) (l : List RT),
  Run sz Emb 4 l ∧ All (Mono c) l ∧ l.length = n
def MaxWeak (n : Nat) := WeakLength n ∧ ∀ k, WeakLength k → k ≤ n
noncomputable def weak := if h : ∃ n, MaxWeak n then h.choose else 0
noncomputable def reserve := max 1000000 (min weak (F four 48)) + 13
noncomputable def reduced := F κ (F four 50)
noncomputable def startArg := 1952 + 176*reserve
noncomputable def sharp := F κ (F V first)
noncomputable def arityCap := (reserve-5)/3-1
noncomputable def D := blocks 2 ⊞ diag arityCap
noncomputable def peak := F D startArg
noncomputable def cutoff := F three peak
noncomputable def cubic := F three (F θ (F θ 3))
def Done (i : Nat) (l : List RT) := ∀ z, cutoff ≤ z → i+l.length ≤ target z
variable {a b : T} {i j u v w z : Nat} {l : List RT} {P Q A : RT → Prop}
  {R : List RT → Prop} {c : Color}

theorem E_nf : NF E := (NF.high 0).next.mf
theorem E_lim : Lim E :=
  limit_atom E_nf (.op _) (op_lt List.mem_cons_self)
theorem E_small : E < S 1 :=
  (Small.mf (show Small 1 (next V) from
    ⟨(NF.high _).next,(lim_S _).closed (.high _) (.high _) (high_lt (by decide))⟩)).lt
theorem V_E : V < E := lt_trans (NF.high 0).lt_next (mf_more _)
theorem three_β : three < β := lt_trans (three_low _) V_β

theorem pow2 {i j : Nat} (e : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) e

set_option exponentiation.threshold 65536 in
theorem first_big : 2^30000 ≤ first := by
  have e := F_three (x := 3) (by decide)
  exact Nat.le_trans (n := 2^30000) (m := 2^(2^(2^(3+1)))) (pow2
    (show 30000 ≤ 2^(2^(3+1)) by decide)) e

set_option exponentiation.threshold 65536 in
theorem scale_room : 32*warm+32 ≤ first := by
  have a : overhead 20 ≤ 2^10000 :=
    Nat.le_trans (m := 2^(20*(20+1)^2)) (overhead_bound 20) (pow2 (by decide))
  have b : 2^100 ≤ 2^10000 := pow2 (by decide)
  have k : scale ≤ 2^10001 := by
    exact Nat.le_trans (Nat.add_le_add a b) (Nat.le_of_eq (by rw [Nat.pow_succ 2 10000,Nat.mul_two]))
  apply Nat.le_trans _ first_big
  have p : 1 ≤ scale := Nat.le_trans (overhead_pos 20) (Nat.le_add_right _ _)
  apply Nat.le_trans (m := 2^26 * 2^10001) (Nat.le_trans
    (show 32*warm+32 ≤ 2^26*scale by unfold warm; omega)
    (Nat.mul_le_mul_left _ k))
  rw [← Nat.pow_add]
  exact pow2 (by decide)

theorem scale_pos : 1 ≤ scale := Nat.le_trans (overhead_pos 20) (Nat.le_add_right _ _)
theorem scale_big : 1000000*scale ≤ first := by
  have := scale_room
  unfold warm at this; omega

theorem first_huge : 1000000 ≤ first := Nat.le_trans
  (Nat.le_mul_of_pos_right _ scale_pos) scale_big

theorem three_γ : three < γ := lt_trans (three_low _) V_γ
theorem three_θ : three < θ := lt_trans three_γ γ_θ
theorem κ_nf : NF κ := blocks_nf 3
theorem κ_γ : κ < γ := blocks_lt γ_nf (.op _) V_γ 3
theorem V_κ : V < κ := by
  have t := blocks_inc 1
  rw [show blocks 1 = V by rw [blocks,blocks,(NF.high 0).addZ]] at t
  exact lt_trans t (blocks_inc 2)
theorem three_κ : three < κ := lt_trans (three_low _) V_κ

theorem many_blocks {j} (p : 2 ≤ j) : Lim (blocks j) ∧ ¬ Atom (blocks j) := by
  have bad : (parts (blocks j)).length = j := by rw [blocks_parts,List.length_replicate]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro e
    rw [e,parts_Z,List.length_nil] at bad
    omega
  · rintro ⟨b,h,e⟩
    have m : unit ∈ parts (blocks j) := by rw [e,next_parts h]; simp
    rw [blocks_parts] at m
    exact (show unit ≠ V by intro e; cases e) (List.mem_replicate.mp m).2
  · intro e
    rw [e.parts,List.length_singleton] at bad
    omega

theorem κ_spec : Lim κ ∧ ¬ Atom κ := many_blocks (by decide : 2 ≤ 3)

theorem wt_κ : wt κ ≤ 5 := by
  have k : wt (pow κ) ≤ 6 := short_wt 2
  rw [wt_pow] at k; omega

theorem reserve_big : 1000000 ≤ reserve := by unfold reserve; omega
theorem reserve_lt : reserve < startArg := by
  unfold startArg; omega

theorem start_overhead : startArg ≤ 8192*overhead (2+reserve) := by
  have h : ∀ a b : Nat, 2+a+1 ≤ b → 1952+176*a ≤ 8192*b := by intro a b h; omega
  exact h _ _ (overhead_big (2+reserve))

theorem cap_big : 2 ≤ arityCap := by unfold arityCap; have := reserve_big; omega

theorem D_nf : NF D := (blocks_nf _).add (diagNF _)
theorem D_lim : Lim D := Seed.Triple.shift 2 (diagNF _) (.inl (diag_hi _ _))
  (limit_atom (diagNF _) (diag_atom _) (diag_gt _))

theorem D_sum : ¬ Atom D := by
  intro h
  have t := congrArg List.length h.parts
  rw [D,factors (blocks_nf _) (diagNF _),(sort_perm _).length_eq,
    List.length_append,blocks_parts,List.length_replicate,(diag_atom _).parts] at t
  contradiction

theorem two_D : blocks 2 < D := by
  have k := add_left_lt (blocks_nf 2) .zero (diagNF arityCap) (Z_lt (diag_atom _))
  rwa [(blocks_nf 2).addZ] at k
theorem V_D : V < D := lt_trans
  (le_lt (le_add (.high 0) (blocks_nf 0)) (blocks_inc 1)) two_D
theorem three_D : three < D := lt_trans (three_low _) V_D

theorem D_lt : D < κ := by
  have k := add_left_lt (blocks_nf 2) (diagNF arityCap) (.high 0) (diag_hi _ _)
  rwa [Seed.Triple.blocks_add] at k

theorem D_cost : wt D ≤ 2*arityCap+7 := by
  have := wt_add (blocks_nf 2) (diagNF arityCap)
  rw [wt_diag] at this
  have := Seed.Triple.two_weight
  unfold D; omega

theorem D_room : wt D ≤ startArg := by
  have h := D_cost
  have := reserve_big
  have := reserve_lt
  unfold arityCap at h; omega

theorem start_lt : startArg < peak := F_gt _ _
theorem peak_le : peak ≤ cutoff := Nat.le_of_lt (F_gt _ _)
theorem surplus {d : T} (hd : NF d) (e : three ≤ d) {n} (big : 5 ≤ n) :
    32*n+32 ≤ F d n := by
  have p := F_le two_nf hd (.inl (lt_le two_nf.lt_next e)) (x := n)
    (by have t := NF.unit.next_wt; rw [wt_unit] at t; unfold two; omega)
  have q := Nat.mul_le_mul_right (n+1) (show 64 ≤ 2^(n+1) from pow2 (i := 6) (by omega))
  rw [← F_two] at q
  omega

theorem three_mono {x y : Nat} (le : x ≤ y) : F three x ≤ F three y := by
  have aux {j k : Nat} (u : j ≤ k) : F two j ≤ F two k := by
    have h := Nat.mul_le_mul (pow2 (Nat.succ_le_succ u)) (Nat.succ_le_succ u)
    rw [← F_two,← F_two] at h
    omega
  have it (m n i j) (k : m ≤ n) (p : i ≤ j) : iter (F two) m i ≤ iter (F two) n j := by
    induction m generalizing n i j with
    | zero => exact Nat.le_trans p (Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _))
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n => rw [iter,iter]; exact ih n _ _ (Nat.le_of_succ_le_succ k) (aux p)
  rw [F,three,hier_succ _ _ two_nf,hier_succ _ _ two_nf]
  exact it _ _ _ _ (Nat.succ_le_succ le) le

theorem four_nf : NF four := three_nf.next
theorem four_V : four < V := (lim_S 0).closed (.high 0) three_nf (three_low _)
theorem four_B : four < B := lt_trans four_V V_lt

theorem four_step (x) : F three (F four x) ≤ F four (x+1) := by
  have out (n v) : iter (F three) (n+1) v = F three (iter (F three) n v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n h => exact h (F three v)
  have same (n i j) (le : i ≤ j) : iter (F three) n i ≤ iter (F three) n j := by
    induction n generalizing i j with
    | zero => exact le
    | succ n h => exact h _ _ (three_mono le)
  have eq (n) : F four n = iter (F three) (n+1) n := hier_succ _ _ three_nf n
  rw [eq,eq,out (x+1) (x+1)]
  exact three_mono (same _ _ _ (Nat.le_succ _))

theorem four_mono {x y} (e : x ≤ y) : F four x ≤ F four y := by
  induction e with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_lt (F_gt _ _)) (four_step _))

theorem first_peak : first < peak := by
  have m : first ≤ F three startArg := three_mono (by have := reserve_big; have := reserve_lt; omega)
  have k : four < D := lt_trans four_V V_D
  have j := F_le four_nf D_nf (.inl k) (x := startArg)
    (by have := reserve_lt; have := reserve_big; have := three_cost; have := three_nf.next_wt
        unfold four; omega)
  apply Nat.lt_of_lt_of_le _ j
  have v : F three (F three startArg) ≤ F four startArg := by
    have h : 1 ≤ startArg := by have := reserve_lt; omega
    obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le h
    rw [F,four,hier_succ _ _ three_nf,e,Nat.add_comm 1,iter,iter]
    exact Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _)
  exact Nat.lt_of_le_of_lt m (Nat.lt_of_lt_of_le (F_gt _ _) v)
theorem first_le : first ≤ cutoff := Nat.le_trans (Nat.le_of_lt first_peak) peak_le

/-- Compare two arguments of a limit function by simulating the chosen
fundamental-sequence term and then taking two more iterations. -/
theorem limit_room_core (ha : NF a) (l : Lim a) (lo : three < a)
    {x y} (wt_a : wt a ≤ x+5) (big : 3 ≤ x) (gap : 32*x+32 ≤ y) :
    32*F three (F a x)+32 ≤ F a y := by
  obtain ⟨h,lt,w⟩ := fs_spec false ha l x
  let b := fs false a x
  have k : three ≤ b := fs_max ha l (by simp)
    ⟨three_nf,lo,by have := three_cost; have := wt_pos a; omega⟩
  have v : three ≤ next b := .inl (le_lt k h.lt_next)
  have e : F a x = F b x := hier_lim _ _ ha l _
  have t := F_sim h (x := x) (y := y) (by omega)
  change 4*(F b x+wt b+1) ≤ F (next b) y at t
  have g := F_gt (next b) y
  have u := Nat.le_trans (three_mono (show F a x ≤ F (next b) y by omega))
    (F_le three_nf h.next v (by have := three_cost; omega))
  have m := F_gt (next b) (F (next b) y)
  have p := surplus h.next v (n := F (next b) (F (next b) y)) (by omega)
  apply Nat.le_trans _ (F_le h.next.next ha (next_le h.next ha (l.closed ha h lt))
    (x := y) (by have := h.next_wt; have := h.next.next_wt; omega))
  rw [F,hier_succ _ _ h.next]
  change _ ≤ iter (F (next b)) (y+1) y
  have aux : ∀ n, 2 ≤ n → F (next b) (F (next b) (F (next b) y)) ≤ iter (F (next b)) (n+1) y := by
    intro n r
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le r
    rw [Nat.add_comm 2]
    rw [iter,iter,iter]
    exact Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _)
  apply Nat.le_trans _ (aux _ (by omega))
  change 32*F three (F a x)+32 ≤ F (next b) (F (next b) (F (next b) y))
  unfold b at *
  omega

theorem limit_room (ha : NF a) (l : Lim a) (lo : three < a) (wt_a : wt a ≤ 5)
    {x y} (big : 3 ≤ x) (gap : 32*x+32 ≤ y) :
    32*F three (F a x)+32 ≤ F a y :=
  limit_room_core ha l lo (by omega) big gap

theorem cutoff_bound : 32*cutoff+32 ≤ 32*F three (F κ startArg)+32 := by
  have h : peak ≤ F κ startArg := F_le D_nf κ_nf (.inl D_lt) (by have := D_room; omega)
  have := three_mono h
  unfold cutoff; omega

theorem overhead_room : 32*startArg+32 ≤ 2^(20*(2+reserve+1)^2+19) := by
  have u := Nat.mul_le_mul_right (2^19) (overhead_bound (2+reserve))
  rw [Nat.pow_add]
  have t : ∀ n : Nat, 0 < n → 32*(8192*n)+32 ≤ n*524288 := by intro n h; omega
  have a := Nat.le_trans (t _ (overhead_pos (2+reserve))) u
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 32 start_overhead) _) a

theorem finite_room : 32*startArg+32 ≤ F four 50 := by
  have t := four_step 48
  change _ ≤ F four 49 at t
  have u := four_step 49
  change _ ≤ F four 50 at u
  have a : 1000000 ≤ F four 48 :=
    Nat.le_trans first_huge (Nat.le_trans (three_mono (show 3 ≤ 48 by decide))
      (F_le three_nf four_nf (.inl three_nf.lt_next) (by have := three_cost; omega)))
  have b := surplus three_nf (refl _) (n := F four 48) (by omega)
  have k := double_exponent (F four 49) (by omega)
  have s := Nat.pow_le_pow_left (show 2+reserve+1 ≤ F four 49+1 by unfold reserve; omega) 2
  have v := Nat.lt_two_pow_self (n := F four 49 + 1)
  have w := pow2 (show F four 49 ≤ 2^(F four 49+1) by omega)
  have g := Nat.le_self_pow (show 2 ≠ 0 by decide) (F four 49+1)
  exact Nat.le_trans overhead_room (Nat.le_trans (pow2 (by omega))
    (Nat.le_trans (F_three (by omega)) u))

theorem finite_gap : 32*cutoff+32 ≤ reduced :=
  Nat.le_trans cutoff_bound <| limit_room κ_nf κ_spec.1 three_κ wt_κ (x := startArg)
    (by have := reserve_lt; have := reserve_big; omega) finite_room

theorem old_room : 32*F four 50+32 ≤ F V first := by
  have h := four_step 50
  change _ ≤ F four 51 at h
  have l := F_gt four 50
  have s := surplus three_nf (refl _) (n := F four 50) (by omega)
  have g := four_mono (show 51 ≤ first by have := first_huge; omega)
  have r := F_le four_nf (NF.high 0) (.inl four_V) (x := first)
    (by have := first_huge; have := three_nf.next_wt; have := three_cost; unfold four; omega)
  change F four first ≤ F V first at r
  omega

theorem reduced_gap : 12*reduced+16 ≤ sharp := by
  have h := limit_room κ_nf κ_spec.1 three_κ wt_κ
    (by have := F_gt four 50; omega : 3 ≤ F four 50) old_room
  change 32*F three reduced+32 ≤ sharp at h
  have := F_gt three reduced
  omega

theorem tight_gap : 32*cutoff+32 ≤ sharp := by
  have := finite_gap; have := reduced_gap; omega

theorem two_cover (a_nf : NF a) (a_lim : Lim a) (three_a : three < a) (wt_a : wt a ≤ 11) : F a first ≤ F a (F a 3) := by
  have big := first_huge
  have u : 32*first+32 ≤ F a 3 := by
    have k := F_le three_nf.next a_nf (next_le three_nf a_nf three_a)
      (x := 3) (by have := three_nf.next_wt; have := three_cost; omega)
    apply Nat.le_trans _ k
    rw [F,hier_succ _ _ three_nf]
    exact Nat.le_trans (surplus three_nf (refl _) (n := first) (by omega))
      (second (F_gt _) (by decide))
  obtain ⟨n,lt,w⟩ := fs_spec false a_nf a_lim first
  have k := F_sim n (x := first) (y := F a 3) (by omega)
  have j := F_le n.next a_nf (next_le n a_nf lt) (x := F a 3) (by have := n.next_wt; omega)
  have eq : F a first = F (fs false a first) first := hier_lim _ _ a_nf a_lim _
  omega

theorem launch : 12*threshold+16 ≤ F (next β) 3 := by
  have g : first < secondArg := F_gt β first
  have := first_huge
  have e : secondArg ≤ F β (F β 3) := two_cover β_nf β_lim three_β wt_β
  have le : threshold ≤ F β (F β (F β 3)) := Nat.le_trans (three_mono e)
    (F_le three_nf β_nf (.inl three_β) (by have := three_cost; omega))
  have : secondArg ≤ threshold := Nat.le_of_lt (F_gt _ _)
  have v := surplus β_nf (.inl three_β) (n := F β (F β (F β 3))) (by omega)
  rw [F,hier_succ _ _ β_nf]
  change _ ≤ F β (F β (F β (F β 3)))
  omega

theorem next_cover : F (next β) 3 ≤ F (τ 2) 3 :=
  F_gap β_nf.next (τ_nf 2) (lt_trans V_β β_nf.lt_next)
    (next_le β_nf (τ_nf _) β_lt) (τ_small 2).lt (by have := β_nf.next_wt; have := wt_β; omega)

theorem previous_gap : 12*F (τ 2) 3+16 ≤ F (S 1) 3 := by
  have k := F_le (τ_nf 2).next (.high 1)
    (.inl ((lim_S _).closed (.high _) (τ_nf _) (τ_small 2).lt)) (x := 3)
    (by have s := (τ_nf 2).next_wt; rw [wt_τ] at s; omega)
  apply Nat.le_trans _ k
  rw [F,hier_succ _ _ (τ_nf 2)]
  apply Nat.le_trans _ (second (F_gt _) (by decide))
  change 12*F (τ 2) 3+16 ≤ F (τ 2) (F (τ 2) 3)
  have := launch
  have := next_cover
  have := surplus (n := F (τ 2) 3) (τ_nf 2) (.inl (lt_trans three_β β_lt)) (by omega)
  omega

theorem inner_gap (ha : NF a) (t : three < a) :
    12*F three (F a (F a 3))+16 ≤ F (next a) 3 := by
  have b : first ≤ F a 3 := F_le three_nf ha (.inl t) (by have := three_cost; omega)
  have := first_huge
  have := F_gt a (F a 3)
  have j := F_le three_nf ha (.inl t) (x := F a (F a 3)) (by have := three_cost; omega)
  have := F_gt a (F a (F a 3))
  have := surplus ha (.inl t) (n := F a (F a (F a 3))) (by omega)
  rw [F,hier_succ _ _ ha]
  change 12*F three (F a (F a 3))+16 ≤ F a (F a (F a (F a 3)))
  omega

theorem cubic_gap : 12*cubic+16 ≤ F (next θ) 3 := inner_gap θ_nf three_θ

theorem index_gap (ha : NF a) (hb : NF b) (t : three < a) (lt : a < b)
    (w : wt (next a) ≤ 13) : 12*F a 3+16 ≤ F b 3 := by
  have h := F_le ha.next hb (next_le ha hb lt) (x := 3) w
  apply Nat.le_trans _ h
  rw [F,hier_succ _ _ ha]
  apply Nat.le_trans _ (second (F_gt _) (by decide))
  change 12*F a 3+16 ≤ F a (F a 3)
  have b : first ≤ F a 3 := F_le three_nf ha (.inl t) (by have := three_cost; omega)
  have := first_huge
  have := surplus ha (.inl t) (n := F a 3) (by omega)
  omega

theorem V_next_room : 32*F V first+32 ≤ F (next V) 3 := by
  have h := two_cover (NF.high 0) (lim_S 0) (three_low 0) (by rw [wt_S]; decide)
  change F V first ≤ F V (F V 3) at h
  have g := F_gt V first
  have := first_huge
  have t := surplus (NF.high 0) (.inl (three_low 0)) (n := F V (F V 3)) (by omega)
  change 32*F V (F V 3)+32 ≤ F V (F V (F V 3)) at t
  rw [F,hier_succ _ _ (.high 0)]
  change 32*F V first+32 ≤ F V (F V (F V (F V 3)))
  have := F_gt V (F V (F V (F V 3)))
  omega

theorem sharp_gap : 12*sharp+16 ≤ F (next κ) 3 := by
  have h := F_le (NF.high 0).next κ_nf (next_le (.high 0) κ_nf V_κ) (x := 3)
    (by have w := (NF.high 0).next_wt; rw [wt_S] at w; omega)
  have k := limit_room κ_nf κ_spec.1 three_κ wt_κ
    (by have := first_huge; have := F_gt V first; omega : 3 ≤ F V first)
    (Nat.le_trans V_next_room h)
  have := F_gt three sharp
  have := F_gt κ (F κ 3)
  have t := inner_gap κ_nf three_κ
  have q := F_gt three (F κ (F κ 3))
  change 32*F three sharp+32 ≤ F κ (F κ 3) at k
  omega

theorem new_gap : 12*cutoff+16 ≤ F (next κ) 3 := by
  have := tight_gap; have := sharp_gap; omega

theorem square_gap : 12*F (next κ) 3+16 ≤ F γ 3 :=
  index_gap κ_nf.next γ_nf (lt_trans three_κ κ_nf.lt_next)
    (γ_lim.closed γ_nf κ_nf κ_γ)
    (by have := wt_κ; have := κ_nf.next_wt; have := κ_nf.next.next_wt; omega)

theorem square_cubic : 12*F γ 3+16 ≤ cubic := by
  have e := index_gap γ_nf θ_nf three_γ γ_θ
    (by have : wt γ ≤ 4 := short_wt 1; have := γ_nf.next_wt; omega)
  exact Nat.le_trans e (Nat.le_trans (Nat.le_of_lt (F_gt _ _)) (Nat.le_of_lt (F_gt _ _)))

theorem cutoff_gap : 12*F (next θ) 3+16 ≤ threshold := by
  have j : wt θ ≤ 6 := short_wt 2
  have w := θ_nf.next_wt
  have := θ_nf.next.next_wt
  have := first_huge
  have k := F_sim θ_nf.next (x := 3) (y := first) (by omega)
  have l : F (next (next θ)) first ≤ secondArg :=
    F_le θ_nf.next.next β_nf
      (next_le θ_nf.next β_nf (β_lim.closed β_nf θ_nf θ_β)) (by omega)
  have e : first < secondArg := F_gt β _
  have s : 32*secondArg+32 ≤ threshold := surplus three_nf (refl _) (by omega)
  omega

theorem Done.cons {x} (h : Done (i+1) l) : Done i (x::l) := by
  intro z p
  rw [List.length_cons,show i+(l.length+1) = i+1+l.length by omega]
  exact h _ p

theorem trivial_end (s : i+l.length ≤ 1000000) : Done i l := by
  intro z p
  exact Nat.le_trans s (Nat.le_trans first_huge (Nat.le_trans first_le (Nat.le_trans p
    (Nat.le_of_lt (G_gt V z)))))

def Rated (X : Space) (P : X.α → Prop) (b : T) (w : Nat) : Prop :=
  ∃ a, Rate X P a w ∧ a < b

theorem Rated.relax {X : Space} {P : X.α → Prop} (h : Rated X P a u) (e : u ≤ v) :
    Rated X P a v := by
  obtain ⟨b,g,t⟩ := h
  exact ⟨b,g.weaken e,t⟩

theorem Rated.sub {X : Space} {P Q : X.α → Prop} (h : Rated X P a u) (p : ∀ x, Q x → P x) :
    Rated X Q a u := by
  obtain ⟨b,g,t⟩ := h
  exact ⟨b,g.sub p,t⟩

theorem Rated.union {X : Space} {P Q : X.α → Prop} (h : Rated X P a u) (g : Rated X Q a v)
    (n : NF a) (at' : Atom a) : Rated X (fun x => P x ∨ Q x) a (1+u+v) := by
  obtain ⟨b,r,t⟩ := h
  obtain ⟨c,s,p⟩ := g
  exact ⟨_,r.union s,add_lt r.nf s.nf n t p at'⟩

theorem Rated.sum {X : Space} {P Q : X.α → Prop} (h : Rated X P (S j) u)
    (g : Rated X Q (S j) v) : Rated X (fun x => P x ∨ Q x) (S j) (1+u+v) :=
  h.union g (.high _) (.high _)

theorem Rated.prod {X Y : Space} {P : X.α → Prop} {Q : Y.α → Prop}
    (h : Rated X P (S j) u) (g : Rated Y Q (S j) v) :
    Rated (X.pair Y) (X.both Y P Q) (S j) (1+u+v) := by
  obtain ⟨b,r,t⟩ := h
  obtain ⟨d,s,p⟩ := g
  exact ⟨_,r.prod s,((Small.add ⟨r.nf,t⟩ ⟨s.nf,p⟩).pow).lt⟩

theorem Rated.bag (h : Rated Tree P (S j) u) : Rated Forest (All P) (S j) (u+1) := by
  obtain ⟨b,r,t⟩ := h
  exact ⟨_,r.bag,(Small.mf ⟨r.nf,t⟩).lt⟩

theorem Rated.pull {X Y : Space} {P : X.α → Prop} {Q : Y.α → Prop}
    (h : Rated Y Q a u) (e : X.α → Y.α → Prop)
    (cov : ∀ x, P x → ∃ y, Q y ∧ e x y ∧ Y.cost y ≤ X.cost x)
    (back : ∀ x y v z, e x y → e v z → Y.rel y z → X.rel x v) : Rated X P a u := by
  obtain ⟨b,r,t⟩ := h
  exact ⟨_,r.pull e cov back,t⟩

theorem Rated.up {X : Space} {P : X.α → Prop}
    (h : Rated X P a u) (p : a < b) : Rated X P b u := by
  obtain ⟨d,r,t⟩ := h
  exact ⟨_,r,lt_trans t p⟩

theorem small_end (h : Rated Tree P B w) (u : w ≤ 10000*scale)
    (r : Run sz Emb i l) (ok : All P l) (p : 1 ≤ i) (e : i ≤ 10) : Done i l := by
  intro z t
  obtain ⟨a,k,j⟩ := h
  exact k.low j r ok p (by have := first_le; have := scale_big; have := scale_pos; omega) (.high _)

theorem high_end (h : Rate Tree A B 11)
    (r : Run sz Emb i l) (ok : All A l) (p : 1 ≤ i) (e : i ≤ 10) : Done i l := by
  intro z t
  apply mixed_end (c := 0) (empty Tree) (Z_lt (.high _))
    (point (X := Forest) (P := (· = [])) (by rintro _ rfl _ rfl; exact Matches.nil _))
    (op_high (by simp [Z_lt (Atom.high _)])) h r _ p
  · have := first_le; have := first_huge; omega
  · exact fun x m => .inr ⟨x,[],ok _ m,rfl,.inl ⟨rfl,rfl⟩⟩

end Phi

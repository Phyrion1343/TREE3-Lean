import Phi.Floor
import Phi.Uniform

/-! A decreasing pair of equal ordinal encodings separates entire
monochromatic computations, including a final block of combs. -/
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {u v a : T} {q x y z : Nat} {l k : List RT} {t : RT}

noncomputable def group (u : T) (t : RT) := R [C u,C u,t]
def Grouped (u : T) (t : RT) :=
  lastZone t ∨ ∃ v, Small 0 v ∧ v ≤ u ∧ ∃ x, Pale x ∧ t = group v x
def Win (q : Nat) (u : T) (y : Nat) :=
  ∃ l, Run sz Emb q l ∧ All (Grouped u) l ∧ target y < q+l.length

noncomputable def charge (u : T) := 5+2*sz (C u)
def fuel (u : T) (x : Nat) := 64+wt u+4*x
def Enough (u : T) (x y : Nat) := ∀ q, budget (fuel u x) ≤ q → Win q u y
def Route (u : T) (x : Nat) (v : T) (y : Nat) :=
  ∀ z, Enough v y z → Enough u x z

theorem Route.join {w : T} (p : Route u x v y) (r : Route v y w z) : Route u x w z :=
  fun i h => p i (r i h)

theorem plain_C (h : Small 0 u) : Pale (C u) :=
  ⟨(safe h.nf h.base).1 h.lt,(safe h.nf h.base).2.1⟩

theorem group_valid (h : Small 0 u) (p : Pale t) : Valid [C u,C u,t] := by
  have a := plain (plain_C h).1 (plain_C h).2
  have b := plain p.1 p.2
  simp [Valid,All,a,b]

theorem Grouped.clear (g : Grouped u t) : Clear t := by
  rcases g with p|⟨v,h,_,x,p,rfl⟩
  · exact Zone.clear (i := 0) (.inl p)
  · obtain ⟨a,_⟩ := plain_C h
    refine ⟨_,rfl,group_valid h p,?_⟩
    simp [cons,empty,miss (u := I) a,miss (u := I) p.1,miss (safe_of_plain a),miss (safe_of_plain p.1)]

theorem group_skip (hu : Small 0 u) (d : v < u) (g : Grouped v t) (b) :
    ¬ Emb (group u b) t := by
  intro e
  rcases g with ⟨m,rfl,h,j,_⟩|⟨w,h,l,x,p,rfl⟩
  · have z := degree (l := [C u,C u,b]) h e
    rw [j] at z
    exact (by decide : ¬ 3 ≤ 2) z
  · have n : ¬ Emb (C u) (C w) := fun r =>
      nlt (reflect hu.nf h.nf hu.base h.base r) (le_lt l d)
    have s := tally_le (l := [C u,C u,b]) (group_valid h p) e (C u)
    simp only [cons,empty,tick (Emb.refl _),miss n] at s
    have := one (C u) x
    omega

theorem attach_group (hu : Small 0 u) (d : v < u) (r : PlainRun x l)
    (le : x + charge u ≤ q) (h : Win (q+l.length) v y) : Win q u y := by
  obtain ⟨m,b,g,t⟩ := h
  have p : Run sz Emb q (l.map (group u)) := by
    apply r.1.map_offset (e := charge u) _ le
    · intro x _
      simp only [group,R,sz,forestSize,charge,show sz mark = 4 by rfl]; omega
    · intro x _ j n e
      exact cancel (k := [C u,C u]) (group_valid hu (r.2 _ n)) e
  refine ⟨_ ++ m,p.append (by rw [List.length_map]; exact b) ?_,?_,?_⟩
  · intro a ma j n e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ma
    exact group_skip hu d (g _ n) _ e
  · intro a ma
    rcases List.mem_append.mp ma with m|m
    · obtain ⟨_,f,rfl⟩ := List.mem_map.mp m
      exact .inr ⟨_,hu,refl _,_,r.2 _ f,rfl⟩
    · rcases g _ m with k|⟨_,s,w,k⟩
      · exact .inl k
      · exact .inr ⟨_,s,.inl (le_lt w d),k⟩
  · rw [List.length_append,List.length_map]; omega

theorem comb_pay {p m} (n : 100 ≤ p) (s : m ≤ 512*p) :
    budget m ≤ 2^(tower (p-3)+2) := by
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_add_right_of_le
  apply Nat.le_trans _ (Records.tower_exp _)
  have a := double_exponent (p-22) (by omega)
  have b : m ≤ 1024*(p-22+1) := by omega
  apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left b 2))
  rw [Nat.mul_pow,← Nat.mul_assoc]
  have b := Nat.mul_le_mul_left 524288 a
  rw [← Nat.mul_assoc] at b
  rw [show p-3 = 19+(p-22) by omega]
  rw [Nat.pow_add]
  exact b

theorem group_block (hu : Small 0 u) (d : v < u)
    (r : PlainRun x l) (no : ∀ t ∈ l, ¬ Fig 0 2 t) (le : x+charge u = q)
    (n : 100 ≤ x+l.length) (s : fuel v y ≤ 512*(x+l.length)) (g : Enough v y z) :
    Win q u z := by
  obtain ⟨k,rk,good,e⟩ := K_lower 0 (p := x+l.length) (by omega)
  have run : PlainRun x (l++k) := by
    refine ⟨r.1.append rk (fun t m a f h => no _ m ((K_fig (good _ f)).down h)),?_⟩
    intro a m
    rcases List.mem_append.mp m with m|m
    · exact r.2 _ m
    · exact ⟨plain_fig (by decide) (good _ m),plain_fig (by decide) (good _ m)⟩
  apply attach_group hu d run (Nat.le_of_eq le)
  apply g
  rw [List.length_append]
  have := comb_pay n s
  omega

theorem group_room (h : Small 0 u) (e : budget (fuel u x) ≤ q) :
    ∃ p, p + charge u = q ∧ 100 ≤ p ∧ 32*(fuel u x + 1)^2 ≤ p ∧ budget (60+4*x) ≤ p := by
  let n := fuel u x
  have s : 64 ≤ n := by unfold n fuel; omega
  have mul : 64*n ≤ n*n := Nat.mul_le_mul_right n s
  have f : 16*space n ≤ q := by
    apply Nat.le_trans _ e
    unfold budget space
    rw [show 16 = 2^4 by decide,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change 4+4*n^2 ≤ 16*n^2
    rw [Nat.pow_two]; omega
  have a := Nat.le_trans (size_bound h.nf h.base)
    (space_mono (show wt u ≤ n by unfold n fuel; omega))
  have b : 2^n ≤ space n := by
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.pow_two]; omega
  have c := Nat.lt_two_pow_self (n := n)
  have j := double_exponent n (by omega)
  have t : 2*budget (60+4*x) ≤ q := by
    apply Nat.le_trans _ e
    unfold budget
    rw [← Nat.pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    unfold fuel
    have k := Nat.pow_le_pow_left (show (60+4*x)+1 ≤ 64+wt u+4*x by omega) 2
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add] at k
    simp only [Nat.pow_two] at k ⊢; omega
  change 32*(fuel u x+1)^2 ≤ 2^n at j
  unfold charge
  exact ⟨q-(5+2*sz (C u)),by omega,by omega,by omega,by omega⟩

theorem jump (hu : Small 0 u) (lt : v < u)
    (e : fuel v y ≤ 32*(fuel u x+1)^2) : Route u x v y := by
  intro z g q b
  obtain ⟨p,r,s,k,_⟩ := group_room hu b
  exact group_block (l := []) hu lt ⟨.nil,by simp [All]⟩ (by simp) r
    (by simp; omega) (by simp; omega) g

theorem base_jump (hu : Small 0 u) (lt : v < u) (w : wt v ≤ wt u) :
    Route u x v (F V x) := by
  intro z g q b
  obtain ⟨p,r,s,k,c⟩ := group_room hu b
  obtain ⟨l,a,big,no⟩ := plain_boxes c
  have t : fuel u x+1 ≤ (fuel u x+1)^2 := Nat.le_self_pow (by decide) _
  exact group_block hu lt a no r (by omega) (by unfold fuel at *; omega) g

theorem end_game (x) : Enough Z x x := by
  intro q h
  have k : budget (60+4*x) ≤ q := by
    apply Nat.le_trans _ h
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold fuel; omega
  obtain ⟨s,z,tr,b,u⟩ := final_run k
  obtain ⟨l,r,e,v⟩ := expand_trace tr
  exact ⟨_,r,fun _ m => .inl (emitted_last b (e _ m)),by omega⟩

end Phi.Seed

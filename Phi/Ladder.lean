import Phi.Plain

/-! Distinct pairs of decreasing equal chains separate the runs. -/
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark

variable {q k i j x y z : Nat} {t u : RT} {l : List RT}

def lastZone (t : RT) := ∃ m, t = R m ∧ Valid m ∧ m.length = 2 ∧
  tally I m ≤ 1 ∧ tally mark m = 0
def rung (j : Nat) (t : RT) := R [line 0 j,line 0 j,t]
def Zone (i : Nat) (t : RT) := lastZone t ∨ ∃ j < i, ∃ x, Pale x ∧ t = rung j x
def Goal (q i z : Nat) := ∃ l, Run sz Emb q l ∧ All (Zone i) l ∧ z < q+l.length

theorem emitted_last {ss : List Code} {a b : T}
    (h : Bounds a b ss) (e : Emitted ss t) : lastZone t := by
  obtain ⟨l,rfl,v,u,_⟩ := (final_gate h e).1
  obtain ⟨s,_,y,k,eq⟩ := e
  have w : l = [s.outer,tagged (box s.inner y)] := by
    change R l = R _ at eq
    exact (List.cons.inj (node.inj eq).2).2
  refine ⟨l,rfl,v,by rw [w]; rfl,u,?_⟩
  rw [w,cons,cons,empty,miss (safe_of_plain s.plain),miss (safe_tagged s.safe k)]

theorem pale_line (i) : Pale (line 0 i) := by
  induction i with
  | zero => exact ⟨absent_leaf (by decide),absent_leaf (by decide)⟩
  | succ i ih => exact ⟨absent_up (by decide) ih.1,absent_up (by decide) ih.2⟩

theorem rung_valid (j) (p : Pale t) : Valid [line 0 j,line 0 j,t] := by
  have h := plain (pale_line j).1 (pale_line j).2
  have g := plain p.1 p.2
  simp [Valid,All,h,g]

theorem rung_avoid (h : Zone i u) (t) : ¬ Emb (rung i t) u := by
  intro e
  rcases h with ⟨m,rfl,v,d,_⟩|⟨j,lt,b,p,rfl⟩
  · have k := degree (l := [_,_,t]) v e
    rw [d] at k
    exact (by decide : ¬ 3 ≤ 2) k
  · have k := tally_le (l := [line 0 i,line 0 i,t]) (rung_valid _ p) e (line 0 i)
    have z : ¬ Emb (line 0 i) (line 0 j) := fun a => Nat.not_le.mpr lt (line_iff.mp a)
    simp only [cons,empty,tick (Emb.refl _),miss z] at k
    have := one (line 0 i) b
    omega

def extraCost (i : Nat) := 7+2*i

theorem place (r : PlainRun x l) (s : x+extraCost i ≤ q)
    (h : Goal (q+l.length) i z) : Goal q (i+1) z := by
  have a : Run sz Emb q (l.map (rung i)) := by
    apply r.1.map_offset (e := extraCost i) _ s
    · intro t m
      simp only [rung,R,sz,forestSize,size_line,extraCost,show sz mark = 4 from rfl]; omega
    · intro t _ y m e
      exact cancel (k := [line 0 i,line 0 i]) (rung_valid _ (r.2 _ m)) e
  obtain ⟨m,b,v,t⟩ := h
  refine ⟨_ ++ m,a.append (by rw [List.length_map]; exact b) ?_,?_,?_⟩
  · intro u f y n e
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp f
    exact rung_avoid (v _ n) d e
  · intro u f
    rcases List.mem_append.mp f with f|f
    · obtain ⟨d,k,rfl⟩ := List.mem_map.mp f
      exact .inr ⟨_,Nat.lt_succ_self _,d,r.2 _ k,rfl⟩
    · rcases v _ f with p|⟨j,k,w⟩
      · exact .inl p
      · exact .inr ⟨_,Nat.lt_succ_of_lt k,w⟩
  · rw [List.length_append,List.length_map]; omega

/-- One comb block pays the full encoding cost of the next computation. -/
theorem boost (h : 10000 ≤ q) (e : x ≤ q) (n : i ≤ 1000)
    (rest : ∀ d, q ≤ d → budget (60+4*x)+2010 ≤ d → Goal d i z) :
    Goal q (i+1) z := by
  let p := q-extraCost i
  have ep : p+extraCost i = q := by unfold p extraCost; omega
  have big : 7000 ≤ p := by unfold p extraCost; omega
  obtain ⟨l,r,k,t⟩ := K_lower 0 (p := p) (by omega)
  have v : PlainRun p l :=
    ⟨r,fun u m => ⟨plain_fig (by decide) (k _ m),plain_fig (by decide) (k _ m)⟩⟩
  apply place v (Nat.le_of_eq ep)
  apply rest _ (by omega)
  have w : 16*(60+4*x)^2 ≤ tower (p-3) := by
    have m := double_exponent (p-8) (by omega)
    have a : 60+4*x ≤ 8*((p-8)+1) := by unfold extraCost at ep; omega
    apply Nat.le_trans _ (Records.tower_exp _)
    apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left a 2))
    rw [Nat.mul_pow,← Nat.mul_assoc]
    have b := Nat.mul_le_mul_left 32 m
    rw [← Nat.mul_assoc] at b
    rw [show p-3 = 5+(p-8) by omega,Nat.pow_add]
    exact b
  have a : budget (60+4*x) ≤ 2^tower (p-3) := Nat.pow_le_pow_right (by decide) w
  have b := tower_gt (p-3)
  have d := Nat.lt_two_pow_self (n := tower (p-3))
  rw [Nat.pow_add] at t
  omega

theorem climb (n : Nat) (limit : n ≤ 500) (big : 10000 ≤ q) (e : x ≤ q)
    (u : y ≤ iter (F V) n x) : Goal q (2*n+1) (target y) := by
  induction n generalizing q x with
  | zero =>
    have le : y ≤ q := Nat.le_trans u e
    apply boost big le (by decide)
    intro d _ cost
    obtain ⟨ss,z,tr,b,h⟩ := final_run (x := y) (q := d) (by omega)
    obtain ⟨l,r,g,w⟩ := expand_trace tr
    exact ⟨_,r,fun _ m => .inl (emitted_last b (g _ m)),w ▸ h⟩
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    apply boost big e (by omega)
    intro d hd cost
    have k : budget (60+4*x) ≤ d-extraCost (2*n+1) := by unfold extraCost; omega
    obtain ⟨l,r,h⟩ := plain_V k
    apply place r (by unfold extraCost; omega)
    exact ih (by omega) (by omega) (x := F V x) (by omega) u

end Phi.Seed

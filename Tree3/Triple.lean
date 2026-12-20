import Tree3.CombCode

namespace Tree3

/-- Only the first-coordinate slices 1 and 0 of the three-parameter
construction are needed. -/
def TripleAt (p : Nat) (D : RT → Prop) (t : RT) :=
  ∃ f g, Family p D t f ∧ Family p D t g ∧ ∀ x y, ¬ Emb (f x) (g y)

private theorem poly_exp {n : Nat} (hn : 256 ≤ n) :
    10^30*((n+1)*(n+1)) ≤ 2^n := by
  induction hn with
  | refl => decide
  | @step n h ih =>
    have hh : 256 ≤ n := h
    have hs := Nat.mul_le_mul_right n hh
    have le : (n.succ+1)*(n.succ+1) ≤ 2*((n+1)*(n+1)) := by
      rw [show (n.succ+1)*(n.succ+1) = n*n+4*n+4 by grind,
          show (n+1)*(n+1) = n*n+2*n+1 by grind]; omega
    rw [Nat.pow_succ]; omega

theorem double_growth {p : Nat} (hp : 10^16 ≤ p) :
    10000000000*p^3 ≤ p*2^(p/10000000000) := by
  let n := p/10000000000
  have big := poly_exp (n := n) (by unfold n; omega)
  have h : p ≤ 10000000000*(n+1) := by unfold n; omega
  have hsq := Nat.mul_le_mul h h
  rw [show 10000000000*(n+1)*(10000000000*(n+1)) = 10^20*((n+1)*(n+1)) by grind] at hsq
  have hb : 10000000000*(p*p) ≤ 2^n := by omega
  rw [show 10000000000*p^3 = p*(10000000000*(p*p)) by grind]
  exact Nat.mul_le_mul_left _ hb

theorem TripleAt.grow {p : Nat} {D : RT → Prop} {t : RT} (h : TripleAt p D t)
    (hp : 10^16 ≤ p) {u : List RT} (hu : Run sz Emb 1 u)
    (eq : p = 1+u.length) (safe : ∀ x ∈ u, ¬ Emb x t) :
    ∃ l, Run sz Emb 1 (u++l) ∧ Comb.All D l ∧ 2^(p^3) ≤ p+l.length := by
  obtain ⟨f,g,hf,hg,no⟩ := h
  obtain ⟨a,ha,ea,ma⟩ := hf.grow (p := p) (by omega)
    (n := p/10000000000) (by omega)
  obtain ⟨b,hb,eb,mb⟩ := hg.grow (p := p+a.length) (by omega)
    (Nat.le_trans (double_growth hp) ea)
  have both := ha.append hb (by
    intro x hx y hy
    obtain ⟨_,_,_,rfl⟩ := ma _ hx
    obtain ⟨_,_,_,rfl⟩ := mb _ hy
    exact no _ _)
  refine ⟨a++b,hu.append (by rw [← eq]; exact both) ?_,?_,?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨_,_,_,rfl⟩ := ma _ h
      exact hf.safe hu eq safe x hx _
    · obtain ⟨_,_,_,rfl⟩ := mb _ h
      exact hg.safe hu eq safe x hx _
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · obtain ⟨_,_,_,rfl⟩ := ma _ h; exact hf.outside _
    · obtain ⟨_,_,_,rfl⟩ := mb _ h; exact hg.outside _
  · have h' := Nat.mul_le_mul_right (2^(p^3)) (show 1 ≤ p+a.length by omega)
    rw [Nat.one_mul] at h'
    rw [List.length_append,← Nat.add_assoc]; exact Nat.le_trans h' eb

theorem Run.map_offset {p q e : Nat} {l : List RT} (h : Run sz Emb p l)
    (f : RT → RT) (hp : p+e ≤ q) (cost : ∀ x ∈ l, sz (f x) ≤ sz x+e)
    (back : ∀ x ∈ l, ∀ y ∈ l, Emb (f x) (f y) → Emb x y) :
    Run sz Emb q (l.map f) := by
  induction h generalizing q with
  | nil => exact .nil
  | @cons p x l cx bad _ ih =>
    have := cost x (by simp)
    refine .cons (by omega) ?_ (ih (by omega)
      (fun _ h => cost _ (List.mem_cons_of_mem _ h))
      (fun _ h _ k => back _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ k)))
    intro y hy e
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact bad z hz (back x (by simp) _ (List.mem_cons_of_mem _ hz) e)

namespace Records
open Comb Grid
theorem offset_bound {s d : Nat} (hs : 10^16 ≤ s) (hd : d ≤ 2^(10000*s*s)) :
    s+1+(7*d+1) < 2^(s^3) := by
  have h : s ≤ 2^(10000*s*s) := by
    apply Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    apply exp_mono
    simpa using Nat.mul_le_mul_right s (show 1 ≤ 10000*s by omega)
  have le : 10000*s*s+4 ≤ s^3 := by
    have b := Nat.mul_le_mul_right (s*s) (show 10004 ≤ s by omega)
    have z : s ≤ s*s := by simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [Nat.mul_assoc,show s^3 = s*(s*s) by grind]; omega
  have high := exp_mono le
  rw [Nat.pow_add] at high
  omega

/-- The first s-1 items rule out no monochromatic c-comb. The item at s
is discarded and all later items are encoded after the longer prefix. -/
theorem no_triple {N s d : Nat} {c : Color} {u l : List RT} {x t : RT}
    (hn : IsTREE3 N) (run : Run sz Emb 1 (u++x::l)) (eq : (u++x::l).length = N)
    (hi : s = 1+u.length) (hs : 10^16 ≤ s) (free : ∀ y ∈ u, ¬ World c y)
    (hd : d ≤ 2^(10000*s*s)) {C : Code d}
    (valid : C.Valid (fun a => a ∈ l)) (bud : C.Budget (fun a => a ∈ l))
    (ht : t ∈ l) : ¬ TripleAt s (fun z => ¬ World c z) t := by
  intro h
  obtain ⟨hu,rest,cross⟩ := run.split
  obtain ⟨v,hv,ov,ev⟩ := h.grow hs hu hi (fun y hy => cross y hy t (List.mem_cons_of_mem x ht))
  have space := offset_bound hs hd
  have len : s+1+(7*d+1) < 1+(u++v).length := by rw [List.length_append]; omega
  have added : Run sz Emb (1+(u++v).length) (l.map (C.encode c)) := by
    apply rest.uncons.2.2.map_offset (e := 7*d+1) _ (by omega)
    · intro a ha; rw [← Nat.add_assoc]; exact Code.cost bud ha
    · intro a ha b hb; exact Code.reflect valid ha hb
  have both := hv.append added (by
    intro a ha b hb he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have w := world_down (C.world c y) he
    exact (List.mem_append.mp ha).elim (fun m => free _ m w) (fun m => ov _ m w))
  have b := hn.bound both
  simp only [List.length_append,List.length_map,List.length_cons] at b eq len
  omega
end Records
end Tree3

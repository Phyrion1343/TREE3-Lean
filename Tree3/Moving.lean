import Tree3.Split
namespace Tree3.Measure
open RT Comb Classical
noncomputable section

theorem pool_distinct : (pool 2).Nodup := by
  let key (x : RT) := (color x,(kids x).map color)
  have h : ((pool 2).map key).Nodup := by unfold key; decide
  rw [List.Nodup,List.pairwise_map] at h
  exact h.imp (by intro a b he e; exact he (congrArg key e))

theorem pool_small : ∀ t ∈ pool 2, sz t ≤ 2 := by decide

theorem times (f : RT → Nat) (n : Nat) (a : RT) :
    ((List.replicate n a).map f).sum = n * f a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]

def Vec.put (a : RT) (n : Nat) (v : Vec) : Vec :=
  if sz a = 2 then ⟨n::v.x,v.y,v.z⟩ else ⟨v.x,n::v.y,v.z⟩

inductive Moving : List RT → Vec → List RT → Prop
  | nil : Moving [] 0 []
  | skip {a p v l} (h : Moving p v l) : Moving (a::p) v l
  | use {a p v l} (n : Nat) (ha : sz a ≤ 2) (h : Moving p v l) :
      Moving (a::p) (v.put a n) (List.replicate (100*(n+1)) a ++ l)

variable {p l s : List RT} {v : Vec} {a : RT}

theorem Moving.part (h : Moving p v l) : l ⊆ p := by
  induction h with
  | nil => exact List.Subset.refl _
  | skip _ ih => exact fun _ he => List.mem_cons_of_mem _ (ih he)
  | use _ _ _ ih =>
    intro x hx
    simp only [List.mem_append,List.mem_replicate] at hx
    exact List.mem_cons.mpr (hx.imp And.right (fun e => ih e))

theorem Moving.bulk (h : Moving p v l) (P : RT → Prop) : ∃ m, tally P l = 100*m := by
  induction h with
  | nil => exact ⟨0,rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n _ _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨(n+1)*bit (P a)+m,?_⟩
    unfold tally at *
    rw [List.map_append,List.sum_append,times,hm,Nat.mul_add 100 _ m,Nat.mul_assoc]

theorem Moving.round (h : Moving p v l) (small : s.length < 100) (P : RT → Prop) :
    tally P (l++s)/100 = tally P l/100 := by
  obtain ⟨m,hm⟩ := h.bulk P
  have := tally_le P s
  rw [show tally P (l++s) = tally P l + tally P s by simp [tally],hm]; omega

def exactTest (r k : Nat) (l : List RT) (a : RT) :=
  if sz a = r then bit (k < tally (· = a) l/100) else 0

theorem Moving.reduce (h : Moving p v l) (small : s.length < 100) (r k : Nat) :
    test r k (l++s) = exactTest r k l := by
  funext a
  unfold test exactTest
  split
  next eq =>
    have aux : tally (fun x => r < sz x ∨ x = a) l =
        tally (fun x => r < sz x) l + tally (· = a) l := by
      clear h
      induction l with
      | nil => rfl
      | cons t l ih =>
        simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
        rw [ih]
        by_cases e : t = a
        · subst t; simp [eq,bit]; omega
        · simp [e,bit,Nat.add_assoc]
    obtain ⟨m,hm⟩ := h.bulk (fun x => r < sz x)
    unfold more incl
    rw [h.round small,h.round small,aux,hm]
    unfold bit; split <;> split <;> omega
  · rfl

theorem no_tally {a : RT} (ne : a ∉ l) : tally (· = a) l = 0 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp at ne
    simp [tally,bit,Ne.symm ne.1] at ih ⊢
    exact ih ne.2

theorem Moving.hist (h : Moving p v l) (nd : p.Nodup) (k : Nat) :
    (p.map (exactTest 2 k l)).sum = hits v.x k ∧
    (p.map (exactTest 1 k l)).sum = hits v.y k := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | @skip a p v l h ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    have nz := no_tally (l := l) (a := a) (fun ha => ne (h.part ha))
    have e (r) : exactTest r k l a = 0 := by simp [exactTest,nz,bit]
    simp only [List.map_cons,List.sum_cons,e,Nat.zero_add]
    exact ih nd
  | @use a p v l n ha h ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨x,y⟩ := ih nd
    let u := List.replicate (100*(n+1)) a ++ l
    have eq (r) : p.map (exactTest r k u) = p.map (exactTest r k l) := by
      apply List.map_inj_left.mpr
      intro b hb
      have nb : a ≠ b := fun e => ne (e.symm ▸ hb)
      have e : tally (· = b) u = tally (· = b) l := by
        unfold u tally
        rw [List.map_append,List.sum_append,times]; simp [bit,nb]
      rw [exactTest,exactTest,e]
    have nz := no_tally (l := l) (a := a) (fun ha => ne (h.part ha))
    have ea : tally (· = a) u = 100*(n+1) := by
      unfold u tally
      rw [List.map_append,List.sum_append,times]
      unfold tally at nz
      simp [bit] at nz ⊢; omega
    have e (r) : exactTest r k u a = if sz a = r then bit (k ≤ n) else 0 := by
      rw [exactTest,ea]; split
      · unfold bit; split <;> split <;> omega
      · rfl
    unfold u at e eq
    simp only [List.map_cons,List.sum_cons,e,eq,x,y]
    have := sz_pos a
    rcases (show sz a = 1 ∨ sz a = 2 by omega) with he|he <;> simp [he,Vec.put]

theorem Moving.large (h : Moving p v l) :
    tally (fun x => 2 < sz x) l = 0 ∧
    tally (fun x => 1 < sz x) l = 100*units v.x := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | skip _ ih => exact ih
  | @use a p v l n ha h ih =>
    unfold tally at *
    rw [List.map_append,List.sum_append,times,List.map_append,List.sum_append,times]
    have := sz_pos a
    rcases (show sz a = 1 ∨ sz a = 2 by omega) with he|he <;>
      simp [bit,he,Vec.put] at ih ⊢ <;> omega

theorem Moving.gains (h : Moving (pool 2) v l) (small : s.length < 100) (k : Nat) :
    gain 2 k (l++s) = v.high k ∧ gain 1 k (l++s) = v.low k := by
  obtain ⟨x,y⟩ := h.hist pool_distinct k
  obtain ⟨ex,ey⟩ := h.large
  unfold gain bonus more Vec.high Vec.low
  rw [h.reduce small,h.reduce small,x,y,h.round small,h.round small,ex,ey]; omega
end
end Tree3.Measure

import Tree3.Comb
import Tree3.Reorder
namespace Tree3.Comb

open Grid
variable {c : Color} {p : Nat} {l : List RT}

def All (P : RT → Prop) (l : List RT) := ∀ x ∈ l, P x

theorem line_upper (hp : 1 ≤ p) (h : Run sz Emb p l) (hl : All (Line c) l) :
    p+l.length ≤ 2*p := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost1 1) (s := (· ≤ ·)) (line c) hl
    (by intro i; rw [size_line]; exact Nat.le_refl _) (fun _ _ => line_iff.mpr)
  have := upper1 hp ht
  rw [List.length_map]; omega

theorem one_upper (hp : 3 ≤ p) (h : Run sz Emb p l) (hl : All (One c) l) :
    p+l.length ≤ 2^(p-1) := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost2 3) (s := dom2) (one c) hl
    (by intro i; rw [size_one]; exact Nat.le_refl _) (fun _ _ => one_iff.mpr)
  have b := upper2 hp ht
  rw [show p-3+2 = p-1 by omega] at b
  rw [List.length_map]; omega

theorem two_upper (hp : 5 ≤ p) (h : Run sz Emb p l) (hl : All (Two c) l) :
    p+l.length ≤ tower (p-3)+2 := by
  obtain ⟨t,ht,rfl⟩ := h.pull (v := cost 5) (s := Dom) (two c) hl
    (by intro i; rw [size_two]; exact Nat.le_refl _) (fun _ _ => two_iff.mpr)
  have b := upper3 hp ht
  rw [show p-5+2 = p-3 by omega] at b
  rw [List.length_map]; omega

theorem line_lower (c : Color) (hp : 1 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Line c) l ∧ p+l.length = 2*p := by
  obtain ⟨l,hl,eq⟩ := lower1 hp
  refine ⟨l.map (line c),hl.map _ (by intro i _; rw [size_line]; exact Nat.le_refl _)
    (fun _ _ _ _ => line_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem one_lower (c : Color) (hp : 3 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (One c) l ∧ p+l.length = 2^(p-1) := by
  obtain ⟨l,hl,eq⟩ := lower2 hp
  rw [show p-3+2 = p-1 by omega] at eq
  refine ⟨l.map (one c),hl.map _ (by intro i _; rw [size_one]; exact Nat.le_refl _)
    (fun _ _ _ _ => one_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem two_lower (c : Color) (hp : 5 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Two c) l ∧ p+l.length = tower (p-3)+2 := by
  obtain ⟨l,hl,eq⟩ := lower3 hp
  rw [show p-5+2 = p-3 by omega] at eq
  refine ⟨l.map (two c),hl.map _ (by intro i _; rw [size_two]; exact Nat.le_refl _)
    (fun _ _ _ _ => two_iff.mp),?_,by rw [List.length_map]; omega⟩
  intro x hx; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact ⟨i,rfl⟩

theorem Q_lower (c : Color) (hp : 3 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (Q c) l ∧ p+l.length = 2^p := by
  obtain ⟨l,hl,ol,el⟩ := one_lower c hp
  obtain ⟨t,ht,lt,et⟩ := line_lower c (show 1 ≤ p+l.length by omega)
  refine ⟨l++t,hl.append ht ?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨_,rfl⟩ := ol _ hx
    obtain ⟨_,rfl⟩ := lt _ hy
    exact one_line
  · intro x hx
    exact (List.mem_append.mp hx).imp (ol x) (lt x)
  · rw [List.length_append,← Nat.add_assoc,et,el,← Nat.pow_succ',
        show (p-1).succ = p by omega]

/-- Move the one-fork combs occurring after the first chain in front of
that chain. Their longest paths witness the required budget. -/
theorem Q_upper (hp : 3 ≤ p) (h : Run sz Emb p l) (hl : All (Q c) l) :
    p+l.length ≤ 2^p := by
  by_cases ho : All (One c) l
  · exact Nat.le_trans (one_upper hp h ho) (exp_mono (by omega))
  obtain ⟨u,x,t,rfl,ou,i,rfl⟩ := first_other (P := One c) (Q := Line c) hl ho
  obtain ⟨hu,ht,cross⟩ := h.split
  obtain ⟨hi,avoid,_⟩ := ht.uncons
  have small : ∀ a ∈ line c i::t, One c a → sz a ≤ p+u.length := by
    intro a ha oa
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hi
    obtain ⟨q,rfl⟩ := oa
    have lt : ¬i ≤ q.1+q.2+1 := fun he => avoid _ ha (line_one he)
    rw [size_one]; rw [size_line] at hi; omega
  let A := fun y => One c y ∧ y ∈ line c i::t
  have cover (y) (hy : y ∈ line c i::t) : A y ∨ Line c y :=
    (show One c y ∨ Line c y from hl _ (List.mem_append_right u hy)).imp_left (fun h => ⟨h,hy⟩)
  obtain ⟨a,b,e,ha,hb,oa,lb⟩ := ht.partition cover (fun y hy h => small y hy h.1)
  have h' := hu.append ha (fun x hx y hy => cross x hx y (oa y hy).2)
  have b1 := one_upper hp h' (c := c)
    (fun x hx => (List.mem_append.mp hx).elim (ou x) (fun hy => (oa _ hy).1))
  have b2 := line_upper (by omega) hb lb
  rw [List.length_append] at b1
  rw [List.length_append,show p = (p-1).succ by omega,Nat.pow_succ]
  omega

theorem K_lower (c : Color) (hp : 5 ≤ p) :
    ∃ l, Run sz Emb p l ∧ All (K c) l ∧ p+l.length = 2^(tower (p-3)+2) := by
  obtain ⟨l,hl,ol,el⟩ := two_lower c hp
  obtain ⟨t,ht,lt,et⟩ := Q_lower c (show 3 ≤ p+l.length by omega)
  refine ⟨l++t,hl.append ht (fun _ hx _ hy => two_not_Q (ol _ hx) (lt _ hy)),?_,?_⟩
  · intro x hx; exact (List.mem_append.mp hx).imp (ol x) (lt x)
  · rw [List.length_append,← Nat.add_assoc,et,el]

end Tree3.Comb

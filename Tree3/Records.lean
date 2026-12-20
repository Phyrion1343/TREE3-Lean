import Tree3.Prune

namespace Tree3.Records
open Grid
abbrev Class := RT → Prop
def Hits (cs : List Class) (t : RT) := ∃ C ∈ cs, C t
def Chains (cs : List Class) := ∀ C ∈ cs, Chain C

/-- A two-dimensional record splits into at most 2|x| chains upon its
first use at x. This formulation also allows one- and zero-dimensional records. -/
def Plane (P : Class) :=
  ∀ x, P x → ∃ cs, Chains cs ∧ cs.length ≤ 2*sz x ∧
    ∀ y, P y → ¬ Emb x y → Hits cs y
def Planes (ps : List Class) := ∀ P ∈ ps, Plane P

def scale (q b : Nat) := 2*q+4*b+4

variable {p q b : Nat} {cs ps : List Class} {l : List RT}

private theorem next_scale {s j : Nat} (hp : 1 ≤ p) (hs : s ≤ q+2*b*p)
    (hj : j ≤ 2^s*p) :
    scale q b*(j+2) ≤ 2^(scale q b*(p+1)) := by
  let A := scale q b
  have ha : 4 ≤ A := by unfold A scale; omega
  have h1 : j+2 ≤ 4*(2^s*2^p) := by
    have h := Nat.mul_le_mul_left (2^s) (show p+1 ≤ 2^p from Nat.lt_two_pow_self)
    rw [Nat.mul_add,Nat.mul_one] at h
    have := Nat.two_pow_pos s
    omega
  have h2 : 4*A ≤ 2^(A+1) := by
    rw [Nat.pow_succ]
    have := twice_le_exp A; omega
  change A*(j+2) ≤ 2^(A*(p+1))
  apply Nat.le_trans (Nat.mul_le_mul_left _ h1)
  rw [← Nat.mul_assoc,Nat.mul_comm A 4]
  apply Nat.le_trans (Nat.mul_le_mul_right _ h2)
  rw [← Nat.pow_add,← Nat.pow_add]
  apply exp_mono
  have hq : q ≤ q*p := by simpa using Nat.mul_le_mul_left q hp
  rw [Nat.mul_add  A,Nat.mul_one]
  unfold A scale
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 q,Nat.mul_assoc 4 b]
  rw [Nat.mul_assoc 2 b] at hs
  omega

private theorem until_plane (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hl : ∀ y ∈ l, Hits cs y) (hs : cs.length ≤ q+2*b*p) :
    scale q b * (p+l.length+2) ≤ 2^(scale q b*(p+1)) := by
  apply next_scale hp hs
  exact chains_bound run cs hc [] (fun y hy => .inr (hl y hy))

private theorem remove_plane {P : Class} (h : P ∈ ps) :
    ∃ ps' : List Class, ps.length = ps'.length+1 ∧
      ps' ⊆ ps ∧ ∀ y, Hits ps y → P y ∨ Hits ps' y := by
  obtain ⟨a,t,rfl⟩ := List.append_of_mem h
  refine ⟨a++t,by simp [Nat.add_assoc],?_,?_⟩
  · intro C hC
    rcases List.mem_append.mp hC with h|h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · rintro y ⟨C,hC,hy⟩
    simp only [List.mem_append,List.mem_cons] at hC
    rcases hC with h|rfl|h
    · exact .inr ⟨_,List.mem_append_left _ h,hy⟩
    · exact .inl hy
    · exact .inr ⟨_,List.mem_append_right _ h,hy⟩

theorem hits_join {a b : List Class} {x : RT} : Hits (a++b) x ↔ Hits a x ∨ Hits b x := by
  constructor
  · rintro ⟨c,hc,h⟩
    rcases List.mem_append.mp hc with m|m
    · exact .inl ⟨_,m,h⟩
    · exact .inr ⟨_,m,h⟩
  · rintro (⟨_,m,h⟩|⟨_,m,h⟩)
    · exact ⟨_,List.mem_append_left _ m,h⟩
    · exact ⟨_,List.mem_append_right _ m,h⟩

theorem chains_join {a b : List Class} (ha : Chains a) (hb : Chains b) : Chains (a++b) :=
  fun C hC => (List.mem_append.mp hC).elim (ha C) (hb C)

theorem interleave_aux {p : Nat} {l : List RT} {cs ps : List Class} (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hb : Planes ps)
    (hl : ∀ y ∈ l, Hits cs y ∨ Hits ps y)
    {used : Nat} (hs : cs.length ≤ q+2*used*p) (hu : used+ps.length ≤ b) :
    p+l.length ≤ iter (ps.length+1) (scale q b*(p+1)) := by
  have maxc : cs.length ≤ q+2*b*p :=
    Nat.le_trans hs (Nat.add_le_add_left (Nat.mul_le_mul_right p
      (Nat.mul_le_mul_left 2 (by omega))) q)
  by_cases plain : ∀ y ∈ l, Hits cs y
  · have hi := until_plane hp run hc plain maxc
    have h1 : p+l.length ≤ scale q b * (p+l.length+2) := by
      have := Nat.mul_le_mul_right (p+l.length+2) (show 1 ≤ scale q b by unfold scale; omega)
      rw [Nat.one_mul] at this; omega
    rw [iter]
    exact Nat.le_trans (Nat.le_trans h1 hi) (Nat.le_trans (Nat.le_add_right _ _) (iter_lower _ _))
  obtain ⟨u,x,t,rfl,cover,C,hC,px⟩ := first_other (P := Hits cs) (Q := Hits ps) hl plain
  obtain ⟨h1,h2,_⟩ := run.split
  obtain ⟨cx,avoid,tail⟩ := h2.uncons
  obtain ⟨ds,hd,bd,sub⟩ := hb _ hC x px
  obtain ⟨ps',len,hsub,split'⟩ := remove_plane hC
  have cov (y) (hy : y ∈ t) : Hits (cs++ds) y ∨ Hits ps' y := by
    rw [hits_join]
    rcases hl _ (List.mem_append_right _ (List.mem_cons_of_mem x hy)) with hit|hit
    · exact .inl (.inl hit)
    rcases split' _ hit with py|hp'
    · exact .inl (.inr (sub _ py (avoid _ hy)))
    · exact .inr hp'
  have hsize : (cs++ds).length ≤ q+2*(used+1)*(p+u.length+1) := by
    rw [List.length_append,Nat.mul_add 2 used,Nat.add_mul]
    have := Nat.mul_le_mul_left (2*used) (show p ≤ p+u.length+1 by omega)
    omega
  have step := interleave_aux (show 1 ≤ p+u.length+1 by omega) tail (chains_join hc hd)
    (fun C hC => hb C (hsub hC)) cov hsize (by omega : used+1+ps'.length ≤ b)
  rw [len,iter,List.length_append,List.length_cons,
    show p+(u.length+(t.length+1)) = p+u.length+1+t.length by omega]
  exact Nat.le_trans step (iter_mono _ (until_plane hp h1 hc cover maxc))
termination_by ps.length
decreasing_by omega

theorem interleave (hp : 1 ≤ p) (run : Run sz Emb p l)
    (hc : Chains cs) (hb : Planes ps)
    (hl : ∀ y ∈ l, Hits cs y ∨ Hits ps y) :
    p+l.length ≤ iter (ps.length+1) (scale cs.length ps.length*(p+1)) :=
  interleave_aux hp run hc hb hl (used := 0) (by simp) (by simp)

theorem iter_bound {u v m n : Nat} (h : u ≤ v) (hs : m ≤ tower n) :
    iter u m ≤ tower (v+n) := by
  have := iter_mono u hs
  rw [iter_tower] at this
  exact Nat.le_trans this (tower_mono (by omega))

end Tree3.Records

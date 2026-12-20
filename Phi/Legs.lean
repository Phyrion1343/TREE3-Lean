import FGHSeed

/-! A long one-colour prefix with initial size bound four.
See Giroux, arXiv:2601.19658, Theorem 8. We build the rows by induction,
without enumerating an optimal run or using its length as an axiom. -/
namespace Phi.Seed.Legs
open Tree3 Position RT Comb Binary

def shape (a b : Nat) := pair 0 (line 0 a) (line 0 b)
def legs (i a b : Nat) := wrap 0 i (shape a b)
def twice := fork 0 (fork 0 (leaf 0))

variable {a b i j p u v : Nat} {t : RT}

theorem size (i a b) : sz (legs i a b) = i+3+a+b := by
  rw [legs,size_wrap,shape,pair,sz,forestSize,forestSize,forestSize,size_line,size_line]
  omega

theorem pure (i a b) : Pure 0 (legs i a b) :=
  wrap_pure (pure_pair (wrap_pure (pure_leaf _) _) (wrap_pure (pure_leaf _) _)) _

theorem branched (i a b) : Emb (fork 0 (leaf 0)) (legs i a b) :=
  (pair_mono (sub_wrap _ a _) (sub_wrap _ b _)).trans (sub_wrap _ i _)

theorem no_line : ¬ Emb (legs i a b) (line 0 j) :=
  fun h => fork_line ((branched _ _ _).trans h)

theorem split (h : Emb (shape a b) (legs j u v)) : Emb (shape a b) (shape u v) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rcases Emb.node_iff.mp h with ⟨t,m,e⟩|⟨_,f,inj,_⟩
    · rw [List.mem_singleton] at m; subst t; exact ih e
    · exact ((by decide : ¬ 2 ≤ 1) (slot_length f inj)).elim

theorem reflect (ha : a ≤ b) (hu : u ≤ v) (h : Emb (legs i a b) (legs j u v)) :
    i ≤ j ∧ a ≤ u ∧ b ≤ v := by
  induction i generalizing j with
  | zero =>
    refine ⟨Nat.zero_le _,?_⟩
    rcases pair_cases (split h) with e|e|⟨e,f⟩|⟨e,f⟩
    · exact (no_line (i := 0) e).elim
    · exact (no_line (i := 0) e).elim
    · exact ⟨line_iff.mp e,line_iff.mp f⟩
    · exact ⟨Nat.le_trans ha (line_iff.mp f),Nat.le_trans (line_iff.mp f) hu⟩
  | succ i ih =>
    cases j with
    | succ j =>
      obtain ⟨l,r⟩ := ih (j := j) (up_iff.mp h)
      exact ⟨Nat.succ_le_succ l,r⟩
    | zero =>
      have bad (m : ∃ j, Emb (legs i a b) (line 0 j)) : False := by
        obtain ⟨_,e⟩ := m
        exact no_line e
      apply False.elim
      apply bad
      rcases Emb.node_iff.mp h with ⟨t,m,e⟩|⟨_,f,_,e⟩
      · simp at m
        rcases m with rfl|rfl
        · exact ⟨u,(sub_up _ _).trans e⟩
        · exact ⟨v,(sub_up _ _).trans e⟩
      · have z := e 0
        rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) (f 0) with g|g <;> rw [g] at z
        · exact ⟨u,z⟩
        · exact ⟨v,z⟩

theorem no_twice : ¬ Emb twice (legs i a b) := by
  intro h
  rcases pair_cases (fork_wrap (i := i) h) with e|e|e|e
  · exact fork_line e
  · exact fork_line e
  · exact fork_line e.2
  · exact fork_line e.2

theorem no_star (p : Pure 0 t) : ¬ Emb (star 0 3) t := by
  obtain ⟨n,e⟩ := p
  intro r
  have h := r.trans e
  clear e r
  induction n with
  | zero => exact (by decide : ¬ 4 ≤ 1) h.size_le
  | succ n ih =>
    rcases Emb.node_iff.mp h with ⟨x,m,g⟩|⟨_,f,inj,_⟩
    · have y : x = perfect 0 n := by simpa using m
      subst x
      exact ih g
    · exact (by decide : ¬ 3 ≤ 2) (slot_length f inj)

/-- For fixed stem and short arm, shorten the long arm by one each time. -/
theorem row (i a k : Nat) :
    ∃ l, Run sz Emb (i+3+2*a+k) l ∧
      (∀ t ∈ l, ∃ b, a ≤ b ∧ b ≤ a+k ∧ t = legs i a b) ∧ l.length = k+1 := by
  induction k with
  | zero =>
    refine ⟨[legs i a a],.cons (by rw [size]; omega) (by simp) .nil,?_,rfl⟩
    rintro t h
    rw [List.mem_singleton] at h
    exact ⟨a,by omega,by omega,h⟩
  | succ k ih =>
    obtain ⟨l,r,h,e⟩ := ih
    refine ⟨legs i a (a+(k+1))::l,.cons (by rw [size]; omega) ?_ (r.weaken (by omega)),?_,
      by rw [List.length_cons,e]⟩
    · intro t m g
      obtain ⟨b,hb,u,rfl⟩ := h t m
      have := (reflect (by omega) hb g).2.2
      omega
    · intro t m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,by omega,by omega,rfl⟩
      · obtain ⟨b,hb,u,rfl⟩ := h t m
        exact ⟨_,hb,by omega,rfl⟩

/-- A drop of one in the short arm doubles the budget available for
the next row, after subtracting the stem and the two short arms. -/
theorem tier (i a p : Nat) (h : i+3+2*a ≤ p) :
    ∃ l, Run sz Emb p l ∧
      (∀ t ∈ l, ∃ u v, u ≤ a ∧ u ≤ v ∧ t = legs i u v) ∧
      p+l.length+2 = (p-i-2*a)*2^(a+1)+i := by
  have start (u q) (e : i+3+2*u ≤ q) :
      ∃ l, Run sz Emb q l ∧ (∀ t ∈ l, ∃ b, u ≤ b ∧ t = legs i u b) ∧
        l.length+i+2+2*u = q := by
    obtain ⟨l,r,k,f⟩ := row i u (q-(i+3+2*u))
    rw [Nat.add_sub_of_le e] at r
    refine ⟨_,r,?_,by omega⟩
    intro t m
    obtain ⟨b,y,_,rfl⟩ := k t m
    exact ⟨_,y,rfl⟩
  induction a generalizing p with
  | zero =>
    obtain ⟨l,r,k,f⟩ := start 0 p h
    refine ⟨_,r,?_,by simp; omega⟩
    intro t m
    obtain ⟨b,y,rfl⟩ := k t m
    exact ⟨_,_,Nat.le_refl _,y,rfl⟩
  | succ a ih =>
    obtain ⟨l,r,k,f⟩ := start (a+1) p h
    obtain ⟨w,s,u,g⟩ := ih (p+l.length) (by omega)
    refine ⟨_,r.append s ?_,?_,?_⟩
    · intro t m x n e
      obtain ⟨b,y,rfl⟩ := k t m
      obtain ⟨v,z,j,d,rfl⟩ := u x n
      have := (reflect y d e).2.1
      omega
    · intro t m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨b,y,rfl⟩ := k t m
        exact ⟨_,_,Nat.le_refl _,y,rfl⟩
      · obtain ⟨v,z,j,d,rfl⟩ := u t m
        exact ⟨_,_,Nat.le.step j,d,rfl⟩
    · rw [List.length_append,← Nat.add_assoc, g,Nat.pow_succ 2 (a+1),
        ← Nat.mul_assoc,Nat.mul_right_comm (p-i-2*(a+1))]
      rw [show p+l.length-i-2*a = (p-i-2*(a+1))*2 by omega]

def Ends (p n : Nat) := ∃ l, Run sz Emb p l ∧
  (∀ t ∈ l, Line 0 t ∨ ∃ i a b, i < n ∧ a ≤ b ∧ t = legs i a b) ∧
  p+l.length = 844424930131964

theorem extend (i a p q : Nat) (h : i+3+2*a ≤ p)
    (e : q+2 = (p-i-2*a)*2^(a+1)+i) (next : Ends q i) : Ends p (i+1) := by
  obtain ⟨l,r,k,z⟩ := tier i a p h
  have eq : q = p+l.length := by omega
  subst q
  obtain ⟨w,s,m,y⟩ := next
  refine ⟨_,r.append s ?_,?_,by rw [List.length_append,← Nat.add_assoc,y]⟩
  · intro t b x d h
    obtain ⟨v,z,_,u,rfl⟩ := k t b
    rcases m x d with ⟨j,rfl⟩|⟨j,g,f,c,o,rfl⟩
    · exact no_line h
    · exact (Nat.not_le_of_lt c) (reflect u o h).1
  · intro t b
    rcases List.mem_append.mp b with b|b
    · obtain ⟨v,z,_,u,rfl⟩ := k t b
      exact .inr ⟨i,_,_,by omega,u,rfl⟩
    · rcases m t b with e|⟨j,g,f,c,o,rfl⟩
      · exact .inl e
      · exact .inr ⟨j,_,_,by omega,o,rfl⟩

theorem finish : Ends 6 4 := by
  apply extend 3 0 6 7 (by decide) (by decide)
  apply extend 2 1 7 12 (by decide) (by decide)
  apply extend 1 4 12 95 (by decide) (by decide)
  apply extend 0 46 95 422212465065982 (by decide) (by decide)
  obtain ⟨l,h,k,e⟩ := line_lower 0 (p := 422212465065982) (by decide)
  exact ⟨_,h,fun x m => .inl (k x m),e⟩

theorem long_seed : ∃ l, WeakRun 3 l ∧ l.length = 844424930131960 := by
  obtain ⟨l,r,w,h⟩ := finish
  have plain (t) (m : t ∈ twice::l) : Pure 0 t := by
    rcases List.mem_cons.mp m with rfl|k
    · exact pure_pair (pure_leaf _) (pure_pair (pure_leaf _) (pure_leaf _))
    rcases w t k with ⟨_,rfl⟩|⟨_,_,_,_,_,rfl⟩
    · exact wrap_pure (pure_leaf _) _
    · exact pure _ _ _
  refine ⟨star 0 3::twice::l,⟨.cons (by decide) (fun t m => no_star (plain t m))
    (.cons (by decide) ?_ r),?_⟩,by simp only [List.length_cons]; omega⟩
  · intro t m
    rcases w t m with ⟨_,rfl⟩|⟨_,_,_,_,_,rfl⟩
    · exact fork_line
    · exact no_twice
  · intro t m
    rcases List.mem_cons.mp m with rfl|b
    · exact ⟨star_absent (by decide) _,star_absent (by decide) _⟩
    · exact ⟨(plain _ b).absent (by decide),(plain _ b).absent (by decide)⟩

end Phi.Seed.Legs

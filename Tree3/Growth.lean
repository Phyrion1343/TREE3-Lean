import Tree3.Sparse

namespace Tree3
open Grid Comb

/-- A two-parameter extraction at t. The last clause permits compression
of small embedded trees, without requiring a large instance to fit t. -/
structure Family (i : Nat) (D : RT → Prop) (t : RT) (f : Pair → RT) : Prop where
  outside : ∀ p, D (f p)
  size : ∀ p, sz (f p) ≤ 10000*(p.1+p.2+4)
  desc : ∀ p q, (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 < p.2)) → ¬ Emb (f p) (f q)
  back : ∀ p z, sz z ≤ i → Emb z (f p) → Emb z t

namespace Family
variable {i p n : Nat} {D : RT → Prop} {t : RT} {f : Pair → RT}

private theorem block (h : Family i D t f) (x m : Nat) (hp : 100000 ≤ p)
    (hx : 100000*(x+m) ≤ p) :
    ∃ l, Run sz Emb p l ∧ l.length = m*(p/100000+1) ∧
      ∀ y ∈ l, ∃ j k, x ≤ j ∧ j < x+m ∧ y = f (j,k) := by
  induction m with
  | zero => exact ⟨[],.nil,by simp⟩
  | succ m ih =>
    obtain ⟨b,hb,eb,mb⟩ := ih (by omega)
    have hc (k) (hk : k ≤ p/100000) : sz (f (x+m,k)) ≤ p := by
      have := h.size (x+m,k)
      simp only at this
      omega
    obtain ⟨l,hl,el,ml⟩ := descent (r := Emb) (w := sz) _ (fun k => f (x+m,k)) hc
      (fun j k lt _ => h.desc _ _ (.inr ⟨rfl,lt⟩))
    refine ⟨l++b,hl.append (hb.weaken (by omega)) ?_,?_,?_⟩
    · intro a ha y hy
      obtain ⟨j,_,rfl⟩ := ml _ ha
      obtain ⟨k,s,_,lt,rfl⟩ := mb _ hy
      exact h.desc _ _ (.inl lt)
    · rw [List.length_append,eb,el,Nat.succ_mul,Nat.add_comm]
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨k,_,rfl⟩ := ml _ hy
        exact ⟨x+m,k,by omega,by omega,rfl⟩
      · obtain ⟨j,k,lo,hi,e⟩ := mb _ hy
        exact ⟨j,k,lo,by omega,e⟩

/-- Each block of 100000 rows at least doubles the available budget. -/
theorem grow (h : Family i D t f) (hp : 100000 ≤ p) (hn : 10000000000*n ≤ p) :
    ∃ l, Run sz Emb p l ∧ p+l.length ≥ p*2^n ∧
      ∀ y ∈ l, ∃ j k, j < 100000*n ∧ y = f (j,k) := by
  induction n generalizing p with
  | zero => exact ⟨[],.nil,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb,eb,mb⟩ := h.block (100000*n) 100000 hp (by rw [← Nat.mul_succ,← Nat.mul_assoc]; exact hn)
    have double : 2*p ≤ p+b.length := by omega
    obtain ⟨l,hl,el,ml⟩ := ih (p := p+b.length) (by omega) (by omega)
    refine ⟨b++l,hb.append hl ?_,?_,?_⟩
    · intro a ha y hy
      obtain ⟨j,k,lo,_,rfl⟩ := mb _ ha
      obtain ⟨j',k',hi,rfl⟩ := ml _ hy
      exact h.desc _ _ (.inl (Nat.lt_of_lt_of_le hi lo))
    · rw [List.length_append,← Nat.add_assoc,Nat.pow_succ',← Nat.mul_assoc,Nat.mul_comm p 2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ double) el
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨j,k,_,hi,e⟩ := mb _ hy
        exact ⟨j,k,by omega,e⟩
      · obtain ⟨j,k,hi,e⟩ := ml _ hy
        exact ⟨j,k,by omega,e⟩

theorem safe {u : List RT} (h : Family i D t f) (hu : Run sz Emb 1 u)
    (hi : i = 1+u.length) (safe : ∀ a ∈ u, ¬ Emb a t) :
    ∀ a ∈ u, ∀ z, ¬ Emb a (f z) := by
  intro a ha z he
  apply safe a ha
  apply h.back z _ _ he
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
  have := (Run.iff_indices.mp hu).1 _ hj
  omega

theorem force_height {N : Nat} {c : Color} {u : List RT}
    (h : Family i (Outside c) t f) (hn : IsTREE3 N) (hu : Run sz Emb 1 u)
    (ou : All (Outside c) u) (hi : i = 1+u.length) (safe : ∀ a ∈ u, ¬ Emb a t)
    (hp : 100000 ≤ i) (hl : 10000000000*n ≤ i) :
    tower (2^n) < N+1 := by
  obtain ⟨l,run,gain,mem⟩ := h.grow hp hl
  have both : Run sz Emb 1 (u++l) := by
    rw [hi] at run
    apply hu.append run
    intro x hx y hy
    obtain ⟨j,k,_,rfl⟩ := mem _ hy
    exact h.safe hu hi safe x hx _
  have outside : All (Outside c) (u++l) := by
    intro y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact ou _ hy
    · obtain ⟨j,k,_,rfl⟩ := mem _ hy; exact h.outside _
  have h' : 2^n ≤ 1+(u++l).length-3 := by
    have := Nat.mul_le_mul_right (2^n) (show 4 ≤ i by omega)
    have := Nat.two_pow_pos n
    rw [List.length_append]; omega
  obtain ⟨v,hv,av,ev⟩ := two_lower c (show 5 ≤ 1+(u++l).length by rw [List.length_append]; omega)
  have b := hn.compete both outside _ hv (fun y hy => .inl (av _ hy))
  rw [ev] at b
  have := tower_mono h'
  omega
end Family
end Tree3

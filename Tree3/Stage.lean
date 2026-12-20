import Tree3.Three

namespace Tree3
open Records Grid Comb

/-- Exterior items have at most two free coordinates. In the absence of
two-parameter extraction the same items need only one free coordinate. -/
def ExteriorRecords (c : Color) (d i : Nat) (l : List RT) : Prop :=
  (∃ ps, Planes ps ∧ ps.length ≤ cap d i ∧ ∀ t ∈ l, K c t ∨ Hits ps t) ∧
  ((∃ cs, Chains cs ∧ cs.length ≤ cap d i ∧
    ∀ t ∈ l, K c t ∨ (Outside c t ∧ Hits cs t)) ∨
   (∃ t ∈ l, ∃ f, Family i (Outside c) t f))

/-- The combinatorial input before the two global estimates in §5. -/
def Stage (N : Nat) : Prop :=
  ∃ (c : Color) (s d : Nat) (u : List RT) (x : RT) (l : List RT),
    let i := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ All (Outside c) u ∧ K c x ∧
    10^16 ≤ s ∧ s ≤ i ∧ FreeThree N c s ∧ 54 ≤ d ∧ d ≤ 2^(10000*s*s) ∧
    ExteriorRecords c d i l

namespace Records
theorem crude {c : Color} {x : RT} {l : List RT} {d i m : Nat}
    (h : Run sz Emb i (x::l)) (hx : K c x) (data : ExteriorRecords c d i l)
    (hi : i ≤ 2^m) (hd : d ≤ m) (hm : 54 ≤ m) :
    i+1+l.length ≤ tower (height m) := by
  obtain ⟨ext,he,len,cover⟩ := data.1
  obtain ⟨cost,no,tail⟩ := h.uncons
  obtain ⟨inside,ht,lt,sub⟩ := K_planes hx
  let ps := ext++inside
  have valid : Planes ps := fun _ h => (List.mem_append.mp h).elim (he _) (ht _)
  have cover' (y) (hy : y ∈ l) : Hits [] y ∨ Hits ps y := by
    right; apply hits_join.mpr
    exact (cover _ hy).symm.imp_right fun ky => sub y ky (no _ hy)
  have ub := interleave (by omega) tail (by simp [Chains]) valid cover'
  have lim := cap_bound hm hd hi
  have size : ps.length ≤ 2^(2*m*m)+i+1 := by unfold ps; rw [List.length_append]; omega
  have bound := scale_bound (q := 0) hm hi (Nat.zero_le _) size
  have lt' := iter_bound (Nat.le_refl (ps.length+1)) (Nat.le_of_lt
    (tower_gt (scale 0 ps.length*(i+2))))
  exact Nat.le_trans (Nat.le_trans ub lt') (tower_mono bound)
end Records

theorem sparse_of_stage {N : Nat} (hn : IsTREE3 N) (h : Stage N) : Sparse N := by
  obtain ⟨c,s,d,u,x,l,run,eq,ou,kx,hs,si,free,hd,bound,recs⟩ := h
  let i := 1+u.length
  obtain ⟨ru,tail,cross⟩ := run.split
  have len : i+1+l.length = N+1 := by
    rw [List.length_append,List.length_cons] at eq
    unfold i; omega
  have upper (m : Nat) (hm : d ≤ m) (hi : i ≤ 2^m) : N+1 ≤ tower (height m) := by
    rw [← len]
    exact crude tail kx recs hi hm (by omega)
  have large : 2^d < i := by
    apply Nat.lt_of_not_ge
    intro hi
    have lb := start_lower hn free (by omega)
    have hb := tower_strict (large_start hs bound)
    exact Nat.not_le_of_gt (Nat.lt_trans hb lb) (upper d (Nat.le_refl _) hi)
  obtain ⟨m,dm,im,room,space⟩ := choose_m hd large
  rcases recs.2 with ⟨cs,hc,lc,cover⟩|⟨t,ht,f,hf⟩
  · have le := Nat.le_trans lc (cap_bound (by omega) dm im)
    have h' := scale_bound (b := i+1) (by omega) im le (by omega)
    have cost : scale cs.length (i+1)*(i+2) ≤ tower (i-12) :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) h') space
    exact ⟨c,u,x,l,cs,run,eq,ou,kx,by omega,hc,cost,cover⟩
  · have improve := hf.force_height hn ru ou rfl
      (fun _ ha => cross _ ha t (List.mem_cons_of_mem x ht)) (by omega) room
    exact False.elim (Nat.not_le_of_gt improve (upper m dm im))

theorem shape_of_stage {N : Nat} (hn : IsTREE3 N) (h : Stage N) :
    ∃ m, 110 ≤ m ∧ N+1 = 4*tower m :=
  shape_of_frontier hn (frontier_of_sparse hn (sparse_of_stage hn h))

theorem digits_of_stage (h : Stage TREE3) : TREE3 % (10^100) = C :=
  digits_of_sparse (sparse_of_stage tree3_spec h)

end Tree3

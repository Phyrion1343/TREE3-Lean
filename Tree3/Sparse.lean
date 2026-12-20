import Tree3.Records

namespace Tree3
open Comb Grid Records
namespace Records

theorem Q_plane (c : Color) : Plane (Q c) := by
  intro x hx
  obtain ⟨p,he,len⟩ := Q_extend hx
  refine ⟨lines c p,lines_chain _ _,?_,fun _ hy no =>
    lines_cover hy (fun k => no (he.trans k))⟩
  simp only [lines,List.length_cons,List.length_append,List.length_map,List.length_range]
  have := sz_pos x; omega

def slice (c : Color) (u : Cut) (x : RT) :=
  ∃ z, x = two c z ∧ z u.1 = u.2

theorem slice_plane (c : Color) (u : Cut) : Plane (slice c u) := by
  rintro _ ⟨z,rfl,hz⟩
  let o : Pt := fun _ => 0
  let rs := faceRays o z u.1
  refine ⟨rs.map (slot c),?_,?_,?_⟩
  · intro S hS; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hS; exact slot_chain _ _
  · rw [List.length_map,show rs = faceRays o z u.1 by rfl,faceRays,List.length_map,
      cut_length (show Dom o z from fun _ => Nat.zero_le _),size_two]
    omega
  · rintro _ ⟨y,rfl,hy⟩ no
    have hf : face u.1 z y := ⟨hy.trans hz.symm,fun d => no (two_iff.mpr d)⟩
    obtain ⟨r,hr,hity⟩ := face_hits (show Dom o y from fun _ => Nat.zero_le _) hf
    exact ⟨slot c r,List.mem_map.mpr ⟨_,hr,rfl⟩,y,rfl,hity⟩

theorem K_extend {c : Color} {x : RT} (hx : K c x) :
    ∃ z, Emb x (two c z) ∧ vol z ≤ sz x := by
  rcases hx with ⟨z,rfl⟩|h
  · exact ⟨z,.refl _,by rw [size_two]; omega⟩
  · obtain ⟨p,he,le⟩ := Q_extend h
    exact ⟨pt p.1 (p.2,0),he.trans (one_two (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),le⟩

theorem K_planes {c : Color} {x : RT} (hx : K c x) :
    ∃ ps, Planes ps ∧ ps.length ≤ sz x+1 ∧ ∀ y, K c y → ¬ Emb x y → Hits ps y := by
  obtain ⟨z,he,le⟩ := K_extend hx
  let o : Pt := fun _ => 0
  refine ⟨Q c :: (cuts o z).map (slice c),?_,?_,?_⟩
  · intro P h
    rcases List.mem_cons.mp h with rfl|h
    · exact Q_plane _
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; exact slice_plane _ _
  · rw [List.length_cons,List.length_map,cut_length (show Dom o z from fun _ => Nat.zero_le _)]
    omega
  · intro y hy no
    rcases hy with ⟨w,rfl⟩|q
    · have bad : ¬ Dom z w := fun h => no (he.trans (two_iff.mpr h))
      obtain ⟨i,hi⟩ := Classical.not_forall.mp bad
      have mem := cut_mem (a := o) (b := z) i (w i) (Nat.zero_le _) (by omega)
      exact ⟨slice c (i,w i),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,mem,rfl⟩),w,rfl,rfl⟩
    · exact ⟨Q c,List.mem_cons_self,q⟩

theorem mixed_bound {c : Color} {x : RT} {l : List RT} {cs : List Class} {i : Nat}
    (h : Run sz Emb i (x::l)) (hx : K c x) (hc : Chains cs)
    (cover : ∀ y ∈ l, K c y ∨ Hits cs y)
    (big : 2^32 ≤ i) (small : scale cs.length (i+1)*(i+2) ≤ tower (i-12)) :
    i+1+l.length ≤ tower (2*i-9) := by
  obtain ⟨cx,no,tail⟩ := h.uncons
  obtain ⟨ps,hp,len,planes⟩ := K_planes hx
  have cov (y) (hy : y ∈ l) : Hits cs y ∨ Hits ps y :=
    (cover y hy).symm.imp_right fun h => planes _ h (no _ hy)
  have sc : scale cs.length ps.length*(i+1+1) ≤ tower (i-12) := by
    apply Nat.le_trans _ small
    exact Nat.mul_le_mul_right _ (by unfold scale; omega)
  have b := interleave (by omega) tail hc hp cov
  have le := iter_bound (Nat.le_refl (ps.length+1)) sc
  exact Nat.le_trans (Nat.le_trans b le) (tower_mono (by omega))

end Records

/-- Sufficient data at the first visit to the comb class. The chain cover
only concerns exterior items strictly after this visit. -/
def Sparse (N : Nat) : Prop :=
  ∃ (c : Color) (u : List RT) (x : RT) (l : List RT) (cs : List Class),
    let i := 1+u.length
    Run sz Emb 1 (u++x::l) ∧ (u++x::l).length = N ∧ All (Outside c) u ∧ K c x ∧
    2^32 ≤ i ∧ Chains cs ∧ scale cs.length (i+1)*(i+2) ≤ tower (i-12) ∧
    ∀ y ∈ l, K c y ∨ (Outside c y ∧ Hits cs y)

theorem frontier_of_sparse {N : Nat} (hn : IsTREE3 N) (hs : Sparse N) : Frontier N := by
  obtain ⟨c,u,x,l,cs,h,eq,ou,kx,big,hc,small,cover⟩ := hs
  obtain ⟨ru,tail,cross⟩ := h.split
  have upper := mixed_bound tail kx hc
    (fun _ hy => (cover _ hy).imp_right And.right) big small
  refine ⟨c,u,x::l,h,eq,big,ou,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact .inl kx
  rcases cover _ hy with h|⟨ho,_⟩
  · exact .inl h
  refine .inr ⟨ho,Nat.le_of_not_gt fun lt => ?_⟩
  have b := outside_gain hn ru ou rfl (by omega) ho lt
    (fun _ hx => cross _ hx _ (List.mem_cons_of_mem x hy))
  rw [List.length_append,List.length_cons] at eq
  omega

theorem digits_of_sparse (hs : Sparse TREE3) : TREE3 % (10^100) = C :=
  digits_of_frontier (frontier_of_sparse tree3_spec hs)

end Tree3

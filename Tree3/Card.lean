import Tree3.Ancestor
namespace Tree3.V
open RT

def vertices (t : RT) : List (V t) :=
  root t :: (List.finRange (kids t).length).flatMap (fun i =>
    (vertices (below (t := t) i)).map (go (t := t) i))
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

private theorem forest_slots (l : List RT) :
    ((List.finRange l.length).map (fun i => sz (l.get i))).sum = forestSize l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [show List.finRange (x::l).length = 0 :: (List.finRange l.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,forestSize]
    exact congrArg (sz x + ·) ih

theorem size_vertices (t : RT) : (vertices t).length = sz t := by
  have sub (r : List (Dir t)) :
      (r.flatMap (fun i => (vertices (below (t := t) i)).map (go (t := t) i))).length =
      (r.map (fun i => sz (below (t := t) i))).sum := by
    induction r with
    | nil => rfl
    | cons i r ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.map_cons,List.sum_cons,
        size_vertices (below (t := t) i)]
  rw [vertices,List.length_cons,sub]
  have e := forest_slots (kids t)
  change ((List.finRange (kids t).length).map (fun i => sz ((kids t).get i))).sum + 1 = sz t
  rw [e]; cases t; rfl
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

theorem mem_vertices {t : RT} (x : V t) : x ∈ vertices t := by
  induction x with
  | root => rw [vertices]; exact List.mem_cons_self
  | go i x ih =>
    rw [vertices]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨_,ih,rfl⟩⟩)

theorem nodup_vertices (t : RT) : (vertices t).Nodup := by
  have sub (r : List (Dir t)) (hr : r.Nodup) :
      (r.flatMap (fun i => (vertices (below (t := t) i)).map (go (t := t) i))).Nodup := by
    induction r with
    | nil => exact .nil
    | cons i r ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp hr
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih nd,?_⟩
      · rw [List.Nodup,List.pairwise_map]
        exact (nodup_vertices (below (t := t) i)).imp
          (fun no eq => no (go_inj eq))
      · intro x hx y hy eq
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj,hb⟩ := List.mem_flatMap.mp hy
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hb
        exact ne ((go.inj eq).1.symm ▸ hj)
  rw [vertices,List.nodup_cons]
  refine ⟨?_,sub _ (List.nodup_finRange _)⟩
  intro h
  obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hm; contradiction
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

theorem bijective_of_size {s t : RT} (e : Emb s t) (eq : sz s = sz t) :
    ∃ f : V s → V t, Preserves f ∧ Function.Surjective f := by
  obtain ⟨f,hf⟩ := of_emb e
  refine ⟨f,hf,?_⟩
  intro y
  have nd : ((vertices s).map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact (nodup_vertices s).imp (fun ne h => ne (hf.inj h))
  apply Classical.byContradiction
  intro no
  have ne : y ∉ (vertices s).map f := by
    intro h; obtain ⟨x,_,ex⟩ := List.mem_map.mp h; exact no ⟨_,ex⟩
  have len := (List.nodup_cons.mpr ⟨ne,nd⟩).length_le_of_subset
    (l₂ := vertices t) (fun _ _ => mem_vertices _)
  rw [List.length_cons,List.length_map,size_vertices,size_vertices,eq] at len; omega

end Tree3.V

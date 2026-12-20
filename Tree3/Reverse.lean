import Tree3.Size

namespace Tree3

private theorem all_used {α : Type} {l : List RT} {t : List α} {g : α → RT}
    (f : Fin l.length → α) (inj : Function.Injective f) (mem : ∀ i, f i ∈ t)
    (le : ∀ i, sz (l.get i) ≤ sz (g (f i)))
    (eq : (t.map (fun a => sz (g a))).sum ≤ forestSize l) :
    ∀ a ∈ t, ∃ i, f i = a ∧ sz (l.get i) = sz (g a) := by
  induction l generalizing t with
  | nil =>
    intro a ha
    obtain ⟨b,c,rfl⟩ := List.append_of_mem ha
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at eq
    have := sz_pos (g a); omega
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem 0)
    have hm (i : Fin l.length) : f i.succ ∈ a++b := by
      have ne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (inj h)
      simpa [ne] using mem i.succ
    have first : sz x ≤ sz (g (f 0)) := le 0
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at eq
    have bound : ((a++b).map (fun i => sz (g i))).sum ≤ forestSize l := by
      rw [List.map_append,List.sum_append]; omega
    have sub := ih (fun i => f i.succ) (fun _ _ h => Fin.succ_inj.mp (inj h)) hm
      (fun i => le i.succ) bound
    intro y hy
    by_cases ey : y = f 0
    · subst y
      have aux {u : List RT} {s : List α} (k : Fin u.length → α)
          (hk : Function.Injective k) (hs : ∀ i, k i ∈ s)
          (hl : ∀ i, sz (u.get i) ≤ sz (g (k i))) :
          forestSize u ≤ (s.map (fun a => sz (g a))).sum := by
        induction u generalizing s with
        | nil => exact Nat.zero_le _
        | cons w u ih' =>
          obtain ⟨m,n,rfl⟩ := List.append_of_mem (hs 0)
          have hs' (i : Fin u.length) : k i.succ ∈ m++n := by
            have ne : k i.succ ≠ k 0 := fun he => Fin.succ_ne_zero i (hk he)
            simpa [ne] using hs i.succ
          have sub' := ih' (fun i => k i.succ) (fun _ _ h => Fin.succ_inj.mp (hk h))
            hs' (fun i => hl i.succ)
          have h0 : sz w ≤ sz (g (k 0)) := hl 0
          simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,forestSize] at sub' ⊢
          omega
      have tiny := aux (u := l) (fun i => f i.succ)
        (fun _ _ h => Fin.succ_inj.mp (inj h)) hm (fun i => le i.succ)
      rw [List.map_append,List.sum_append] at tiny
      exact ⟨0,rfl,show sz x = sz (g (f 0)) by omega⟩
    · obtain ⟨i,hi,he⟩ := sub y (by simpa [ey] using hy)
      exact ⟨i.succ,hi,he⟩

theorem Emb.reverse_equal {a b : RT} (h : Emb a b) (eq : sz a = sz b) : Emb b a := by
  induction h with
  | down hy he _ =>
    have := he.size_le; have := child_lt hy; omega
  | @root c l m f inj sub ih =>
    rw [sz,sz] at eq
    have es : ((List.finRange m.length).map (fun i => sz (m.get i))).sum = forestSize m := by
      clear eq f inj sub ih
      induction m with
      | nil => rfl
      | cons t m e =>
        rw [show List.finRange (t::m).length = 0 :: (List.finRange m.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,forestSize]
        exact congrArg (sz t + ·) e
    have used := all_used (g := m.get) f inj (fun i => List.mem_finRange _)
      (fun i => (sub i).size_le) (by omega)
    obtain ⟨g,hg⟩ := Classical.skolem.mp (fun i => used i (List.mem_finRange _))
    refine .root g (fun i j e => (hg i).1.symm.trans ((congrArg f e).trans (hg j).1)) ?_
    intro i
    have he := (hg i).2
    have h := ih (g i) (by rw [(hg i).1]; exact he)
    rw [(hg i).1] at h
    exact h
end Tree3

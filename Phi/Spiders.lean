import Phi.WeakUpper

/-! Project the last long-wait cases to a one-colour run with budget four. -/
namespace Phi.Pack
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark

variable {c : Color} {P : RT → Prop} {l m k : List RT} {x y : RT} {i p : Nat}

theorem mono (h : All (Mono c) l) : Mono c (node c l) := by
  rintro ⟨d,b⟩ e
  rcases Emb.node_iff.mp e with ⟨u,m,f⟩|⟨e,_⟩
  · exact h u m _ f
  · exact e

theorem path (c : Color) (i) : Mono c (line c i) := by
  induction i with
  | zero => exact mono (by simp [All])
  | succ i ih => exact mono (l := [line c i]) (by simpa [All] using ih)

private theorem into_path (h : Emb (node c l) (line c i)) : Matches Emb l [line c i] := by
  induction i with
  | zero =>
    rcases Emb.node_iff.mp h with ⟨_,m,_⟩|⟨_,e⟩
    · cases m
    · exact e.whole (Matches.nil _)
  | succ i ih =>
    have up : Matches Emb [line c i] [line c (i+1)] := .cons (sub_up _ _) (.nil _)
    rcases Emb.node_iff.mp h with ⟨t,m,e⟩|⟨_,e⟩
    · rw [List.mem_singleton] at m; subst t
      exact (ih e).whole up
    · exact e.whole up

private theorem match_arms (h : Emb (node c l) (node c m)) (g : All (Line c) m) :
    Matches Emb l m := by
  rcases Emb.node_iff.mp h with ⟨t,u,e⟩|⟨_,e⟩
  · obtain ⟨i,rfl⟩ := g _ u
    obtain ⟨w,j⟩ := pop u
    exact (into_path e).whole ((Matches.cons (.refl _) (.nil w)).whole (perm_matches j.symm))
  · exact e

private def arm (c : Color) (t : RT) := line c (sz t-2)
private def spider (c : Color) (l : List RT) := node c (l.map (arm c))

private theorem cost (h : All (fun t => 1 < sz t) l) :
    sz (spider c l) + l.length = forestSize l + 1 := by
  unfold spider
  rw [sz]
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨a,b⟩ := all_cons h
    have := ih b
    rw [List.map_cons,forestSize,forestSize,arm,size_line,List.length_cons]
    omega

private theorem split (p : All P l) (q : All (Mono c) l) :
    ∃ n u, l.Perm (List.replicate n (leaf c) ++ u) ∧ All P u ∧ All (fun t => 1 < sz t) u := by
  induction l with
  | nil => exact ⟨0,[],List.Perm.refl _,p,by simp [All]⟩
  | cons t l ih =>
    obtain ⟨n,u,d,a,b⟩ := ih (all_cons p).2 (all_cons q).2
    by_cases e : 1 < sz t
    · refine ⟨n,t::u,(d.cons _).trans ?_,?_,?_⟩
      · exact List.perm_middle.symm
      · simpa [All] using And.intro (all_cons p).1 a
      · simpa [All] using And.intro e b
    · rw [small_mono (all_cons q).1 (by omega)]
      exact ⟨n+1,u,by rw [List.replicate_succ]; exact d.cons _,a,b⟩

def Code (c : Color) (l : List RT) (t : RT) := ∃ n u,
  l.Perm (List.replicate n (leaf c) ++ u) ∧ All (fun t => 1 < sz t) u ∧ t = spider c u

theorem encode (q : All (Mono c) l) : ∃ t, Code c l t ∧ Mono c t ∧
    sz t + l.length = forestSize l + 1 := by
  obtain ⟨n,u,e,_,g⟩ := split q q
  refine ⟨_,⟨_,_,e,g,rfl⟩,mono ?_,?_⟩
  · intro x m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact path _ _
  · have s : forestSize (List.replicate n (leaf c)) = n := by
      clear e
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ,forestSize,show sz (leaf c) = 1 by rfl]
        omega
    rw [perm_forest e,e.length_eq,List.length_append,List.length_replicate,s]
    have := cost (c := c) g; omega

theorem reflect (p : Chain P) (a : All P l) (b : All P m) (q : All (Mono c) m)
    (len : l.length ≤ m.length) (j : Code c l x) (k : Code c m y)
    (h : Emb x y) : Matches Emb l m := by
  obtain ⟨n,u,d,r,rfl⟩ := j
  obtain ⟨s,v,f,t,rfl⟩ := k
  have g : All (Line c) (v.map (arm c)) := by
    intro x z
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp z
    exact ⟨_,rfl⟩
  have z : Matches Emb u v := by
    apply map_back (match_arms h g)
    intro x ex y ey w
    apply p _ (a _ (d.symm.subset (List.mem_append_right _ ex)))
      _ (b _ (f.symm.subset (List.mem_append_right _ ey)))
    have := line_iff.mp w
    have := r _ ex; have := t _ ey; omega
  have w (b : List RT) : Matches Emb u (b++v) := by
    induction b with
    | nil => exact z
    | cons _ _ ih => exact .skip _ ih
  have b := (w _).whole (perm_matches f.symm)
  apply (perm_matches d).whole
  rw [d.length_eq,List.length_append,List.length_replicate] at len
  clear d
  induction n with
  | zero => exact b
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    apply spare_slot q (by rw [List.length_append,List.length_replicate]; omega)
    exact ih (by omega)

theorem project (R : RT → RT → Prop) (r : Run sz Emb (p+8) k)
    (exist : ∀ t ∈ k, ∃ x, R t x ∧ Mono c x ∧ sz x+8 ≤ sz t)
    (back : ∀ t ∈ k, ∀ u ∈ k, ∀ x y, R t x → R u y → Emb x y → Emb t u) :
    ∃ w, Run sz Emb p w ∧ All (Mono c) w ∧ w.length = k.length ∧
      ∀ x ∈ w, ∃ t ∈ k, R t x := by
  induction k generalizing p with
  | nil => exact ⟨[],.nil,by simp [All],rfl,by simp⟩
  | cons t k ih =>
    obtain ⟨x,j,a,s⟩ := exist _ List.mem_cons_self
    obtain ⟨b,no,tail⟩ := r.uncons
    obtain ⟨w,g,h,v,d⟩ := ih (p := p+1) tail
      (fun u m => exist u (List.mem_cons_of_mem _ m))
      (fun u m y n => back u (List.mem_cons_of_mem _ m) y (List.mem_cons_of_mem _ n))
    refine ⟨x::w,.cons (by omega) ?_ g,?_,by simp [v],?_⟩
    · intro y m e
      obtain ⟨u,k',i⟩ := d y m
      exact no _ k' (back _ List.mem_cons_self _ (List.mem_cons_of_mem _ k') _ _ j i e)
    · simpa [All] using And.intro a h
    · intro y m
      rcases List.mem_cons.mp m with rfl|b
      · exact ⟨_,List.mem_cons_self,j⟩
      · obtain ⟨u,k',e⟩ := d y b
        exact ⟨_,List.mem_cons_of_mem _ k',e⟩

end Phi.Pack

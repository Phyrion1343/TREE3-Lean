import Phi.Start
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {a b c u v t : RT} {l k : List RT} {n : Nat}

theorem i_o : flag I O = 0 := miss (absent_leaf (by decide))
theorem i_p : flag I P = 0 := miss (absent_up (by decide) (absent_leaf (by decide)))
theorem p_o : flag P O = 0 := miss (fun e => (by decide : ¬ 2 ≤ 1) e.size_le)
theorem t2 (u a b) : tally u [a,b] ≤ 2 := by
  rw [cons,cons,empty]; have := one u a; have := one u b; omega

def Gate (t : RT) := ∃ l, t = R l ∧ Valid l ∧ tally I l ≤ 1 ∧
  l.length ≤ 3 ∧ (3 ≤ l.length → tally I l = 0 ∧ tally P l ≤ 1)

theorem no7 (h : Valid k) (u : tally I k ≤ 1) : ¬ Emb (R [I,I]) (R k) := by
  intro e
  have v := tally_le h e I
  rw [cons,cons,empty,tick (Emb.refl _)] at v; omega
theorem no8 (h : Valid k) (u : 3 ≤ k.length → tally I k = 0) :
    ¬ Emb (R [I,O,O]) (R k) := by
  intro e
  have v := tally_le h e I
  rw [cons,tick (Emb.refl _),u (degree h e)] at v; omega
theorem no9 (h : Valid k) (u : k.length ≤ 3) : ¬ Emb (R [O,O,O,O]) (R k) :=
  fun e => (by decide : ¬ 4 ≤ 3) (Nat.le_trans (degree h e) u)
theorem no10 (h : Valid k) (u : 3 ≤ k.length → tally P k ≤ 1) :
    ¬ Emb (R [P,P,O]) (R k) := by
  intro e
  have v := tally_le h e P
  have := u (degree h e)
  rw [cons,cons,tick (Emb.refl _)] at v; omega

def middle := [up 0 (R []),R [I,I],R [I,O,O],R [O,O,O,O],R [P,P,O]]
def pre := first ++ middle

theorem val7 : Valid [I,I] := by simpa [Valid,All] using v_I
theorem val8 : Valid [I,O,O] := by
  unfold Valid
  intro t m
  simp at m
  rcases m with rfl|rfl
  · exact v_I
  · exact v_O
theorem val9 : Valid [O,O,O,O] := by simpa [Valid,All] using v_O
theorem val10 : Valid [P,P,O] := by
  unfold Valid
  intro t m
  simp at m
  rcases m with rfl|rfl
  · exact v_P
  · exact v_O

theorem mid_run : Run sz Emb 6 middle := by
  refine .cons (by decide) ?_ (.cons (by decide) ?_ (.cons (by decide) ?_
    (.cons (by decide) ?_ (.cons (by decide) (by simp) .nil))))
  · intro t m
    simp at m
    rcases m with rfl|rfl|rfl|rfl
    · exact no_6 val7
    · exact no_6 val8
    · exact no_6 val9
    · exact no_6 val10
  · intro t m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact no7 val8 (by simp [cons,empty,i_o,tick (Emb.refl _)])
    · exact no7 val9 (by simp [cons,empty,i_o])
    · exact no7 val10 (by simp [cons,empty,i_p,i_o])
  · intro t m
    simp at m
    rcases m with rfl|rfl
    · exact no8 val9 (by simp [cons,empty,i_o])
    · exact no8 val10 (by simp [cons,empty,i_p,i_o])
  · intro t m
    obtain rfl := List.mem_singleton.mp m
    exact no9 val10 (Nat.le_refl _)

theorem mid_props : All (fun t => Clean t ∧ Eligible t) middle := by
  intro t m
  simp [middle] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · have h : Valid [] := by simp [Valid,All]
    have u := clean_node (l := [R []]) (by simp [All,h.clean])
    exact ⟨u,eligible u.2 (mark_one.trans ((below List.mem_cons_self).trans (sub_up _ _)))⟩
  · exact ⟨val7.clean,val7.ok⟩
  · exact ⟨val8.clean,val8.ok⟩
  · exact ⟨val9.clean,val9.ok⟩
  · exact ⟨val10.clean,val10.ok⟩

theorem start (r : Run sz Emb 11 l) (v : All Gate l) :
    Run sz Emb 2 (pre++l) ∧ All Eligible (pre++l) := by
  have rp : Run sz Emb 2 pre := first_run.append mid_run
    (fun _ m _ n => (mid_props _ n).1.1 _ m)
  refine ⟨rp.append r ?_,?_⟩
  · intro x m t n
    obtain ⟨k,rfl,h,i,d,p⟩ := v t n
    rcases List.mem_append.mp m with m|m
    · exact h.clean.1 _ m
    simp [middle] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact no_6 h
    · exact no7 h i
    · exact no8 h (fun u => (p u).1)
    · exact no9 h d
    · exact no10 h (fun u => (p u).2)
  · intro t m
    simp only [pre,List.mem_append] at m
    rcases m with (m|m)|m
    · exact first_ok _ m
    · exact (mid_props _ m).2
    · obtain ⟨k,rfl,h,_⟩ := v t m
      exact h.ok

def single (t : RT) := R [O,O,t]
def double (t : RT) := R [mark,t]

theorem single_valid (h : Absent 1 t) (v : Absent 2 t) : Valid [O,O,t] := by
  intro x m
  simp at m
  rcases m with rfl|rfl
  · exact v_O
  · exact plain h v
theorem double_valid (h : Absent 1 t) (v : Absent 2 t) : Valid [mark,t] := by
  intro x m
  simp at m
  rcases m with rfl|rfl
  · exact v_mark
  · exact plain h v
theorem single_gate (h : Absent 1 t) (v : Absent 2 t) : Gate (single t) := by
  refine ⟨_,rfl,single_valid h v,?_⟩
  simp [cons,empty,i_o,p_o,miss (u := I) h,one]
theorem double_gate (h : Absent 1 t) (v : Absent 2 t) : Gate (double t) := by
  refine ⟨_,rfl,double_valid h v,?_⟩
  simp [cons,empty,miss (u := I) h,one]

theorem final_gate {ss : List Code} {u a : T}
    (h : Bounds u a ss) (e : Emitted ss t) :
    Gate t ∧ (∀ x, ¬ Emb (single x) t) ∧ (∀ x, ¬ Emb (double x) t) := by
  obtain ⟨s,m,y,hy,rfl⟩ := e
  obtain ⟨i,j,hi,hj,eo,ei,_⟩ := h s m
  have cu : Clean s.outer := eo.symm ▸ clean_C hi.nf hi.base
  have ca : Clean s.inner := ei.symm ▸ clean_C hj.nf hj.lt
  have cy := clean_plain (t := y) (plain_fig (by decide) hy) (plain_fig (by decide) hy)
  have cb : Clean (box s.inner y) := clean_node (by simp [All,ca,cy])
  have ct : Clean (tagged (box s.inner y)) :=
    clean_node (by simp [All,cb,show Clean (leaf 1) from v_I.1])
  have sv := safe_tagged s.safe hy
  have su := safe_of_plain s.plain
  have k : Valid [s.outer,tagged (box s.inner y)] := by
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨cu,.inr su⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨ct,.inr sv⟩
  refine ⟨⟨_,rfl,k,?_,by simp,by simp⟩,?_,?_⟩
  · rw [cons,cons,miss (u := I) s.plain,empty]; simpa using one I (tagged (box s.inner y))
  · intro x p
    exact (by decide : ¬ 3 ≤ 2) (degree k (l := [O,O,x]) p)
  · intro x p
    have r := tally_le (l := [mark,x]) k p mark
    rw [cons,tick (Emb.refl _),cons (a := s.outer),cons (a := tagged _),
      miss su,miss sv,empty] at r
    omega

theorem run1 {w} (h : WeakRun 3 w) : Run sz Emb 11 (w.map single) := by
  refine h.1.map_offset (e := 7) single (by decide) ?_ ?_
  · intro x _
    simp [single,R,sz,forestSize,show sz mark = 4 by rfl,show sz O = 1 by rfl]
    omega
  · intro x _ y m e
    exact cancel (k := [O,O]) (single_valid (h.2 y m).1 (h.2 y m).2) e

theorem run2 {w} (g : WeakRun (l.length+1) w) : Run sz Emb (11+(l.map single).length)
    (w.map double) := by
  refine g.1.map_offset (e := 9) double (by simp; omega) ?_ ?_
  · intro x _
    simp [double,R,sz,forestSize,show sz mark = 4 by rfl]
    omega
  · intro x _ y m e
    exact cancel (k := [mark]) (double_valid (g.2 y m).1 (g.2 y m).2) e

theorem lower : f Λ 3 < TREE3 := by
  obtain ⟨l,w,h,hl,g,_,v⟩ := explicit_seed
  rw [← hl] at v
  let prelude := l.map single ++ w.map double
  have p : Run sz Emb 11 prelude := by
    refine (run1 h).append (run2 g) ?_
    intro a ha b hb e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp hb
    exact (by decide : ¬ 3 ≤ 2) (degree (l := [O,O,x]) (double_valid (g.2 y m).1 (g.2 y m).2) e)
  have budget : 2^100000 ≤ 11+prelude.length := by
    have le := Nat.le_trans (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 100000 ≤ l.length by omega)) (Nat.le_trans (Records.tower_exp l.length) v)
    simp only [prelude,List.length_append,List.length_map]
    omega
  obtain ⟨ss,z,tr,bounds,lt⟩ := computation budget
  obtain ⟨r,hr,er,ez⟩ := expand_trace tr
  have pp : Run sz Emb 11 (prelude++r) := by
    refine p.append hr ?_
    intro a ha b hb
    have u := (final_gate bounds (er _ hb)).2
    rcases List.mem_append.mp ha with m|m
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact u.1 x
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact u.2 x
  have gate : All Gate (prelude++r) := by
    intro t m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        exact single_gate (h.2 _ hx).1 (h.2 _ hx).2
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        exact double_gate (g.2 _ hx).1 (g.2 _ hx).2
    · exact (final_gate bounds (er _ m)).1
  have a := start pp gate
  have s := H_bound (b := []) ⟨a.1,a.2,by simp [All,Free]⟩
  rw [List.length_append,List.length_append,show pre.length = 9 by rfl] at s
  rw [Λ_eq,exact_value]
  have := tower_gt (H [] 2)
  omega

end Phi.Seed

import Phi.Ladder

/-! A prefix with two markers at position nine. It leaves the three
plain child slots free for the successive monochromatic computations. -/
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {t u : RT} {l k : List RT} {i n x : Nat}

def launchpad := [up 0 (R []),R [I,I],R [I,O,O],R [mark],R [O,O,O,O,O],R [P,P,O,O]]
def starter := first ++ launchpad
def fourSlot (t : RT) := R [O,O,O,t]
def Clear (t : RT) := ∃ l, t = R l ∧ Valid l ∧ tally I l ≤ 1 ∧
    (3 ≤ l.length → tally I l = 0) ∧ tally mark l = 0 ∧
    l.length ≤ 4 ∧ (4 ≤ l.length → tally P l ≤ 1)

theorem i_line (j) : flag I (line 0 j) = 0 := miss (pale_line j).1
theorem mark_line (j) : flag mark (line 0 j) = 0 := miss (safe_of_plain (pale_line j).1)

theorem Zone.clear (p : Zone i t) : Clear t := by
  rcases p with ⟨m,rfl,v,d,q,s⟩|⟨j,_,y,b,rfl⟩
  · exact ⟨_,rfl,v,q,by omega,s,by omega,by omega⟩
  · refine ⟨_,rfl,rung_valid j b,?_⟩
    simp [cons,empty,i_line,mark_line,miss (u := I) b.1,miss (safe_of_plain b.1)]

theorem val_four (p : Pale t) : Valid [O,O,O,t] := by
  have h := plain p.1 p.2
  simp [Valid,All,v_O,h]
theorem four_clear (p : Pale t) : Clear (fourSlot t) := by
  refine ⟨_,rfl,val_four p,?_⟩
  have m : flag mark O = 0 := mark_line 0
  simp [cons,empty,i_o,p_o,m,miss (u := I) p.1,miss (safe_of_plain p.1),one]

theorem val_m : Valid [mark] := by simpa [Valid,All] using v_mark
theorem val_five : Valid [O,O,O,O,O] := by simpa [Valid,All] using v_O
theorem val_pair : Valid [P,P,O,O] := by simp [Valid,All,v_O,v_P]

theorem no_m (h : Valid k) (z : tally mark k = 0) : ¬ Emb (R [mark]) (R k) := by
  intro p
  have e := tally_le h p mark
  rw [cons,tick (Emb.refl _),empty,z] at e; omega

theorem launch_run : Run sz Emb 6 launchpad := by
  have o : flag mark O = 0 := mark_line 0
  have p : flag mark P = 0 := mark_line 1
  refine .cons (by decide) ?_ (.cons (by decide) ?_ (.cons (by decide) ?_
    (.cons (by decide) ?_ (.cons (by decide) ?_ (.cons (by decide) (by simp) .nil)))))
  · intro t m
    simp at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    · exact no_6 val7
    · exact no_6 val8
    · exact no_6 val_m
    · exact no_6 val_five
    · exact no_6 val_pair
  · intro t m
    simp at m
    rcases m with rfl|rfl|rfl|rfl
    · exact no7 val8 (by simp [cons,empty,i_o,tick (Emb.refl _)])
    · exact no7 val_m (by simp [cons,empty,one])
    · exact no7 val_five (by simp [cons,empty,i_o])
    · exact no7 val_pair (by simp [cons,empty,i_o,i_p])
  · intro t m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact no8 val_m (by simp)
    · exact no8 val_five (by simp [cons,empty,i_o])
    · exact no8 val_pair (by simp [cons,empty,i_o,i_p])
  · intro t m
    simp at m
    rcases m with rfl|rfl
    · exact no_m val_five (by simp [cons,empty,o])
    · exact no_m val_pair (by simp [cons,empty,o,p])
  · intro t m e
    obtain rfl := List.mem_singleton.mp m
    exact (by decide : ¬ 5 ≤ 4) (degree val_pair e)

theorem launch_props : All (fun t => Clean t ∧ Eligible t) launchpad := by
  intro t m
  simp [launchpad] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · have h : Valid [] := by simp [Valid,All]
    have u := clean_node (l := [R []]) (by simp [All,h.clean])
    exact ⟨u,eligible u.2 (mark_one.trans ((below List.mem_cons_self).trans (sub_up _ _)))⟩
  · exact ⟨val7.clean,val7.ok⟩
  · exact ⟨val8.clean,val8.ok⟩
  · exact ⟨val_m.clean,val_m.ok⟩
  · exact ⟨val_five.clean,val_five.ok⟩
  · exact ⟨val_pair.clean,val_pair.ok⟩

theorem start_clear (r : Run sz Emb 12 l) (v : All Clear l) :
    Run sz Emb 2 (starter++l) ∧ All Eligible (starter++l) := by
  have rp : Run sz Emb 2 starter := first_run.append launch_run
    (fun _ m _ n => (launch_props _ n).1.1 _ m)
  refine ⟨rp.append r ?_,?_⟩
  · intro x m t n
    obtain ⟨k,rfl,h,u,f,g,d,p⟩ := v t n
    rcases List.mem_append.mp m with m|m
    · exact h.clean.1 _ m
    simp [launchpad] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl
    · exact no_6 h
    · exact no7 h u
    · exact no8 h f
    · exact no_m h g
    · exact fun e => (by decide : ¬ 5 ≤ 4) (Nat.le_trans (degree h e) d)
    · intro e
      have b := tally_le h e P
      have := p (degree h e)
      rw [cons,cons,tick (Emb.refl _)] at b
      omega
  · intro t m
    simp only [starter,List.mem_append] at m
    rcases m with (m|m)|m
    · exact first_ok _ m
    · exact (launch_props _ m).2
    · obtain ⟨k,rfl,h,_⟩ := v t m
      exact h.ok

theorem lower_steps (limit : n ≤ 500) (bound : x ≤ iter (F V) n 3) :
    target x < TREE3 := by
  obtain ⟨w,hw,e⟩ := first_weak
  have one : Run sz Emb 12 (w.map fourSlot) := by
    apply hw.1.map_offset (e := 8) _ (by decide)
    · intro t _
      simp only [fourSlot,R,sz,forestSize,show sz mark = 4 by rfl,show sz O = 1 by rfl]
      omega
    · intro t _ u m a
      exact cancel (k := [O,O,O]) (val_four (hw.2 _ m)) a
  have size : (w.map fourSlot).length = 262140 := by rw [List.length_map,e]
  obtain ⟨l,r,v,g⟩ := climb (q := 12+(w.map fourSlot).length) n limit (by omega) (by omega) bound
  have run := one.append r (by
    intro t m u k h
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    rcases v _ k with ⟨f,rfl,p,d,_⟩|⟨j,_,z,b,rfl⟩
    · have w := degree (l := [O,O,O,y]) p h
      rw [d] at w
      exact (by decide : ¬ 4 ≤ 2) w
    · exact (by decide : ¬ 4 ≤ 3) (degree (l := [O,O,O,y]) (rung_valid _ b) h))
  have a := start_clear run (by
    intro t m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨y,u,rfl⟩ := List.mem_map.mp p
      exact four_clear (hw.2 y u)
    · exact (v _ p).clear)
  have s := H_bound (b := []) ⟨a.1,a.2,by simp [All,Free]⟩
  rw [List.length_append,List.length_append,show starter.length = 10 by rfl] at s
  rw [exact_value]
  have := tower_gt (H [] 2)
  omega

theorem lower_next : target (F (next V) 3) < TREE3 := by
  have eq : F (next V) 3 = iter (F V) 4 3 := hier_succ _ _ (.high 0) _
  rw [eq]
  exact lower_steps (n := 4) (by decide) (Nat.le_refl _)

end Phi.Seed

import FGHFrames

/-! Explicit weak-tree witnesses for the two starting budgets. -/
namespace Tree3.Position
open RT Comb Binary

def WeakRun (n : Nat) (l : List RT) :=
  Run sz Emb (n+1) l ∧ All (fun t => Absent 1 t ∧ Absent 2 t) l

def arms := pair 0 (line 0 1) (line 0 1)

theorem first_weak : ∃ l, WeakRun 3 l ∧ l.length = 262140 := by
  obtain ⟨w,hw,kw,ew⟩ := K_lower 0 (p := 6) (by decide)
  have noA : ¬ Fig 0 2 arms := by intro h; cases h
  have noD : ¬ Fig 0 2 (star 0 3) := by intro h; cases h
  have d : ¬ Emb (star 0 3) arms := by
    intro h
    rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨_,f,hf,_⟩
    · have ht' : t = line 0 1 := by simpa using ht
      rw [ht'] at e
      exact (by decide : ¬ (4 ≤ 2)) e.size_le
    · exact (by decide : ¬ (3 ≤ 2)) (slot_length f hf)
  refine ⟨star 0 3 :: arms :: w,⟨.cons (by decide) ?_ (.cons (by decide) ?_ hw),?_⟩,?_⟩
  · intro t ht e
    rcases List.mem_cons.mp ht with rfl|ht
    · exact d e
    · exact noD ((K_fig (kw t ht)).down e)
  · intro t ht e
    exact noA ((K_fig (kw t ht)).down e)
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨star_absent (by decide) _,star_absent (by decide) _⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · have aux {i : Color} (ne : i ≠ 0) : Absent i (line 0 1) :=
        absent_up ne (absent_leaf ne)
      exact ⟨absent_pair (by decide) (aux (by decide)) (aux (by decide)),
        absent_pair (by decide) (aux (by decide)) (aux (by decide))⟩
    exact ⟨plain_fig (by decide) (kw t ht),plain_fig (by decide) (kw t ht)⟩
  · change 6 + w.length = 262144 at ew
    simp only [List.length_cons]
    omega

/-- This statement constructs the two required finite lists. It does not
compute or refer to the optimum of the weak tree function. -/
theorem explicit_seed :
    ∃ l w, WeakRun 3 l ∧ l.length = 262140 ∧ WeakRun (l.length+1) w ∧
      w.length + l.length + 2 = 4 * tower l.length ∧
      tower 262140 ≤ w.length + 2 := by
  obtain ⟨l,hl,el⟩ := first_weak
  obtain ⟨w,hw,kw,ew⟩ := K_lower 0 (p := l.length + 2) (by omega)
  have eq : w.length+l.length+2 = 4*tower l.length := by
    rw [Nat.pow_add] at ew
    have h : 2^tower (l.length+2-3) = tower l.length := by
      rw [← tower.eq_2,show (l.length+2-3).succ=l.length by omega]
    rw [h] at ew
    omega
  refine ⟨l,w,hl,el,⟨hw,?_⟩,eq,?_⟩
  · intro t ht
    exact ⟨plain_fig (by decide) (kw t ht),plain_fig (by decide) (kw t ht)⟩
  · rw [← el]
    have := tower_gt l.length
    omega

end Tree3.Position

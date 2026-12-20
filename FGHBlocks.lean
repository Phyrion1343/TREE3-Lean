import FGHFrames

/-! A finite sequence of pairs of ordinal codes with controlled sizes can be
expanded into a legal TREE sequence. No ordinal notation is assumed here. -/
namespace Tree3.Position
open RT Comb Binary Exact

structure Code where
  outer : RT
  inner : RT
  plain : Absent 1 outer
  outer2 : Absent 2 outer
  safe : ¬ Emb mark inner
  inner2 : Absent 2 inner

def Code.cost (s : Code) := 8 + sz s.outer + 2 * sz s.inner
def Code.emit (s : Code) := game s.outer s.inner
def Before (s t : Code) := ¬ (Emb s.outer t.outer ∧ Emb s.inner t.inner)
def Emitted (ss : List Code) (v : RT) :=
  ∃ s ∈ ss, ∃ x, K 0 x ∧ v = s.emit x

/-- Each entry gets a block of two-fork combs at the residual budget p.
The next budget is determined by the exact length identity in K_lower. -/
inductive Trace : Nat → List Code → Nat → Prop where
  | nil (q) : Trace q [] q
  | step {q p z s ss} (cost : q = p + Code.cost s) (room : 5 ≤ p)
      (dec : ∀ t ∈ ss, Before s t)
      (rest : Trace (2^(tower (p-3)+2) + s.cost) ss z) :
      Trace q (s::ss) z

theorem emitted_eligible {ss : List Code} {v : RT} (h : Emitted ss v) : Eligible v := by
  obtain ⟨s,_,x,hx,rfl⟩ := h
  exact game_eligible s.outer2 s.inner2 hx

theorem expand_trace {q z : Nat} {ss : List Code} (h : Trace q ss z) :
    ∃ l, Run sz Emb q l ∧ All (Emitted ss) l ∧ q+l.length = z := by
  induction h with
  | nil => exact ⟨[],.nil,by simp [All],rfl⟩
  | @step q p z s ss cost room dec _ ih =>
    obtain ⟨l,run,good,finish⟩ := ih
    obtain ⟨w,hw,kw,ew⟩ := K_lower 0 room
    have first : Run sz Emb q (w.map s.emit) :=
      hw.map_offset (e := s.cost) s.emit (by omega)
        (fun x _ => Nat.le_of_eq (game_size s.outer s.inner x))
        (fun _ _ _ hy e => (game_reflect s.plain s.safe (kw _ hy) e).2.2 rfl)
    have eq : q+(w.map s.emit).length = 2^(tower (p-3)+2) + s.cost := by
      rw [List.length_map]
      omega
    refine ⟨w.map s.emit ++ l,first.append (eq.symm ▸ run) ?_,?_,?_⟩
    · intro a ha b hb e
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨t,ht,y,ky,rfl⟩ := good b hb
      have g := game_reflect t.plain t.safe ky e
      exact dec t ht ⟨g.1,g.2.1⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha|ha
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
        exact ⟨s,List.mem_cons_self,x,kw x hx,rfl⟩
      · obtain ⟨t,ht,y,ky,rfl⟩ := good a ha
        exact ⟨t,List.mem_cons_of_mem _ ht,y,ky,rfl⟩
    · rw [List.length_append,← Nat.add_assoc,eq,finish]

/-- Given a compatible prefix (the initial singleton of colour 2 is omitted),
the final budget minus two is a lower bound on the *tower height*. -/
theorem height_of_trace {pre : List RT} {ss : List Code} {z : Nat}
    (run : Run sz Emb 2 pre) (ok : All Eligible pre)
    (h : Trace (2+pre.length) ss z)
    (cross : ∀ t ∈ pre, ∀ v, Emitted ss v → ¬ Emb t v) :
    z ≤ H [] 2 + 2 := by
  obtain ⟨l,rl,gl,ez⟩ := expand_trace h
  have ha : Accept [] 2 (pre ++ l) := by
    refine ⟨run.append rl (fun t ht v hv => cross t ht v (gl v hv)),?_,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv|hv
      · exact ok v hv
      · exact emitted_eligible (gl v hv)
    · simp [All,Free]
  have := H_bound ha
  rw [List.length_append] at this
  omega

/-- The two weak-tree budgets, the extra double marker, and the two stars.
Here l = tree(3), l' = tree(l+1), n = l'+2. -/
theorem initial_budgets (l l' : Nat) :
    11 = 7 + (3 + 1) ∧
    11 + l = 9 + ((l+1) + 1) ∧
    12 + l + l' = (5 + ((l'+2)+2+1)) + ((l+1)+1) ∧
    12 + l + 2*l' = (5 + ((l'+2)+1+1) + 2) + (l+l'+1) := by
  omega

end Tree3.Position

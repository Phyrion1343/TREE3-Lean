import Phi.Seed

/-! Simulate the lower block by a run of single-colour trees. The
outer component in the two-register simulation is constantly zero. -/
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark

def Pale (t : RT) := Absent 1 t ∧ Absent 2 t
def PlainRun (q : Nat) (l : List RT) := Run sz Emb q l ∧ All Pale l

variable {x q z p : Nat} {a : T} {ss : List Code} {t : RT}

theorem box_plain (h : Pale t) {y} (g : K 0 y) : Pale (box t y) := by
  constructor
  · exact absent_node (by decide) (by simp [All,h.1,plain_fig (by decide : (1:Color) ≠ 0) g])
  · exact absent_node (by decide) (by simp [All,h.2,plain_fig (by decide : (2:Color) ≠ 0) g])

def Flat (s : Code) := s.outer = C Z ∧ Pale s.inner

theorem flat (h : Bounds Z a ss) (e : a < V) : ∀ s ∈ ss, Flat s := by
  intro s m
  obtain ⟨i,j,hi,hj,u,v,r,b⟩ := h _ m
  have k := eq_of_le r hi.nf.zle
  have w := safe hj.nf hj.lt
  exact ⟨by rw [u,k],by rw [v]; exact ⟨w.1 (le_lt (b k) e),w.2.1⟩⟩

theorem plain_trace (tr : Trace q ss z) (f : ∀ s ∈ ss, Flat s) :
    ∃ l, PlainRun q l ∧ q+l.length = z ∧
      ∀ t ∈ l, ∃ s ∈ ss, ∃ y, K 0 y ∧ t = box s.inner y := by
  induction tr with
  | nil => exact ⟨[],⟨.nil,by simp [All]⟩,rfl,by simp⟩
  | @step q p z s ss cost room dec _ ih =>
    have a := f s List.mem_cons_self
    obtain ⟨l,⟨run,plain⟩,finish,kind⟩ := ih (fun _ m => f _ (List.mem_cons_of_mem _ m))
    obtain ⟨w,hw,kw,ew⟩ := K_lower 0 room
    have first : Run sz Emb q (w.map (box s.inner)) := by
      apply hw.map_offset (e := s.cost) _ (by omega)
      · intro y _
        simp [box,sz,forestSize,Code.cost]; omega
      · intro x _ y m e
        exact (box_reflect (kw _ m) e).2 rfl
    have eq : q+(w.map (box s.inner)).length = 2^(tower (p-3)+2) + s.cost := by
      rw [List.length_map]; omega
    refine ⟨_ ++ l,⟨first.append (eq.symm ▸ run) ?_,?_⟩,?_,?_⟩
    · intro x m t n e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨b,mb,y,ky,rfl⟩ := kind _ n
      have u := (f b (List.mem_cons_of_mem _ mb)).1
      exact dec b mb ⟨by rw [a.1,u]; exact Emb.refl _,(box_reflect ky e).1⟩
    · intro x m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
        exact box_plain a.2 (kw _ k)
      · exact plain _ m
    · rw [List.length_append,← Nat.add_assoc,eq,finish]
    · intro x m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
        exact ⟨_,List.mem_cons_self,y,kw _ k,rfl⟩
      · obtain ⟨b,mb,h⟩ := kind _ m
        exact ⟨_,List.mem_cons_of_mem _ mb,h⟩

theorem plain_boxes (h : budget (60+4*x) ≤ q) :
    ∃ l, PlainRun q l ∧ F V x < q+l.length ∧ ∀ t ∈ l, ¬ Fig 0 2 t := by
  obtain ⟨n,lt,w⟩ := fs_spec false (NF.high 0) (lim_S 0) x
  have u : Small 0 (fs false V x) := ⟨n,lt⟩
  have ev := evaluateF (show Small 3 _ from ⟨u.nf,u.base⟩) (Small.zero 0) (Small.zero 3) x
  rw [u.pow.nf.Zadd] at ev
  have cost : budget (cap Z (pow (fs false V x)) x) ≤ q := by
    apply Nat.le_trans _ h
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold cap V
    rw [wt_Z,wt_pow]
    rw [wt_S] at w
    omega
  obtain ⟨s,z,tr,b,big⟩ := ev _ (stop _ _ _) q cost
  obtain ⟨l,r,e,g⟩ := plain_trace tr (flat b u.pow.lt)
  refine ⟨l,r,by rw [e,F,hier_lim _ _ (.high 0) (lim_S 0)]; exact big,?_⟩
  intro t m
  obtain ⟨_,_,_,_,rfl⟩ := g _ m
  exact (show ∀ a b, ¬ Fig 0 2 (box a b) from by intro a b p; cases p) _ _

theorem plain_V (h : budget (60+4*x) ≤ q) :
    ∃ l, PlainRun q l ∧ F V x < q+l.length := by
  obtain ⟨l,r,e,_⟩ := plain_boxes h
  exact ⟨l,r,e⟩

theorem final_run (h : budget (60+4*x) ≤ q) :
    ∃ ss z, Trace q ss z ∧ Bounds (pow (diag x)) Z ss ∧ target x < z := by
  have u : Small 0 (diag x) := ⟨diagNF _,diag_hi _ _⟩
  have p := evaluateG u (Small.zero 0) x
  rw [u.pow.nf.Zadd,← target_eq] at p
  apply p _ (stop _ _ _) q
  apply Nat.le_trans _ h
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  unfold cap
  rw [wt_pow,wt_diag,wt_Z]
  omega

end Phi.Seed

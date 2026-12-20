import ExactTower

/-! A computable recursion for the tower height. Bounds are generated from
the current budget alone. The termination proof uses Kruskal, not TREE3. -/
namespace Tree3.Exact
open RT Comb Grid

def maps (m : Nat) : (n : Nat) → List (Fin n → Fin m)
  | 0 => [Fin.elim0]
  | n+1 => (List.finRange m).flatMap fun x =>
      (maps m n).map fun f => Fin.cases (motive := fun _ => Fin m) x f

theorem maps_complete {n m : Nat} (f : Fin n → Fin m) : f ∈ maps m n := by
  induction n with
  | zero =>
    rw [maps,List.mem_singleton]
    exact funext fun x => Fin.elim0 x
  | succ n ih =>
    rw [maps]
    refine List.mem_flatMap.mpr ⟨f 0,List.mem_finRange _,List.mem_map.mpr
      ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

/-- Finite comparison test, with no assumed order on child slots. -/
def embeds (s t : RT) : Bool :=
  ((List.finRange (kids t).length).any fun j => embeds s ((kids t).get j)) ||
    (decide (color s = color t) &&
    ((maps (kids t).length (kids s).length).any fun f =>
      decide (∀ i j, f i = f j → i = j) &&
      (List.finRange (kids s).length).all fun i =>
        embeds ((kids s).get i) ((kids t).get (f i))))
termination_by sz t
decreasing_by all_goals exact child_lt (List.get_mem _ _)

theorem embeds_ok (s t : RT) : embeds s t = true ↔ Emb s t := by
  cases s with
  | node a l =>
    cases t with
    | node b m =>
      have recOK (x : RT) (i : Fin m.length) :
          embeds x (m.get i) = true ↔ Emb x (m.get i) := embeds_ok x (m.get i)
      rw [embeds,Emb.node_iff]
      simp only [kids,color,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
        List.all_eq_true,List.mem_finRange,maps_complete,true_and,true_implies,
        recOK]
      apply or_congr
      · constructor
        · rintro ⟨i,h⟩
          exact ⟨_,List.get_mem m i,h⟩
        · rintro ⟨y,hy,e⟩
          obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
          exact ⟨i,e⟩
      · exact and_congr decide_eq_true_iff ⟨fun ⟨f,i,h⟩ => ⟨f,fun {_ _} e => of_decide_eq_true i _ _ e,h⟩,
          fun ⟨f,i,h⟩ => ⟨f,decide_eq_true (fun _ _ e => i e),h⟩⟩
termination_by sz t
decreasing_by exact child_lt (List.get_mem _ _)

/-- A single finite test for forbidden combs, allowing arbitrary child order. -/
def capTree (t : RT) := two 0 (fun _ => sz t)

theorem cap_iff (t : RT) : Emb t (capTree t) ↔ Fig 0 2 t := by
  constructor
  · exact fun e => (K_fig (c := 0) (a := capTree t) (.inl ⟨_, rfl⟩)).down e
  · intro h
    obtain ⟨x,hx,e,back⟩ := h.normalize (by decide)
    obtain ⟨p,k,le⟩ := Records.K_extend (c := 0) (x := x) hx
    refine (e.trans k).trans (two_iff.mpr ?_)
    intro i
    have s := back.size_le
    unfold vol at le
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
    rcases cases3 with rfl|rfl|rfl <;> change p _ ≤ sz t <;> omega

def Free (b : List RT) (t : RT) := ∀ x ∈ b, ¬ Emb x t

def moves (b : List RT) (k : Nat) :=
  (pool k).filter fun t => decide (sz t ≤ k) && !embeds (leaf 2) t &&
    !embeds t (capTree t) && b.all fun x => !embeds x t

theorem moves_ok {b : List RT} {k : Nat} {t : RT} :
    t ∈ moves b k ↔ sz t ≤ k ∧ Eligible t ∧ Free b t := by
  simp only [moves,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',List.all_eq_true,Bool.eq_false_iff,Ne,embeds_ok,cap_iff,Eligible,Free]
  exact ⟨fun ⟨_,⟨⟨a,h⟩,i⟩,j⟩ => ⟨a,⟨h,i⟩,j⟩,
    fun ⟨a,⟨h,i⟩,j⟩ => ⟨mem_pool a,⟨⟨a,h⟩,i⟩,j⟩⟩


def Step (child parent : List RT) := ∃ t, child = t :: parent ∧ Free parent t

/-- A descending chain of states would supply an infinite bad sequence. -/
theorem step_wf : WellFounded Step := by
  classical
  constructor
  intro b
  apply Classical.byContradiction
  intro bad
  let S := {q : List RT // ¬ Acc Step q}
  have advance (q : S) : ∃ r : S, Step r.val q.val := by
    apply Classical.byContradiction
    intro h
    apply q.property
    constructor
    intro r g
    exact Classical.byContradiction fun no => h ⟨⟨r,no⟩,g⟩
  obtain ⟨next,hn⟩ := Classical.skolem.mp advance
  let v : Nat → S := Nat.rec ⟨b,bad⟩ (fun _ s => next s)
  have h (n : Nat) : Step (v (n+1)).val (v n).val := hn (v n)
  obtain ⟨x,hx⟩ := Classical.skolem.mp h
  have old (i j : Nat) (lt : i < j) : x i ∈ (v j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [(hx j).1]
      by_cases e : i = j
      · subst i; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by omega))
  exact kruskal x ⟨fun _ => trivial,fun i j e => (hx j).2 _ (old i j e)⟩

local instance : WellFoundedRelation (List RT) := ⟨Step,step_wf⟩

theorem step_of_mem {t : RT} {b : List RT} {k : Nat} (m : t ∈ moves b k) :
    Step (t::b) b := ⟨t,rfl,(moves_ok.mp m).2.2⟩

def peak (l : List Nat) : Nat := (0 :: l).max (by simp)

/-- Only finite maxima and recursive calls, with no oracle or length bound. -/
def H (b : List RT) (k : Nat) : Nat :=
  peak ((moves b k).attach.map (fun x => H (x.val::b) (k+1)+1))
termination_by b
decreasing_by exact step_of_mem x.property


def Accept (b : List RT) (k : Nat) (l : List RT) :=
  Run sz Emb k l ∧ All Eligible l ∧ All (Free b) l

theorem H_step {t : RT} {b : List RT} {k : Nat} (ht : t ∈ moves b k) :
    H (t::b) (k+1)+1 ≤ H b k := by
  rw [H.eq_1 b k,peak]
  apply List.le_max_of_mem
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨t,ht⟩,List.mem_attach _ _,rfl⟩)

theorem H_cases (b k) : H b k = 0 ∨
    ∃ t ∈ moves b k, H b k = H (t::b) (k+1)+1 := by
  have mem : H b k ∈ 0 :: (moves b k).attach.map (fun x => H (x.val::b) (k+1)+1) := by
    rw [H.eq_1 b k,peak]
    exact List.max_mem _
  rcases List.mem_cons.mp mem with z|h
  · exact .inl z
  · obtain ⟨t,_,e⟩ := List.mem_map.mp h
    exact .inr ⟨t.val,t.property,e.symm⟩

theorem H_realized (b : List RT) (k : Nat) :
    ∃ l, Accept b k l ∧ l.length = H b k := by
  induction b using step_wf.induction generalizing k with
  | h b ih =>
    rcases H_cases b k with z|⟨x,hx,eq⟩
    · exact ⟨[],⟨.nil,by simp [All],by simp [All]⟩,z.symm⟩
    obtain ⟨szx,ex,fr⟩ := moves_ok.mp hx
    obtain ⟨l,⟨r,ok,free⟩,le⟩ := ih _ (step_of_mem hx) (k+1)
    refine ⟨x::l,⟨.cons szx (fun y hy => free y hy x List.mem_cons_self) r,?_,?_⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact ex
      · exact ok _ h
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|h
      · exact fr
      · exact fun a ha => free _ h a (List.mem_cons_of_mem _ ha)
    · rw [List.length_cons,le,eq]

theorem H_bound {l b : List RT} {k : Nat} (h : Accept b k l) : l.length ≤ H b k := by
  induction l generalizing b k with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    obtain ⟨run,ok,fr⟩ := h
    obtain ⟨st,cross,r⟩ := run.uncons
    have ht : t ∈ moves b k := moves_ok.mpr
      ⟨st,ok t List.mem_cons_self,fr t List.mem_cons_self⟩
    have good : Accept (t::b) (k+1) l := by
      refine ⟨r,fun x hx => ok _ (List.mem_cons_of_mem _ hx),?_⟩
      intro x hx z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact cross x hx
      · exact fr x (List.mem_cons_of_mem _ hx) _ mem
    exact Nat.le_trans (Nat.succ_le_succ (ih good)) (H_step ht)

theorem H_longest : Longest (H [] 2) := by
  obtain ⟨l,⟨r,e,_⟩,hl⟩ := H_realized [] 2
  refine ⟨⟨l,r,e,hl⟩,?_⟩
  rintro n ⟨u,ru,eu,rfl⟩
  exact H_bound ⟨ru,eu,by simp [All,Free]⟩

theorem exact_value : TREE3 = 4 * tower (H [] 2) - 1 :=
  exact_of_longest H_longest

#print axioms H
#print axioms exact_value

end Tree3.Exact

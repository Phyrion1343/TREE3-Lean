import Phi.Compute
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {a b c u v t : RT} {l k : List RT} {n : Nat}
def I := leaf 1
def O := leaf 0
def P := line 0 1
def first := [up 1 I, node 1 [O,O], up 1 (node 0 [O,O]), up 1 (line 0 3)]

def test : Nat → RT → RT → Bool
  | 0,_,_ => true
  | n+1,node a l,node b k => k.any (test n (node a l)) ||
      (decide (a = b) && decide (l.length ≤ k.length) &&
      l.all (fun x => k.any (test n x)))

theorem tests (h : Emb a b) (n) : test n a b = true := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    cases a; cases b
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
      decide_eq_true_eq]
    rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨eq,f,hf,m⟩
    · exact .inl ⟨t,ht,ih e⟩
    · refine .inr ⟨⟨eq,slot_length f hf⟩,?_⟩
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨_,List.get_mem _ _,ih (m i)⟩

def verify : Nat → List RT → Bool
  | _,[] => true
  | i,x::xs => decide (sz x ≤ i) && (xs.all fun y => !test 6 x y) && verify (i+1) xs

theorem run_test (h : verify n l = true) : Run sz Emb n l := by
  induction l generalizing n with
  | nil => exact .nil
  | cons a l ih =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at h
    exact .cons h.1.1 (fun t m e => by have := h.1.2 t m; rw [tests e] at this; contradiction) (ih h.2)

theorem first_run : Run sz Emb 2 first := run_test (by decide +kernel)

def Clean (t : RT) := Free first t ∧ Absent 2 t
theorem clean_mark : Clean mark := by
  have v : (leaf 2 :: first).all (fun x => !test 6 x mark) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_cons,Bool.not_eq_true'] at v
  have h (t) (m : t = leaf 2 ∨ t ∈ first) (e : Emb t mark) : False := by
    have := v t m
    rw [tests e] at this
    contradiction
  exact ⟨fun _ m => h _ (.inr m),h _ (.inl rfl)⟩

theorem Clean.down (h : Clean t) (e : Emb a t) : Clean a :=
  ⟨fun _ m p => h.1 _ m (p.trans e),fun p => h.2 (p.trans e)⟩

theorem first_one (m : a ∈ first) : color a = 1 := by
  simp [first] at m
  rcases m with rfl|rfl|rfl|rfl <;> rfl

theorem clean_node (h : All Clean l) : Clean (node 0 l) := by
  refine ⟨?_,absent_node (by decide) (fun _ m => (h _ m).2)⟩
  intro x m e
  have z := first_one m
  cases x
  rcases Emb.node_iff.mp e with ⟨t,mt,p⟩|⟨rfl,_⟩
  · exact (h t mt).1 _ m p
  · exact (by decide : (0:Color) ≠ 1) z

theorem clean_plain (u : Absent 1 t) (v : Absent 2 t) : Clean t := by
  refine ⟨?_,v⟩
  intro a m e
  have h := first_one m
  cases a with
  | node c l =>
    change c = 1 at h
    subst c
    exact u ((leaf_node _ _).trans e)

theorem clean_C {a} (h : NF a) (l : a < B) : Clean (C a) := by
  induction a using wf.induction with
  | h a ih =>
    rcases shapes h with rfl|⟨i,rfl⟩|⟨xs,k⟩
    · rw [C_Z]; exact clean_node (by simp [All])
    · rw [C_S]
      apply clean_mark.down
      cases i with
      | zero => exact mark_one
      | succ i => exact up_iff.mpr (line_iff.mpr (by have := S_small l; omega))
    · rw [k.enc]
      apply clean_node
      intro t ht
      obtain ⟨b,m,rfl⟩ := List.mem_map.mp ht
      obtain ⟨g,e,_⟩ := k.good m
      exact ih _ e g (lt_trans e l)

theorem eligible (h : Absent 2 t) (e : Emb I t) : Eligible t := by
  refine ⟨h,fun p => ?_⟩
  have q := p.down e
  cases q

theorem first_ok : All Eligible first := by
  have v : first.all (fun x => !test 6 (leaf 2) x) = true := by decide +kernel
  simp only [List.all_eq_true,Bool.not_eq_true'] at v
  intro t m
  apply eligible
  · intro p
    have := v t m
    rw [tests p] at this
    contradiction
  · have e := first_one m
    cases t with
    | node c l =>
      change c = 1 at e
      subst c
      exact leaf_node _ _

def R (l : List RT) := node 0 (mark::l)
def Valid (l : List RT) := All (fun t => Clean t ∧ (t = mark ∨ ¬ Emb mark t)) l

theorem Valid.clean (h : Valid l) : Clean (R l) :=
  clean_node (by intro t m; rcases List.mem_cons.mp m with rfl|m; exact clean_mark; exact (h _ m).1)
theorem Valid.ok (h : Valid l) : Eligible (R l) :=
  eligible h.clean.2 (mark_one.trans (below List.mem_cons_self))

theorem forced (h : Valid k) (m : a ∈ mark::k) (p : Emb mark a) : a = mark := by
  rcases List.mem_cons.mp m with rfl|m
  · rfl
  · exact (h _ m).2.resolve_right (fun e => e p)

theorem aligned (h : Valid k) (e : Emb (R l) (R k)) : Matches Emb (mark::l) (mark::k) := by
  rcases Emb.node_iff.mp e with ⟨t,m,p⟩|⟨_,q⟩
  · have a := forced h m ((below List.mem_cons_self).trans p)
    subst t
    exact ((Nat.not_le.mpr (child_lt (x := mark) (y := R l) List.mem_cons_self)) p.size_le).elim
  exact q

theorem no_6 (h : Valid k) : ¬ Emb (up 0 (R [])) (R k) := by
  intro e
  have no (t) (m : t ∈ mark::k) (p : Emb (R []) t) : False := by
    have a := forced h m ((below List.mem_cons_self).trans p)
    subst t
    exact (by decide : ¬ 5 ≤ 4) p.size_le
  rcases Emb.node_iff.mp e with ⟨t,m,p⟩|⟨_,f,_,s⟩
  · exact no t m ((sub_up _ _).trans p)
  · exact no _ (List.get_mem _ (f 0)) (s 0)

noncomputable def flag (u t : RT) := if Emb u t then 1 else 0
noncomputable def tally (u : RT) (l : List RT) := (l.map (flag u)).sum
theorem tick (h : Emb u t) : flag u t = 1 := if_pos h
theorem miss (h : ¬ Emb u t) : flag u t = 0 := if_neg h
theorem one (u t) : flag u t ≤ 1 := by unfold flag; split <;> decide
theorem cons (u a l) : tally u (a::l) = flag u a + tally u l := rfl
theorem empty (u) : tally u [] = 0 := rfl
theorem tally_le (h : Valid k) (e : Emb (R l) (R k)) (u) : tally u l ≤ tally u k := by
  obtain ⟨f,hf,r⟩ := aligned h e
  have t : tally u (mark::l) ≤ tally u (mark::k) := by
    refine slot_sum f hf ?_
    intro i
    by_cases p : Emb u ((mark::l).get i)
    · rw [tick p,tick (p.trans (r i))]
      exact Nat.le_refl _
    · rw [miss p]; exact Nat.zero_le _
  rw [cons,cons] at t; omega

theorem degree (h : Valid k) (e : Emb (R l) (R k)) : l.length ≤ k.length :=
  Nat.le_of_succ_le_succ (aligned h e).len

theorem cancel (h : Valid (k++[b])) (e : Emb (R (k++[a])) (R (k++[b]))) : Emb a b := by
  have t := tally_le h e a
  simp only [tally,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,tick (Emb.refl _)] at t
  exact Classical.byContradiction fun ne => by rw [miss ne] at t; omega

theorem v_mark : Clean mark ∧ (mark = mark ∨ ¬ Emb mark mark) := ⟨clean_mark,.inl rfl⟩
theorem plain (u : Absent 1 t) (v : Absent 2 t) :
    Clean t ∧ (t = mark ∨ ¬ Emb mark t) := ⟨clean_plain u v,.inr (safe_of_plain u)⟩
theorem v_O : Clean O ∧ (O = mark ∨ ¬ Emb mark O) :=
  plain (absent_leaf (by decide)) (absent_leaf (by decide))
theorem v_P : Clean P ∧ (P = mark ∨ ¬ Emb mark P) :=
  plain (absent_up (by decide) (absent_leaf (by decide)))
    (absent_up (by decide) (absent_leaf (by decide)))
theorem v_I : Clean I ∧ (I = mark ∨ ¬ Emb mark I) :=
  ⟨clean_mark.down mark_one,.inr (fun p => (by decide : ¬ 4 ≤ 1) p.size_le)⟩

end Phi.Seed

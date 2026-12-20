import Phi.Deck
import Phi.Product

/-! Rank of a forest avoiding a short monochromatic pattern.
The bound records how many trees in the forbidden pattern remain. -/
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark
variable {c : Color} {l m : List RT} {b : T} {n : Nat}

def Miss (c : Color) (l : List RT) := Forest.cut (All (Mono c)) l

private theorem miss_aux {j W : Nat} (p : All (Mono c) l) (s : forestSize l ≤ j)
    (le : l.length ≤ 3) (budget : overhead (2+j) ≤ W) (nz : l ≠ []) :
    ∃ n v, Choices (blocks l.length) (Miss c l) n v ∧ n ≤ l.length ∧
      v ≤ l.length*(20+W) := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨px,pl⟩ := all_cons p
    rw [forestSize] at s
    obtain ⟨b,v,t,z,g⟩ := (mono_rate c).cut px
    have vs : v ≤ W := Nat.le_trans z (Nat.le_trans
      (overhead_mono (show 2+Tree.cost x ≤ 2+j by change 2+sz x ≤ _; omega)) budget)
    have low := (Small.mf (show Small 0 b from ⟨g.nf,t⟩)).lt
    have lt : V ≤ blocks (x::l).length := le_add (.high 0) (blocks_nf l.length)
    have left := Choices.one (Product.last g.bag) (lt_le low lt)
    cases l with
    | nil =>
      refine ⟨_,_,left.sub ?_,by simp,by simp; omega⟩
      rintro ys ⟨ok,bad⟩ y m
      obtain ⟨_,e⟩ := pop m
      exact ⟨ok _ m,fun f => bad ((Matches.cons f (.nil _)).whole (perm_matches e.symm))⟩
    | cons u us =>
      obtain ⟨j,w,r,k,e⟩ := ih pl (by omega) (by rw [List.length_cons] at le; omega) (by simp)
      have right := r.prepend (mono_rate c) (blocks_nf _)
      rw [List.length_cons] at le
      refine ⟨_,_,(left.join right).sub ?_,?_,?_⟩
      · rintro ys ⟨ok,bad⟩
        by_cases f : ∃ y ∈ ys, Emb x y
        · obtain ⟨y,m,h⟩ := f
          obtain ⟨ts,perm⟩ := pop m
          obtain ⟨hy,ht⟩ := all_cons (all_perm perm ok)
          exact .inr ⟨y,ts,perm,hy,ht,
            fun q => bad ((Matches.cons h q).whole (perm_matches perm.symm))⟩
        · exact .inl (fun y m => ⟨ok _ m,fun h => f ⟨_,m,h⟩⟩)
      · rw [List.length_cons]; omega
      · rw [List.length_cons,Nat.succ_mul]; omega

theorem miss_bound {i j W} (p : All (Mono c) l) (s : forestSize l ≤ j)
    (e : l.length ≤ i) (f : i ≤ 3) (b : overhead (2+j) ≤ W) :
    Rated Forest (Miss c l) (pow (blocks i)) (130*W) := by
  have pos := Nat.le_trans (overhead_pos _) b
  by_cases z : l = []
  · subst l
    exact ⟨_,((empty Forest).sub (P' := Miss c []) (fun _ h => h.2 (Matches.nil _))).weaken
      (by omega),Z_lt (.op _)⟩
  obtain ⟨_,_,q,_,k⟩ := miss_aux p s (by omega) b z
  obtain ⟨d,g,t⟩ := q.collect (blocks_nf _) (fun _ r => r.rate)
  have m := Nat.mul_le_mul_right (20+W) (show l.length ≤ 3 by omega)
  have lt : d < pow (blocks i) := by
    rcases blocks_le e with u|u
    · exact lt_trans t (pow_lt u)
    · rw [u] at t; exact t
  exact ⟨_,g.weaken (by omega),lt⟩

/-- A spare target slot accepts a leaf, without any ordering of the children. -/
theorem spare_slot (p : All (Mono c) m) (e : l.length < m.length)
    (v : Matches Emb l m) : Matches Emb (leaf c :: l) m := by
  obtain ⟨f,h,a⟩ := v
  have ex : ∃ j, ∀ i, f i ≠ j := by
    apply Classical.byContradiction
    intro bad
    have s : Function.Surjective f := by
      intro j
      exact Classical.byContradiction fun b => bad ⟨j,fun i u => b ⟨i,u⟩⟩
    let g := fun j => (s j).choose
    have r (i) : f (g i) = i := (s i).choose_spec
    exact Nat.not_le.mpr e (slot_length (l := m) (t := l) g (fun i j eq =>
      (r i).symm.trans ((congrArg f eq).trans (r j))))
  obtain ⟨j,hj⟩ := ex
  refine ⟨Fin.cases j f,?_,?_⟩
  · intro i k
    induction i using Fin.cases <;> induction k using Fin.cases
    · intro; rfl
    · exact fun e => (hj _ e.symm).elim
    · exact fun e => (hj _ e).elim
    · exact fun e => congrArg Fin.succ (h e)
  · intro i
    induction i using Fin.cases with
    | zero => exact (p _ (List.get_mem _ j)).tip
    | succ i => exact a i

theorem trim (p : All (Mono c) l) (large : forestSize l < 2*l.length) :
    ∃ k, l.Perm (leaf c::k) := by
  apply pop
  apply Classical.byContradiction
  intro absent
  apply Nat.not_le.mpr large
  clear large
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    obtain ⟨a,b⟩ := all_cons p
    have d : 2 ≤ sz x := by
      apply Nat.le_of_not_gt
      intro e
      exact absent (by rw [small_mono a (by omega)]; simp)
    have := ih b (fun m => absent (List.mem_cons_of_mem _ m))
    rw [forestSize,List.length_cons]; omega

theorem thin_four (p : All (Mono c) l) (e : l.length = 4) (s : forestSize l ≤ 6) :
    ∃ k, All (Mono c) k ∧ k.length = 2 ∧ forestSize k ≤ 4 ∧
      ∀ m, All (Mono c) m → 4 ≤ m.length → Matches Emb k m → Matches Emb l m := by
  obtain ⟨u,a⟩ := trim p (by omega)
  have n := a.length_eq
  rw [List.length_cons] at n
  have su : forestSize u ≤ 5 := by
    rw [perm_cost a,forestSize,show sz (leaf c) = 1 from rfl] at s
    omega
  have q := (all_cons (all_perm a p)).2
  obtain ⟨k,b⟩ := trim q (by omega)
  have t := b.length_eq
  rw [List.length_cons] at t
  refine ⟨_,(all_cons (all_perm b q)).2,by omega,?_,?_⟩
  · rw [perm_cost b,forestSize,show sz (leaf c) = 1 from rfl] at su; omega
  · intro m w j v
    exact (perm_matches a).whole (spare_slot w (by omega)
      ((perm_matches b).whole (spare_slot w (by omega) v)))

theorem fit_leaves (p : All (Mono c) l) (q : All (Mono c) m)
    (s : forestSize l ≤ l.length) (e : l.length ≤ m.length) : Matches Emb l m := by
  induction l generalizing m with
  | nil => exact .nil _
  | cons x l ih =>
    cases m with
    | nil => simp at e
    | cons y m =>
      rw [forestSize,List.length_cons] at s
      have := length_le_size l
      have := sz_pos x
      obtain ⟨px,pl⟩ := all_cons p
      obtain ⟨py,pm⟩ := all_cons q
      rw [small_mono px (by omega)]
      exact .cons py.tip (ih pl pm (by omega) (Nat.le_of_succ_le_succ e))

end Phi

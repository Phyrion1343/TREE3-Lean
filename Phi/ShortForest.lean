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

private theorem miss_aux (p : All (Mono c) l) (s : forestSize l ≤ 5) (nz : l ≠ []) :
    ∃ n v, Choices (blocks l.length) (Miss c l) n v ∧ n ≤ l.length ∧
      v ≤ l.length*(20+scale) := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨px,pl⟩ := all_cons p
    rw [forestSize] at s
    obtain ⟨b,v,t,z,g⟩ := (mono_rate c).cut px
    have vs : v ≤ scale := Nat.le_trans z (Nat.le_trans
      (overhead_mono (show 2+Tree.cost x ≤ 20 by change 2+sz x ≤ _; omega))
      (Nat.le_add_right _ _))
    have low := (Small.mf (show Small 0 b from ⟨g.nf,t⟩)).lt
    have le : V ≤ blocks (x::l).length := le_add (.high 0) (blocks_nf l.length)
    have left := Choices.one (Product.last g.bag) (lt_le low le)
    cases l with
    | nil =>
      refine ⟨_,_,left.sub ?_,by simp,by simp; omega⟩
      rintro ys ⟨ok,bad⟩ y m
      obtain ⟨_,e⟩ := pop m
      exact ⟨ok _ m,fun f => bad ((Matches.cons f (.nil _)).whole (perm_matches e.symm))⟩
    | cons u us =>
      obtain ⟨j,w,r,k,e⟩ := ih pl (by omega) (by simp)
      have right := r.prepend (mono_rate c) (blocks_nf _)
      have len := length_le_size (u::us)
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

private def Sized (c : Color) (n : Nat) (l : List RT) :=
  All (Mono c) l ∧ l.length = n

private theorem with_size (c n) :
    Product (Sized c (n+1)) (blocks (n+1)) (2+3*n) := by
  induction n with
  | zero =>
    have q : Rate Forest (Sized c 1) V 2 := by
      refine (mono_rate c).pull (fun l t => l = [t]) ?_ ?_
      · rintro l ⟨p,e⟩
        obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
        exact ⟨x,p _ List.mem_cons_self,rfl,Nat.le_refl _⟩
      · rintro _ _ _ _ rfl rfl e
        exact Matches.cons e (Matches.nil _)
    rw [blocks,blocks,(NF.high 0).addZ]
    exact .last q
  | succ n ih =>
    have eq : Sized c (n+1+1) = Pick (Mono c) (Sized c (n+1)) := by
      funext l
      apply propext
      constructor
      · rintro ⟨m,t⟩
        cases l with
        | nil => cases t
        | cons x l =>
          obtain ⟨a,b⟩ := all_cons m
          exact ⟨_,_,.refl _,a,b,Nat.succ.inj t⟩
      · rintro ⟨x,l,e,m,p,q⟩
        exact ⟨all_perm e.symm (by simp [All,m]; exact p),by rw [e.length_eq,List.length_cons,q]⟩
    rw [eq,blocks,show 2+3*(n+1)=1+2+(2+3*n) by omega]
    exact .more (mono_rate c) ih

private theorem four_only (c) :
    Rated Forest (fun l => All (Mono c) l ∧ l.length ≤ 4) β (210*scale) := by
  have q (i) (e : i+1 ≤ 4) : Rated Forest (Sized c (i+1)) β (2*(2+3*i)) :=
    ⟨_,(with_size c i).rate,pow_lt (le_lt (blocks_le e) (blocks_nf 4).lt_next)⟩
  have z : Rated Forest (· = []) β 1 := (nil_rate 0).up V_β
  have a := z.union (q 0 (by decide)) β_nf (.op _)
  have b := a.union (q 1 (by decide)) β_nf (.op _)
  have d := b.union (q 2 (by decide)) β_nf (.op _)
  have f := d.union (q 3 (by decide)) β_nf (.op _)
  apply f.relax (by have := scale_pos; omega) |>.sub
  rintro l ⟨p,e⟩
  by_cases t : l.length = 4
  · exact .inr ⟨p,t⟩
  left
  by_cases u : l.length = 3
  · exact .inr ⟨p,u⟩
  left
  by_cases v : l.length = 2
  · exact .inr ⟨p,v⟩
  left
  by_cases w : l.length = 1
  · exact .inr ⟨p,w⟩
  exact .inl (List.eq_nil_of_length_eq_zero (by omega))

private theorem fit_leaves (p : All (Mono c) l) (q : All (Mono c) m)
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

theorem miss_rate (p : All (Mono c) l) (s : forestSize l ≤ 5) :
    Rated Forest (Miss c l) β (210*scale) := by
  by_cases z : l = []
  · subst l
    exact ⟨_,((empty Forest).sub (P' := Miss c []) (fun _ h => h.2 (Matches.nil _))).weaken
      (by have := scale_pos; omega),Z_lt (.op _)⟩
  by_cases big : 5 ≤ l.length
  · refine (four_only c).sub ?_
    rintro m ⟨q,avoid⟩
    have := length_le_size l
    exact ⟨q,Nat.le_of_not_gt (fun e => avoid (fit_leaves p q (by omega) (by omega)))⟩
  obtain ⟨_,_,q,_,k⟩ := miss_aux p s z
  obtain ⟨b,g,t⟩ := q.collect (blocks_nf _) (fun _ r => r.rate)
  have e := Nat.le_trans (length_le_size l) s
  have m := Nat.mul_le_mul_right (20+scale) e
  have lt : b < β := lt_trans t (pow_lt (le_lt
    (blocks_le (show l.length ≤ 4 by omega)) (blocks_nf 4).lt_next))
  exact ⟨_,g.weaken (by have := scale_pos; omega),lt⟩

end Phi

import Phi.Rate
namespace Phi
open Classical Tree3 RT Binary Position

abbrev Forest : Space := ⟨List RT,Matches Emb,forestSize⟩
def All (P : RT → Prop) (l : List RT) : Prop := ∀ x ∈ l, P x
def mf (a : T) := op [unit,a]
variable {a b c : T} {u v k i j : Nat} {P Q : RT → Prop} {l m : List RT} {x : RT}
theorem NF.mf (h : NF a) : NF (Phi.mf a) :=
  .term (.inr (Atom.op _).ne) (by simp [NF.unit,h])
theorem wt_mf (a) : wt (mf a) = 4 + wt a := by simp [mf,wt_op,wts]; omega
theorem mf_lt (h : a < b) : mf a < mf b := by
  refine op_less (xs := [unit,a]) (ys := [unit,b]) ⟨rfl,.cons (.rel h)⟩ ?_
  have p : unit < mf b := op_lt List.mem_cons_self
  have t : a < mf b := lt_trans h (op_lt (by simp))
  simp [Bdd]; exact ⟨p,t⟩
theorem mf_more (a) : a < mf a := op_lt (by simp)
theorem pow_close {xs} (p : 2 ≤ xs.length) (l : a < op xs) : pow a < op xs :=
  Below.root (by change ∀ t ∈ [a], _; simp [l]) (.inr ⟨rfl,.inl p⟩)
theorem Small.mf (h : Small i a) : Small i (Phi.mf a) :=
  ⟨h.nf.mf,op_high (by simp [h.lt]; exact op_high (by simp [Z_lt (Atom.high _)]))⟩

theorem poly_pay {d n : Nat} (h : n ≤ 100*(d+2)^4*(1+overhead d)) :
    n ≤ overhead (d+1) := by rwa [overhead]

theorem bag_pay (p : u ≤ i) (q : j ≤ i) :
    (j+1)*(3+u+overhead i) ≤ overhead (i+1) := by
  apply poly_pay
  have a : i+2 ≤ (i+2)^4 := Nat.le_self_pow (by decide) _
  have b := overhead_big i
  have c := Nat.mul_le_mul (show j+1 ≤ (i+2)^4 by omega)
    (show 3+u+overhead i ≤ 100*(1+overhead i) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 100] at c
  exact c

theorem all_perm (p : l.Perm m) (h : All P l) : All P m := fun _ e => h _ (p.symm.subset e)
theorem all_cons (h : All P (x::l)) : P x ∧ All P l :=
  ⟨h x List.mem_cons_self,fun _ m => h _ (List.mem_cons_of_mem _ m)⟩

theorem pop {y} (h : y ∈ m) : ∃ t, m.Perm (y::t) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem h
  exact ⟨a++b,List.perm_middle⟩

theorem perm_cost (p : l.Perm m) : forestSize l = forestSize m := by
  have e := perm_size 0 p
  rw [sz,sz] at e; omega

theorem Rate.bag (h : Rate Tree P a u) : Rate Forest (All P) (mf a) (u+1) := by
  induction a using wf.induction generalizing P u with
  | h a ih =>
    have n := h.nf.mf
    refine rate_iff.mpr ⟨⟨n,by omega,by rw [wt_mf]; have := h.wt; omega⟩,?_⟩
    intro l hl
    let d := u+forestSize l
    have ud : u ≤ d := Nat.le_add_right _ _
    suffices ∀ s, All P s → u+forestSize s ≤ d →
        Reduced Forest (Forest.cut (All P) s) (mf a) ((s.length+1)*(3+u+overhead d)) by
      obtain ⟨b,v,p,q,g⟩ := this l hl (Nat.le_refl _)
      change Reduced _ _ _ (overhead (u+1+forestSize l))
      rw [show u+1+forestSize l = d+1 by unfold d; omega]
      have e := length_le_size l
      exact ⟨b,v,p,Nat.le_trans q (bag_pay ud (by unfold d; omega)),g⟩
    intro s
    induction s with
    | nil =>
      intro _ _
      exact ⟨Z,1,Z_lt (.op _),by simp; omega,(empty Forest).sub
        (fun _ v => v.2 (Matches.nil _))⟩
    | cons x s recs =>
      intro hs e
      obtain ⟨px,ps⟩ := all_cons hs
      rw [forestSize] at e
      obtain ⟨b,v,p,q,g⟩ := h.cut px
      have qc : v ≤ overhead d := Nat.le_trans q (overhead_mono (by change u+sz x ≤ d; omega))
      have left := ih _ p g
      obtain ⟨c,w,t,z,r⟩ := recs ps (by omega)
      let A (ys : List RT) := ∃ y ts, ys.Perm (y::ts) ∧ P y ∧ Forest.cut (All P) s ts
      have right : Rate Forest A (pow (a ⊞ c)) (1+u+w) := by
        refine (h.prod r).pull (fun l p => l.Perm (p.1::p.2)) ?_ ?_
        · rintro ys ⟨y,ts,pm,m,k⟩
          exact ⟨(y,ts),⟨m,k⟩,pm,Nat.le_of_eq (perm_cost pm).symm⟩
        · intro l y l' y' e f k
          exact (perm_matches e).whole ((Matches.cons k.1 k.2).whole (perm_matches f.symm))
      have lt := pow_close (xs := [unit,a]) (Nat.le_refl _)
        (add_lt h.nf r.nf n (mf_more _) t (.op _))
      refine ⟨_,_,add_lt left.nf right.nf n (mf_lt p) lt (.op _),?_,(left.union right).sub ?_⟩
      · rw [List.length_cons,Nat.succ_mul]; omega
      · rintro ys ⟨py,bad⟩
        by_cases ex : ∃ y ∈ ys, Emb x y
        · obtain ⟨y,m,rxy⟩ := ex
          obtain ⟨ts,pm⟩ := pop m
          obtain ⟨hy,ht⟩ := all_cons (all_perm pm py)
          exact .inr ⟨y,ts,pm,hy,ht,fun k => bad ((Matches.cons rxy k).whole (perm_matches pm.symm))⟩
        · exact .inl (fun y m => ⟨py _ m,fun f => ex ⟨_,m,f⟩⟩)
end Phi

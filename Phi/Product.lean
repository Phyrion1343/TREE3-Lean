import Phi.Bag

/-! A single exponential for a finite product of tree classes and
a final forest class. We keep the sum of component ranks until all
factors have been added, including when we take residuals. -/
namespace Phi
open Tree3 RT Position Classical
open Tree3.Binary hiding mark

def Pick (P : RT → Prop) (Q : List RT → Prop) (l : List RT) :=
  ∃ y ts, l.Perm (y::ts) ∧ P y ∧ Q ts

inductive Product : (List RT → Prop) → T → Nat → Prop where
  | last {R b v} : Rate Forest R b v → Product R b v
  | more {P R a b u v} : Rate Tree P a u → Product R b v →
      Product (Pick P R) (a ⊞ b) (1+u+v)

/-- Alternatives with strictly smaller component sums. The two natural
numbers count the alternatives and their total description cost. -/
inductive Choices (c : T) : (List RT → Prop) → Nat → Nat → Prop where
  | one {R b v} : Product R b v → b < c → Choices c R 1 v
  | join {R S n m u v} : Choices c R n u → Choices c S m v →
      Choices c (fun l => R l ∨ S l) (n+m) (1+u+v)
  | sub {R S n u} : Choices c R n u → (∀ l, S l → R l) → Choices c S n u

variable {a b c : T} {u v w n : Nat} {P : RT → Prop}
    {Q R : List RT → Prop} {l : List RT}

theorem Product.valid (h : Product Q a u) : ValidRank a u := by
  induction h with
  | last r => exact r.ok
  | more r _ ih => exact sum_valid r.ok ih

theorem Choices.prepend (p : Rate Tree P a u) (hb : NF b) (h : Choices b Q n v) :
    Choices (a ⊞ b) (Pick P Q) n (v + n*(1+u)) := by
  induction h with
  | @one R d w f lt =>
    rw [Nat.one_mul,Nat.add_comm]
    exact .one (.more p f) (add_left_lt p.nf f.valid.1 hb lt)
  | @join R S n m v w f g ih jh =>
    rw [Nat.add_mul,show 1+v+w+(n*(1+u)+m*(1+u)) =
      1+(v+n*(1+u))+(w+m*(1+u)) by omega]
    refine (ih.join jh).sub ?_
    rintro l ⟨x,k,e,px,h|h⟩
    · exact .inl ⟨_,_,e,px,h⟩
    · exact .inr ⟨_,_,e,px,h⟩
  | sub _ f ih =>
    refine ih.sub ?_
    rintro l ⟨x,k,e,px,h⟩
    exact ⟨_,_,e,px,f _ h⟩

private theorem product_pay {z : Nat} (hu : u ≤ z) (hv : v ≤ z) (hn : n ≤ v)
    {d} (hd : d ≤ overhead z) (hw : w ≤ overhead z) :
    1+(1+d+v)+(w+n*(1+u)) ≤ overhead (z+1) := by
  apply poly_pay
  have t := Nat.mul_le_mul (show n ≤ z+2 by omega) (show 1+u ≤ z+2 by omega)
  have r : (z+2)^2 ≤ (z+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_two] at r
  have y := Nat.le_self_pow (n := 4) (by decide) (z+2)
  have b := Nat.le_mul_of_pos_left (overhead z) (show 0 < (z+2)^4 by omega)
  rw [Nat.mul_assoc,Nat.mul_add ((z+2)^4),Nat.mul_one]
  omega

theorem Product.cut (h : Product Q a u) (p : Q l) :
    ∃ n v, Choices a (Forest.cut Q l) n v ∧ n ≤ u ∧ v ≤ overhead (u+forestSize l) := by
  induction h generalizing l with
  | last r =>
    obtain ⟨_,_,t,w,g⟩ := r.cut p
    exact ⟨_,_,.one (.last g) t,r.pos,w⟩
  | @more P R a b u v f g ih =>
    obtain ⟨x,k,e,m,q⟩ := p
    obtain ⟨d,w,t,z,r⟩ := f.cut m
    obtain ⟨n,j,c,k₁,k₂⟩ := ih q
    have lt : d ⊞ b < a ⊞ b := by
      rw [comm d,comm a]
      exact add_left_lt g.valid.1 r.nf f.nf t
    have left := Choices.one (Product.more r g) lt
    have right := c.prepend f g.valid.1
    refine ⟨_,_,(left.join right).sub ?_,by omega,?_⟩
    · rintro s ⟨⟨y,ts,i,py,pys⟩,bad⟩
      by_cases yes : Emb x y
      · exact .inr ⟨_,_,i,py,pys,fun v => bad
          ((perm_matches e).whole ((Matches.cons yes v).whole (perm_matches i.symm)))⟩
      · exact .inl ⟨_,_,i,⟨py,yes⟩,pys⟩
    · rw [perm_cost e,forestSize,show 1+u+v+(sz x+forestSize k) = u+v+sz x+forestSize k+1 by omega]
      apply product_pay (by omega) (by omega) k₁
      · change w ≤ overhead (u+sz x) at z
        exact Nat.le_trans z (overhead_mono (by omega))
      · exact Nat.le_trans k₂ (overhead_mono (by omega))

theorem Choices.collect (h : Choices a Q n v) (ha : NF a)
    (ih : ∀ {b R w}, b < a → Product R b w → Rate Forest R (pow b) (2*w)) :
    ∃ b, Rate Forest Q b (2*v) ∧ b < pow a := by
  induction h with
  | one f lt => exact ⟨_,ih lt f,pow_lt lt⟩
  | join _ _ j k =>
    obtain ⟨_,r,t⟩ := j
    obtain ⟨_,s,p⟩ := k
    exact ⟨_,(r.union s).weaken (by omega),add_lt r.nf s.nf ha.pow t p (.op _)⟩
  | sub _ f j =>
    obtain ⟨_,r,t⟩ := j
    exact ⟨_,r.sub f,t⟩

theorem Product.rate (h : Product Q a u) : Rate Forest Q (pow a) (2*u) := by
  induction a using wf.induction generalizing Q u with
  | h a ih =>
    obtain ⟨nf,pos,cost⟩ := h.valid
    refine rate_iff.mpr ⟨⟨nf.pow,by omega,?_⟩,?_⟩
    · rw [wt_pow]; omega
    intro l p
    obtain ⟨n,v,c,_,le⟩ := h.cut p
    obtain ⟨b,g,t⟩ := c.collect nf (fun lt e => ih _ lt e)
    exact ⟨_,_,t,linear_pay (d := u+forestSize l)
      (by change _ < 2*u+forestSize l; omega) (by omega),g⟩

end Phi

import Phi.Trace
namespace Phi
open Classical Tree3 Position

structure Space where
  α : Type
  rel : α → α → Prop
  cost : α → Nat

abbrev Tree : Space := ⟨RT,Emb,sz⟩
abbrev Space.pair (X Y : Space) : Space :=
  ⟨X.α × Y.α, fun a b => X.rel a.1 b.1 ∧ Y.rel a.2 b.2,fun a => X.cost a.1 + Y.cost a.2⟩
abbrev Space.bag (X : Space) : Space :=
  ⟨List X.α,Matches X.rel,fun l => (l.map (fun t => max 1 (X.cost t))).sum⟩
def Space.both (X Y : Space) (P : X.α → Prop) (Q : Y.α → Prop) (x : (X.pair Y).α) :=
  P x.1 ∧ Q x.2
def Space.all (X : Space) (P : X.α → Prop) (l : X.bag.α) := ∀ t ∈ l, P t

def Space.cut (X : Space) (P : X.α → Prop) (a b : X.α) := P b ∧ ¬ X.rel a b

def ValidRank (a : T) (w : Nat) := NF a ∧ 1 ≤ w ∧ wt a ≤ 8*w

def layer (X : Space) (a : T)
    (prev : ∀ b, Below b a → (X.α → Prop) → Nat → Prop) (P : X.α → Prop) (w : Nat) :=
  ValidRank a w ∧ ∀ x, P x → ∃ b v, ∃ l : b < a, v ≤ overhead (w+X.cost x) ∧
    prev b l (X.cut P x) v

def Rate (X : Space) (P : X.α → Prop) (a : T) (w : Nat) :=
  wf.fix (C := fun _ => (X.α → Prop) → Nat → Prop) (layer X) a P w

variable {X Y : Space} {P P' : X.α → Prop} {Q : Y.α → Prop}
  {a b c d : T} {u v w i j : Nat}

def Reduced (X : Space) (P : X.α → Prop) (a : T) (w : Nat) :=
  ∃ b v, b < a ∧ v ≤ w ∧ Rate X P b v

theorem rate_iff : Rate X P a w ↔ ValidRank a w ∧
    ∀ x, P x → Reduced X (X.cut P x) a (overhead (w+X.cost x)) := by
  unfold Rate Reduced
  rw [WellFounded.fix_eq]
  simp only [layer,Rate,exists_prop]

theorem Rate.ok (h : Rate X P a w) : ValidRank a w := (rate_iff.mp h).1
theorem Rate.nf (h : Rate X P a w) : NF a := h.ok.1
theorem Rate.pos (h : Rate X P a w) : 1 ≤ w := h.ok.2.1
theorem Rate.wt (h : Rate X P a w) : Phi.wt a ≤ 8*w := h.ok.2.2
theorem Rate.cut (h : Rate X P a w) {x} (m : P x) :
    Reduced X (X.cut P x) a (overhead (w+X.cost x)) := (rate_iff.mp h).2 _ m

theorem Rate.weaken (h : Rate X P a w) (e : w ≤ u) : Rate X P a u := by
  apply rate_iff.mpr
  refine ⟨⟨h.nf,by have := h.pos; omega,by have := h.wt; omega⟩,?_⟩
  intro x px
  obtain ⟨b,v,lt,k,r⟩ := h.cut px
  exact ⟨b,v,lt,Nat.le_trans k (overhead_mono (Nat.add_le_add_right e _)),r⟩

/-- Multi-valued, size-nonincreasing encodings are enough. -/
theorem Rate.pull (h : Rate Y Q a w) (E : X.α → Y.α → Prop)
    (cover : ∀ x, P x → ∃ y, Q y ∧ E x y ∧ Y.cost y ≤ X.cost x)
    (back : ∀ x y u v, E x y → E u v → Y.rel y v → X.rel x u) : Rate X P a w := by
  induction a using wf.induction generalizing w P Q with
  | h a ih =>
    refine rate_iff.mpr ⟨h.ok,?_⟩
    intro x px
    obtain ⟨y,qy,e,le⟩ := cover x px
    obtain ⟨b,v,lt,k,r⟩ := h.cut qy
    refine ⟨b,v,lt,Nat.le_trans k (overhead_mono (Nat.add_le_add_left le _)),ih b lt r ?_⟩
    intro u p
    obtain ⟨z,hz,m,s⟩ := cover u p.1
    exact ⟨z,⟨hz,fun g => p.2 (back x y u z e m g)⟩,m,s⟩

theorem Rate.sub (h : Rate X P a w) (m : ∀ x, P' x → P x) : Rate X P' a w :=
  h.pull Eq (fun x px => ⟨x,m x px,rfl,Nat.le_refl _⟩) (by rintro _ _ _ _ rfl rfl; exact id)

theorem empty (X) : Rate X (fun _ => False) Z 1 :=
  rate_iff.mpr ⟨⟨.zero,by decide,by decide⟩,by simp⟩

theorem point (h : ∀ x, P x → ∀ y, P y → X.rel x y) : Rate X P unit 1 := by
  refine rate_iff.mpr ⟨⟨.unit,by decide,by decide⟩,?_⟩
  intro x px
  exact ⟨Z,1,Z_lt (.op _),overhead_pos _,(empty X).sub (fun y u => u.2 (h x px y u.1))⟩

theorem sum_valid (h : ValidRank a u) (g : ValidRank b v) : ValidRank (a ⊞ b) (1+u+v) := by
  refine ⟨h.1.add g.1,by omega,?_⟩
  have := wt_add h.1 g.1
  have := h.2.2
  have := g.2.2
  omega

theorem linear_pay {d w v : Nat} (h : d < w) (e : v ≤ 10*(w+overhead d+1)) :
    v ≤ overhead w := by
  have z := Nat.le_trans e (Nat.mul_le_mul_left 10
    (Nat.add_le_add_right (Nat.add_le_add_left (overhead_mono (show d ≤ w-1 by omega)) _) _))
  have r := overhead_big (w-1)
  have s := overhead_extra (w-1)
  rw [Nat.sub_add_cancel (show 1 ≤ w by omega)] at s
  omega

theorem Rate.union (h : Rate X P a u) (g : Rate X P' b v) :
    Rate X (fun x => P x ∨ P' x) (a ⊞ b) (1+u+v) := by
  suffices ∀ c, c = a ⊞ b → Rate X (fun x => P x ∨ P' x) c (1+u+v) from this _ rfl
  intro c
  induction c using wf.induction generalizing P P' a b u v with
  | h c ih =>
    rintro rfl
    refine rate_iff.mpr ⟨sum_valid h.ok g.ok,?_⟩
    intro x px
    rcases px with m|m
    · obtain ⟨d,w,lt,k,r⟩ := h.cut m
      have l : d ⊞ b < a ⊞ b := by rw [comm d,comm a]; exact add_left_lt g.nf r.nf h.nf lt
      refine ⟨_,_,l,linear_pay (d := u+X.cost x) (by omega) ?_,(ih _ l r g rfl).sub ?_⟩
      · omega
      · exact fun y z => z.1.imp_left (fun t => ⟨t,z.2⟩)
    · obtain ⟨d,w,lt,k,r⟩ := g.cut m
      have l := add_left_lt h.nf r.nf g.nf lt
      refine ⟨_,_,l,linear_pay (d := v+X.cost x) (by omega) ?_,(ih _ l h r rfl).sub ?_⟩
      · omega
      · exact fun y z => z.1.imp_right (fun t => ⟨t,z.2⟩)

theorem Rate.prod (h : Rate X P a u) (g : Rate Y Q b v) :
    Rate (X.pair Y) (X.both Y P Q) (pow (a ⊞ b)) (1+u+v) := by
  suffices ∀ c, c = pow (a ⊞ b) →
      Rate (X.pair Y) (X.both Y P Q) c (1+u+v) from this _ rfl
  intro c
  induction c using wf.induction generalizing P Q a b u v with
  | h c ih =>
    rintro rfl
    have k := h.nf.add g.nf
    refine rate_iff.mpr ⟨⟨k.pow,by omega,?_⟩,?_⟩
    · rw [wt_pow]
      have := wt_add h.nf g.nf
      have := h.wt
      have := g.wt
      omega
    intro x px
    obtain ⟨d,w,lt,r,s⟩ := h.cut px.1
    obtain ⟨e,j,le,t,z⟩ := g.cut px.2
    have l : d ⊞ b < a ⊞ b := by rw [comm d,comm a]; exact add_left_lt g.nf s.nf h.nf lt
    have l' := add_left_lt h.nf z.nf g.nf le
    have L := pow_lt l
    have K := pow_lt l'
    have h₁ := ih _ L s g rfl
    have h₂ := ih _ K h z rfl
    refine ⟨_,_,add_lt h₁.nf h₂.nf k.pow L K (.op _),?_,(h₁.union h₂).sub ?_⟩
    · change _ ≤ overhead (1+u+v+(X.cost x.1 + Y.cost x.2))
      have p := overhead_mono (show u+X.cost x.1 ≤ u+v+X.cost x.1+Y.cost x.2 by omega)
      have q := overhead_mono (show v+Y.cost x.2 ≤ u+v+X.cost x.1+Y.cost x.2 by omega)
      exact linear_pay (d := u+v+X.cost x.1+Y.cost x.2) (by omega) (by omega)
    · rintro y ⟨⟨m,n⟩,bad⟩
      by_cases o : X.rel x.1 y.1
      · exact .inr ⟨m,n,fun p => bad ⟨o,p⟩⟩
      · exact .inl ⟨⟨m,o⟩,n⟩

end Phi

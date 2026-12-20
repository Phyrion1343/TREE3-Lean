import Tree3.Stage
import Tree3.Reverse

namespace Tree3.Records
open Grid

theorem one_chain {P : Class} (z : RT → Nat)
    (h : ∀ x, P x → ∀ y, P y → z x ≤ z y → Emb x y) : Chain P := by
  intro x hx y hy le
  rcases Nat.le_total (z x) (z y) with e|e
  · exact h _ hx _ hy e
  · have rev := h _ hy _ hx e
    exact rev.reverse_equal (Nat.le_antisymm rev.size_le le)

theorem two_plane {P : Class} (u v : RT → Nat)
    (hu : ∀ x, P x → u x ≤ sz x) (hv : ∀ x, P x → v x ≤ sz x)
    (h : ∀ x, P x → ∀ y, P y → u x ≤ u y → v x ≤ v y → Emb x y) : Plane P := by
  intro x hx
  let row := fun n y => P y ∧ u y = n
  let col := fun n y => P y ∧ v y = n
  refine ⟨(List.range (u x)).map row ++ (List.range (v x)).map col,?_,?_,?_⟩
  · intro C hc
    rcases List.mem_append.mp hc with ha|hb
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      apply one_chain v
      rintro a ⟨pa,ha⟩ b ⟨pb,hb⟩
      exact h _ pa _ pb (by omega)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      apply one_chain u
      rintro a ⟨pa,ha⟩ b ⟨pb,hb⟩ e
      exact h _ pa _ pb e (by omega)
  · simp only [List.length_append,List.length_map,List.length_range]
    have := hu x hx; have := hv x hx; omega
  · intro y hy no
    apply hits_join.mpr
    by_cases lt : u y < u x
    · exact .inl ⟨row (u y),List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩,hy,rfl⟩
    · have lt' : v y < v x := Nat.lt_of_not_ge (fun e => no (h _ hx _ hy (by omega) e))
      exact .inr ⟨col (v y),List.mem_map.mpr ⟨_,List.mem_range.mpr lt',rfl⟩,hy,rfl⟩

def tags (w : Nat) : (d : Nat) → List (Fin d → Nat)
  | 0 => [fun i => Fin.elim0 i]
  | d+1 => (pairs (List.range w) (tags w d)).map (fun z => Fin.cases z.1 z.2)

theorem tags_len (w d : Nat) : (tags w d).length = w^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tags,List.length_map,pairs_len,List.length_range,ih,Nat.pow_succ']

theorem tags_mem {w d : Nat} {t : Fin d → Nat} (h : ∀ i, t i < w) : t ∈ tags w d := by
  induction d with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ d ih =>
    have hs := ih (t := fun i => t i.succ) fun _ => h _
    refine List.mem_map.mpr ⟨_,pairs_mem (List.mem_range.mpr (h 0)) hs,?_⟩
    funext i; induction i using Fin.cases <;> rfl

/-- The skeleton has d bits and d nonnegative coordinates. -/
structure Code (d : Nat) where
  bit : RT → Fin d → Bool
  val : RT → Fin d → Nat

variable {d i : Nat} {C : Code d} {P : Class} {a : Fin d → Nat}

structure Code.Valid (C : Code d) (P : Class) : Prop where
  bounded : ∀ x, P x → ∀ j, C.val x j ≤ sz x
  embed : ∀ x, P x → ∀ y, P y → C.bit x = C.bit y →
    (∀ j, C.val x j ≤ C.val y j) → Emb x y

def Code.tag (C : Code d) (i : Nat) (t : RT) (j : Fin d) :=
  2*min (100*i) (C.val t j) + (C.bit t j).toNat

def Code.entry (C : Code d) (i : Nat) (P : Class) (a : Fin d → Nat) (x : RT) :=
  P x ∧ C.tag i x = a

def Active (i : Nat) (a : Fin d → Nat) (j : Fin d) := 200*i ≤ a j

theorem active_iff {x : RT} (e : C.tag i x = a) (j) :
    Active i a j ↔ 100*i ≤ C.val x j := by
  rw [Active,← e,Code.tag]
  cases C.bit x j <;> simp [Bool.toNat] <;> omega

theorem Code.Valid.compare (hc : C.Valid P) {x y : RT}
    (hx : C.entry i P a x) (hy : C.entry i P a y)
    (h : ∀ j, Active i a j → C.val x j ≤ C.val y j) : Emb x y := by
  have eq := hx.2.trans hy.2.symm
  apply hc.embed _ hx.1 _ hy.1
  · funext j
    have e := congrFun eq j
    unfold Code.tag at e
    cases ex : C.bit x j <;> cases ey : C.bit y j <;> simp [ex,ey] at e ⊢ <;> omega
  · intro j
    by_cases big : Active i a j
    · exact h _ big
    have lt : ¬100*i ≤ C.val x j := fun k => big ((active_iff hx.2 _).mpr k)
    have e := congrFun eq j
    unfold Code.tag at e
    cases ex : C.bit x j <;> cases ey : C.bit y j <;> simp [ex,ey] at e <;> omega

def Many2 {d : Nat} (f : Fin d → Prop) := ∃ a b, f a ∧ f b ∧ a ≠ b
def Many3 {d : Nat} (f : Fin d → Prop) :=
  ∃ a b c, f a ∧ f b ∧ f c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

private theorem atMostOne {f : Fin d → Prop} (hd : 0 < d) (h : ¬ Many2 f) :
    ∃ a, ∀ j, f j → j = a := by
  by_cases ex : ∃ j, f j
  · obtain ⟨a,ha⟩ := ex
    exact ⟨a,fun j hj => Classical.byContradiction fun ne => h ⟨j,a,hj,ha,ne⟩⟩
  · exact ⟨⟨0,hd⟩,fun j hj => False.elim (ex ⟨j,hj⟩)⟩

private theorem atMostTwo {f : Fin d → Prop} (hd : 0 < d) (h : ¬ Many3 f) :
    ∃ a b, ∀ j, f j → j = a ∨ j = b := by
  by_cases ex : Many2 f
  · obtain ⟨a,b,ha,hb,ne⟩ := ex
    refine ⟨a,b,?_⟩
    intro j hj
    by_cases e : j = a
    · exact .inl e
    exact .inr (Classical.byContradiction fun ne' => h ⟨j,a,b,hj,ha,hb,e,ne',ne⟩)
  · obtain ⟨a,ha⟩ := atMostOne hd ex
    exact ⟨a,a,fun _ h => .inl (ha _ h)⟩

def Large (C : Code d) (i : Nat) (x : RT) (j : Fin d) := 100*i ≤ C.val x j

theorem Code.Valid.planes (hc : C.Valid P) (hd : 0 < d)
    (lim : ∀ x, P x → ¬ Many3 (Large C i x)) : Plane (C.entry i P a) := by
  by_cases ex : ∃ t, C.entry i P a t
  · obtain ⟨t,pt,ht⟩ := ex
    have eq : Active i a = Large C i t := funext fun j => propext (active_iff ht j)
    obtain ⟨b,c,sub⟩ := atMostTwo hd (f := Active i a) (by rw [eq]; exact lim _ pt)
    apply two_plane (fun x => C.val x b) (fun x => C.val x c)
      (fun x hx => hc.bounded _ hx.1 _) (fun x hx => hc.bounded _ hx.1 _)
    intro x hx y hy hb hc'
    apply hc.compare hx hy
    intro j hj
    rcases sub j hj with rfl|rfl
    · exact hb
    · exact hc'
  · exact fun x hx => False.elim (ex ⟨x,hx⟩)

theorem Code.Valid.chains (hc : C.Valid P) (hd : 0 < d)
    (lim : ∀ x, P x → ¬ Many2 (Large C i x)) : Chain (C.entry i P a) := by
  by_cases ex : ∃ t, C.entry i P a t
  · obtain ⟨t,pt,ht⟩ := ex
    have eq : Active i a = Large C i t := funext fun j => propext (active_iff ht j)
    obtain ⟨b,sub⟩ := atMostOne hd (f := Active i a) (by rw [eq]; exact lim _ pt)
    apply one_chain (fun x => C.val x b)
    intro x hx y hy hb
    apply hc.compare hx hy
    intro j hj
    rw [sub _ hj]; exact hb
  · exact fun x hx => False.elim (ex ⟨x,hx⟩)

def Code.book (C : Code d) (P : Class) (i : Nat) :=
  (tags (202*i) d).map (C.entry i P)

theorem book_len (C : Code d) (P : Class) (i : Nat) : (C.book P i).length = cap d i := by
  rw [Code.book,List.length_map,tags_len]; rfl

theorem book_hits (C : Code d) (hi : 0 < i) {x : RT} (hx : P x) :
    Hits (C.book P i) x := by
  have mem : C.tag i x ∈ tags (202*i) d := by
    apply tags_mem
    intro j; unfold Code.tag
    cases C.bit x j <;> simp [Bool.toNat] <;> omega
  exact ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hx,rfl⟩

end Tree3.Records

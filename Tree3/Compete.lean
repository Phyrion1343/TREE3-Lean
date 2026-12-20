import Tree3.TailCount
import Tree3.Scale

namespace Tree3.Comb
open Grid
variable {c : Color} {k J v r : Nat} {u : List RT} {y : Pt}

/-- The optimum dominates every competitor using only K from slot k. -/
def Dominates (c : Color) (k J : Nat) :=
  ∀ l, Run sz Emb k l → All (K c) l → k+l.length ≤ J

theorem gain (best : Dominates c k J) (hk : 3 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) : 2^(k+u.length) ≤ J := by
  obtain ⟨t,ht,qt,eq⟩ := Q_lower c (show 3 ≤ k+u.length by omega)
  have b := best (u++t) (h.append ht (fun _ hx _ hy => two_not_Q (hu _ hx) (qt _ hy)))
    (fun x hx => (List.mem_append.mp hx).imp (hu _) (qt _))
  rw [List.length_append,← Nat.add_assoc,eq] at b
  exact b

private theorem rectangle (h : Long r y) :
    ∃ f : Pair → Pt, (∀ p, vol (f p) = p.1+p.2) ∧
      (∀ p q, Dom (f p) (f q) → dom2 p q) ∧
      (∀ p x, vol x ≤ r → Dom x (f p) → Dom x y) := by
  have below {p : Pair} {x : Pt} (h : vol x ≤ r) (d : Dom x (pt p.1 (p.2,0)))
      (h0 : r ≤ y 0) (h1 : r ≤ y 1) : Dom x y := by
    have h2 : x 2 ≤ 0 := d 2
    unfold vol at h
    intro i; rcases axes i with rfl|rfl|rfl <;> omega
  rcases h with ⟨h0,h1⟩|⟨h0,h2⟩|⟨h1,h2⟩
  · exact ⟨fun p => pt p.1 (p.2,0),fun _ => rfl,fun _ _ d => ⟨d 0,d 1⟩,
      fun p _ hx d => below (p := p) hx d h0 h1⟩
  · refine ⟨fun p => pt p.1 (0,p.2),fun _ => rfl,fun _ _ d => ⟨d 0,d 2⟩,?_⟩
    intro p x hx d
    have h1 : x 1 ≤ 0 := d 1
    unfold vol at hx
    intro i; rcases axes i with rfl|rfl|rfl <;> omega
  · refine ⟨fun p => pt 0 p,by intro p; simp [pt_vol],fun _ _ d => ⟨d 1,d 2⟩,?_⟩
    intro p x hx d
    have h0 : x 0 ≤ 0 := d 0
    unfold vol at hx
    intro i; rcases axes i with rfl|rfl|rfl <;> omega

theorem rectangle_gain (best : Dominates c k J) (hk : 5 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) (hr : r ≤ k+u.length)
    (no : ∀ t ∈ u, ¬ Emb t (two c y)) (hy : Long r y) :
    2^(2^(r-3)) ≤ J := by
  let b := u.take (r-k)
  have hb : Run sz Emb k b := by
    have e : Run sz Emb k (b++u.drop (r-k)) := by rw [List.take_append_drop]; exact h
    exact e.split.1
  have bs : b ⊆ u := List.take_subset _ _
  have len : b.length = r-k := by
    unfold b; rw [List.length_take,Nat.min_eq_left (by omega)]
  have size (t) (ht : t ∈ b) : sz t ≤ r := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    have := (Run.iff_indices.mp hb).1 i hi
    omega
  obtain ⟨f,cost',ord,back⟩ := rectangle hy
  obtain ⟨l,hl,eq⟩ := lower2 (show 5 ≤ k+b.length by omega)
  let g := fun p => two c (f p)
  have hg : Run sz Emb (k+b.length) (l.map g) := hl.map g
    (by intro p _; unfold g; rw [size_two,cost',cost2]; omega)
    (fun _ _ _ _ he => ord _ _ (two_iff.mp he))
  have cross (t) (ht : t ∈ b) (s) (hs : s ∈ l.map g) : ¬ Emb t s := by
    obtain ⟨x,rfl⟩ := hu _ (bs ht)
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hs
    have st := size _ ht
    rw [size_two] at st
    exact fun e => no _ (bs ht) (two_iff.mpr (back p x (by omega) (two_iff.mp e)))
  have all : All (Two c) (b++l.map g) := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hu _ (bs ht)
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp ht; exact ⟨_,rfl⟩
  apply Nat.le_trans _ (gain best (by omega) (hb.append hg cross) all)
  apply exp_mono
  have := exp_mono (show r-3 ≤ k+b.length-5+2 by omega)
  rw [List.length_append,List.length_map]; omega

/-- Trim a two-fork comb to any requested number of unary vertices. -/
private def shrink (y : Pt) (i : Nat) : Pt :=
  pt (min (y 0) i) (min (y 1) (i-y 0),i-y 0-y 1)

private theorem shrink_spec (y : Pt) (i : Nat) (h : i ≤ vol y) :
    Dom (shrink y i) y ∧ vol (shrink y i) = i := by
  unfold vol at h
  constructor
  · intro a
    rcases axes a with rfl|rfl|rfl
    · exact Nat.min_le_left _ _
    · exact Nat.min_le_left _ _
    · change i-y 0-y 1 ≤ y 2; omega
  · simp only [shrink,pt_vol]; omega

theorem shrink_gain (best : Dominates c k J) (hk : 5 ≤ k) (h : Run sz Emb k u)
    (hu : All (Two c) u) (hv : v = k+u.length)
    (no : ∀ t ∈ u, ¬ Emb t (two c y)) (hy : v < sz (two c y)) :
    2^(2*v-4) ≤ J := by
  rw [size_two] at hy
  let f := fun i => two c (shrink y i)
  have spec (i : Nat) (hi : i ≤ v-5) : sz (f i) = 5+i ∧ Emb (f i) (two c y) := by
    obtain ⟨hd,he⟩ := shrink_spec y i (by omega)
    exact ⟨by rw [show f i = two c (shrink y i) by rfl,size_two,he],two_iff.mpr hd⟩
  have bad (i j) (lt : j < i) (hi : i ≤ v-5) (e : Emb (f i) (f j)) : False := by
    have h' := (two_iff.mp e).vol_le
    rw [(shrink_spec y i (by omega)).2,(shrink_spec y j (by omega)).2] at h'
    omega
  obtain ⟨l,hl,eq,m⟩ := descent (w := sz) (r := Emb) (p := k+u.length) (v-5) f
    (fun i hi => by rw [(spec i hi).1]; omega) bad
  have cross (t) (ht : t ∈ u) (s) (hs : s ∈ l) : ¬ Emb t s := by
    obtain ⟨i,hi,rfl⟩ := m _ hs
    exact fun e => no t ht (e.trans (spec i hi).2)
  have all : All (Two c) (u++l) := by
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hu _ ht
    · obtain ⟨i,_,rfl⟩ := m _ ht; exact ⟨_,rfl⟩
  apply Nat.le_trans _ (gain best (by omega) (h.append hl cross) all)
  apply exp_mono
  rw [List.length_append]; omega

end Tree3.Comb

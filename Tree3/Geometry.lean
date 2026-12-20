import Tree3.Potential
import Tree3.Segment

namespace Tree3.Grid

abbrev Axis := Fin 3
abbrev Pt := Axis → Nat
abbrev Cut := Axis × Nat
abbrev Ray := Cut × Cut

def vol (a : Pt) := a 0 + a 1 + a 2
def Dom (a b : Pt) := ∀ i, a i ≤ b i
def meet (a b : Pt) : Pt := fun i => min (a i) (b i)
def cost (G : Nat) (a : Pt) := G + vol a

variable {a b x y : Pt}

theorem Dom.refl (a : Pt) : Dom a a := fun _ => Nat.le_refl _
theorem Dom.trans (h : Dom a b) (k : Dom b x) : Dom a x := fun i => Nat.le_trans (h i) (k i)
theorem Dom.vol_le (h : Dom a b) : vol a ≤ vol b :=
  Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)
theorem meet_left (a x : Pt) : Dom (meet a x) a := fun _ => Nat.min_le_left _ _
theorem meet_right (a x : Pt) : Dom (meet a x) x := fun _ => Nat.min_le_right _ _
theorem dom_meet (h : Dom a b) (k : Dom a x) : Dom a (meet b x) :=
  fun i => Nat.le_min.mpr ⟨h i,k i⟩

theorem axes : ∀ i : Axis, i = 0 ∨ i = 1 ∨ i = 2 := by decide

theorem Dom.delta (h : Dom a x) (i : Axis) : x i + vol a ≤ a i + vol x := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  unfold vol
  rcases axes i with rfl|rfl|rfl <;> omega

theorem meet_lt (h : ¬Dom a x) : vol (meet a x) < vol a := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp h
  have h' := (meet_left a x).delta i
  have h'' := meet_right a x i
  omega

def partCuts (i : Axis) (a b : Pt) : List Cut :=
  (List.range (b i - a i)).map fun t => (i,a i+t)

def cuts (a b : Pt) := partCuts 0 a b ++ partCuts 1 a b ++ partCuts 2 a b

theorem cut_length (h : Dom a b) : (cuts a b).length = vol b - vol a := by
  simp [cuts,partCuts,vol]
  have := h 0; have := h 1; have := h 2
  omega

theorem cut_mem (i : Axis) (v : Nat) (lo : a i ≤ v) (hi : v < b i) :
    (i,v) ∈ cuts a b := by
  have h : (i,v) ∈ partCuts i a b :=
    List.mem_map.mpr ⟨v-a i,List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le lo]⟩
  rcases axes i with rfl|rfl|rfl <;> simp [cuts,h]

def pairs {α β : Type} (l : List α) (r : List β) := l.flatMap fun x => r.map (x,·)
theorem pairs_len {α β : Type} (l : List α) (r : List β) :
    (pairs l r).length = l.length*r.length := by
  induction l with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem pairs_mem {α β : Type} {l : List α} {r : List β} {a : α} {b : β}
    (ha : a ∈ l) (hb : b ∈ r) : (a,b) ∈ pairs l r :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

def hit (r : Ray) (y : Pt) :=
  r.1.1 ≠ r.2.1 ∧ y r.1.1 = r.1.2 ∧ y r.2.1 = r.2.2
def onRay (rs : List Ray) (y : Pt) := ∃ r ∈ rs, hit r y

def face (f : Axis) (b y : Pt) := y f = b f ∧ ¬ Dom b y
def faceRays (a b : Pt) (f : Axis) : List Ray :=
  (cuts a b).map fun u => ((f,b f),u)

theorem face_hits {f : Axis} (ha : Dom a y) (hf : face f b y) : onRay (faceRays a b f) y := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp hf.2
  refine ⟨((f,b f),(i,y i)),List.mem_map.mpr ⟨_,cut_mem i _ (ha i) (by omega),rfl⟩,
    ?_,hf.1,rfl⟩
  intro e
  change f = i at e
  subst i
  exact hi (Nat.le_of_eq hf.1.symm)

/-- Each point newly outside the main region determines two distinct cuts.
They correspond to a lowered coordinate and a coordinate blocking x ≤ y. -/
theorem crossing (old : ¬ Dom a y) (new : Dom (meet a x) y) (free : ¬ Dom x y) :
    ∃ i j : Axis, (i,y i) ∈ cuts (meet a x) a ∧ (j,y j) ∈ cuts (meet a x) x ∧
      i ≠ j ∧ x i < a i ∧ y i < a i ∧ y j < x j := by
  obtain ⟨i,hi⟩ := Classical.not_forall.mp old
  obtain ⟨j,hj⟩ := Classical.not_forall.mp free
  have ll := new i
  change min (a i) (x i) ≤ y i at ll
  refine ⟨i,j,cut_mem _ _ (new i) (by omega),cut_mem _ _ (new j) (by omega),
    ?_,by omega,by omega,by omega⟩
  rintro rfl
  omega

def newRays (a x : Pt) := pairs (cuts (meet a x) a) (cuts (meet a x) x)

theorem crossing_ray (old : ¬ Dom a y) (new : Dom (meet a x) y) (free : ¬ Dom x y) :
    onRay (newRays a x) y := by
  obtain ⟨i,j,hi,hj,ne,_⟩ := crossing old new free
  exact ⟨_,pairs_mem hi hj,ne,rfl,rfl⟩

theorem newRays_length (a x : Pt) : (newRays a x).length =
    (vol a - vol (meet a x)) * (vol x - vol (meet a x)) := by
  rw [newRays,pairs_len,cut_length (meet_left _ _),cut_length (meet_right _ _)]

/-- With just one lost cut all newly uncovered points lie in one face. -/
theorem single_face (h : vol a - vol (meet a x) = 1) :
    ∃ f, x f = meet a x f ∧ ∀ y, ¬ Dom a y → Dom (meet a x) y → ¬ Dom x y → face f x y := by
  have no : ¬ Dom a x := by
    intro e
    have h' : meet a x = a := funext fun i => Nat.min_eq_left (e i)
    rw [h'] at h; omega
  obtain ⟨i,hi⟩ := Classical.not_forall.mp no
  have lo : meet a x i = x i := Nat.min_eq_right (by omega)
  have hc := cut_mem (a := meet a x) (b := a) i (x i) (by omega) (by omega)
  obtain ⟨u,hu⟩ := List.length_eq_one_iff.mp
    ((cut_length (meet_left a x)).trans h)
  refine ⟨i,lo.symm,?_⟩
  intro y ho hn hy
  obtain ⟨j,_,hj,_⟩ := crossing ho hn hy
  rw [hu,List.mem_singleton] at hc hj
  have he := hj.trans hc.symm
  obtain ⟨rfl,hv⟩ := Prod.mk.inj he
  exact ⟨hv,hy⟩

def fill (a : Pt) (r : Ray) (t : Nat) : Pt := fun i =>
  if i = r.1.1 then r.1.2 else if i = r.2.1 then r.2.2 else a i + t

private theorem three_axes : ∀ i j k l : Axis,
    i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → l = k := by decide

theorem fill_eq {r : Ray} {k : Axis} (hr : hit r y)
    (hi : k ≠ r.1.1) (hj : k ≠ r.2.1) (hk : a k ≤ y k) :
    fill a r (y k - a k) = y := by
  funext l
  unfold fill
  split
  · rename_i e; exact e.symm ▸ hr.2.1.symm
  · split
    · rename_i e; exact e.symm ▸ hr.2.2.symm
    · rename_i h1 h2
      rw [three_axes _ _ _ _ hr.1 hi hj h1 h2,Nat.add_sub_of_le hk]

theorem ray_remainder {r : Ray} {n : Nat} (ha : Dom a x) (hx : vol x ≤ vol a + n)
    (hr : hit r x) (hb : Dom a y) (hy : hit r y) (free : ¬ Dom x y) :
    y ∈ (List.range n).map (fill a r) := by
  obtain ⟨k,hk⟩ := Classical.not_forall.mp free
  have := ha.delta k
  have := hb k
  refine List.mem_map.mpr ⟨y k-a k,List.mem_range.mpr (by omega),fill_eq hy ?_ ?_ (hb k)⟩
  · intro e; rw [e,hr.2.1,hy.2.1] at hk; omega
  · intro e; rw [e,hr.2.2,hy.2.2] at hk; omega

theorem face_remainder {f : Axis} (hf : face f b x) (hy : face f b y)
    (hn : Dom (meet b x) y) (free : ¬ Dom x y) :
    y ∈ (newRays b x).map (fun r => fill b r 0) := by
  obtain ⟨i,j,hi,hj,ne,_,a,c⟩ := crossing hy.2 hn free
  have if' : f ≠ i := by intro e; subst i; rw [hy.1] at a; omega
  have jf' : f ≠ j := by intro e; subst j; rw [hy.1,hf.1] at c; omega
  have eq := fill_eq (a := b) (y := y) (r := ((i,y i),(j,y j))) ⟨ne,rfl,rfl⟩
    if' jf' (Nat.le_of_eq hy.1.symm)
  rw [hy.1,Nat.sub_self] at eq
  exact List.mem_map.mpr ⟨_,pairs_mem hi hj,eq⟩
end Tree3.Grid

import Tree3.Cover

namespace Tree3.Grid

abbrev Pair := Nat × Nat
def cost1 (G x : Nat) := G+x
def cost2 (G : Nat) (x : Pair) := G+x.1+x.2
def dom2 (x y : Pair) := x.1 ≤ y.1 ∧ x.2 ≤ y.2
def pt (i : Nat) (x : Pair) : Pt := fun k => if k = 0 then i else if k = 1 then x.1 else x.2

theorem pt_vol (i : Nat) (x : Pair) : vol (pt i x) = i+x.1+x.2 := rfl
theorem pt_dom {i j : Nat} {x y : Pair} : Dom (pt i x) (pt j y) ↔ i ≤ j ∧ dom2 x y := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2⟩
  · intro h k
    rcases axes k with rfl|rfl|rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

variable {p G : Nat}

theorem upper3 {l : List Pt} (hp : G ≤ p) (h : Run (cost G) Dom p l) :
    p+l.length+3 ≤ G+tower (p-G+2) := by
  cases l with
  | nil =>
    have := iter_lower (p-G) 4
    rw [show 4 = tower 2 from rfl,iter_tower] at this
    have : tower 2 = 4 := rfl
    simp only [List.length_nil]; omega
  | cons x l =>
    obtain ⟨hx,hf,k⟩ := h.uncons
    unfold cost at hx
    let d := p-G-vol x
    have hd : p = G+vol x+d := by unfold d; omega
    have bill : Bill x (d+1) l (rough 0 (d+1) 0) :=
      .coarse [] [] (fun y hy ha => False.elim (hf y hy ha))
    have fin := finish k bill (by omega) (by omega)
    have init : rough 0 (d+1) 0 ≤ iter d (tower 2) := by
      have := iter_lower d 4
      rw [show tower 2 = 4 from rfl]
      simp [rough]; omega
    have lb := iter_mono (vol x) init
    rw [← iter_add,iter_tower,show vol x+d+2 = p-G+2 by omega] at lb
    rw [List.length_cons]; omega

theorem upper2 {l : List Pair} (hp : G ≤ p) (h : Run (cost2 G) dom2 p l) :
    p+l.length+3 ≤ G+2^(p-G+2) := by
  cases l with
  | nil =>
    rw [Nat.pow_add,List.length_nil]
    have : p-G < 2^(p-G) := Nat.lt_two_pow_self
    omega
  | cons x l =>
    obtain ⟨hx,hf,k⟩ := h.uncons
    let a : Pt := fun _ => 0
    have ha : vol a = 0 := rfl
    have h' : Run (cost G) Dom (p+1) (l.map (pt 0)) :=
      k.map _ (by intro y _; simp [cost,cost2,pt_vol,Nat.add_assoc])
        (fun _ _ _ _ h => (pt_dom.mp h).2)
    have he : vol (pt 0 x)-vol a ≤ p-G := by
      rw [ha,pt_vol]; unfold cost2 at hx; omega
    have b : Bill a (p-G+1) (l.map (pt 0)) (fine (vol (pt 0 x)-vol a) (p-G+1) 0) := by
      refine .precise 0 (pt 0 x) [] (fun _ => Nat.zero_le _) rfl (by omega) ?_
      intro y hy _
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact .inl ⟨rfl,fun e => hf _ ht (pt_dom.mp e).2⟩
    have fin := finish h' b (by omega) (by omega)
    rw [List.length_map,ha,iter] at fin
    rw [ha] at he
    have lb := fine_start (e := 0) he
    rw [List.length_cons,Nat.pow_add]
    omega

theorem upper1 {l : List Nat} (hp : G ≤ p) (h : Run (cost1 G) (· ≤ ·) p l) :
    p+l.length+G ≤ 2*p+1 := by
  have bounded {b : Nat} {l : List Nat} (h : l.Pairwise (fun a b => ¬a ≤ b))
      (hb : ∀ x ∈ l, x < b) : l.length ≤ b := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨a,t⟩ := List.pairwise_cons.mp h
      have := ih (b := x) t (fun y hy => Nat.lt_of_not_ge (a y hy))
      have := hb x (by simp)
      rw [List.length_cons]; omega
  cases l with
  | nil => simp; omega
  | cons x l =>
    obtain ⟨c,f,k⟩ := h.uncons
    have := bounded (b := x) k.pairwise (fun y hy => Nat.lt_of_not_ge (f y hy))
    unfold cost1 at c; rw [List.length_cons]; omega

theorem descent {α : Type} {r : α → α → Prop} {w : α → Nat}
    (n : Nat) (f : Nat → α) (h : ∀ i, i ≤ n → w (f i) ≤ p)
    (d : ∀ i j, j < i → i ≤ n → ¬ r (f i) (f j)) :
    ∃ l, Run w r p l ∧ l.length = n+1 ∧ ∀ y ∈ l, ∃ i, i ≤ n ∧ y = f i := by
  induction n with
  | zero =>
    refine ⟨[f 0],.cons (h 0 (by omega)) (by simp) .nil,rfl,?_⟩
    intro y hy; exact ⟨0,Nat.le_refl _,List.mem_singleton.mp hy⟩
  | succ n ih =>
    obtain ⟨l,hl,he,hm⟩ := ih (fun i hi => h i (by omega)) (fun i j hij hi => d i j hij (by omega))
    refine ⟨f (n+1)::l,.cons (h _ (Nat.le_refl _)) ?_ (hl.weaken (by omega)),by simp [he],?_⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := hm _ hy
      exact d _ _ (by omega) (by omega)
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨_,Nat.le_refl _,rfl⟩
      · obtain ⟨i,hi,rfl⟩ := hm _ hy
        exact ⟨i,by omega,rfl⟩

theorem lower1 (hp : G ≤ p) :
    ∃ l, Run (cost1 G) (· ≤ ·) p l ∧ p+l.length+G = 2*p+1 := by
  obtain ⟨l,hl,he,_⟩ := descent (w := cost1 G) (r := (· ≤ ·)) (p := p) (p-G) id
    (by simp [cost1]; omega) (by simp; omega)
  exact ⟨l,hl,by omega⟩

/-- Stack d+1 decreasing layers. The next starting slack depends only on the
slack of the previous layer, so the same induction covers both dimensions. -/
private theorem stack {α : Type} {r : α → α → Prop} {w : α → Nat}
    (level : α → Nat) (ordered : ∀ x y, r x y → level x ≤ level y)
    (F : Nat → Nat → Nat) (step : ∀ d z, F (d+1) z = F d (F 1 z))
    (row : ∀ i j, G+i ≤ j → ∃ l, Run w r j l ∧
      j+l.length+3 = G+i+F 1 (j-G-i+2) ∧ ∀ x ∈ l, level x = i)
    (d : Nat) (hp : G+d ≤ p) :
    ∃ l, Run w r p l ∧ p+l.length+3 = G+F (d+1) (p-G-d+2) ∧ ∀ x ∈ l, level x ≤ d := by
  induction d generalizing p with
  | zero =>
    obtain ⟨l,hl,he,hm⟩ := row 0 p hp
    exact ⟨l,hl,he,fun x hx => Nat.le_of_eq (hm x hx)⟩
  | succ d ih =>
    obtain ⟨l,hl,he,hm⟩ := row (d+1) p hp
    obtain ⟨t,ht,et,mt⟩ := ih (p := p+l.length) (by omega)
    refine ⟨l++t,hl.append ht ?_,?_,?_⟩
    · intro x hx y hy hr
      have := ordered x y hr; have := hm x hx; have := mt y hy; omega
    · rw [List.length_append,← Nat.add_assoc,et,step (d+1)]
      rw [show p+l.length-G-d+2 = F 1 (p-G-(d+1)+2) by omega]
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact Nat.le_of_eq (hm _ h)
      · exact Nat.le_trans (mt _ h) (by omega)

theorem lower2 (hp : G ≤ p) :
    ∃ l, Run (cost2 G) dom2 p l ∧ p+l.length+3 = G+2^(p-G+2) := by
  have row (i j : Nat) (h : G+i ≤ j) : ∃ l, Run (cost2 G) dom2 j l ∧
      j+l.length+3 = G+i+2^1*(j-G-i+2) ∧ ∀ x ∈ l, x.1 = i := by
    obtain ⟨l,hl,he⟩ := lower1 h
    refine ⟨l.map (i,·),hl.map _ (fun _ _ => Nat.le_refl _) (fun _ _ _ _ h => h.2),
      by rw [List.length_map]; omega,?_⟩
    intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨l,hl,he,_⟩ := stack (r := dom2) Prod.fst (fun _ _ h => h.1)
    (fun d z => 2^d*z) (by intro d z; rw [Nat.pow_succ,Nat.mul_assoc])
    row (p-G) (p := p) (by omega)
  refine ⟨l,hl,?_⟩
  rw [he,Nat.sub_self,Nat.pow_succ 2 (p-G+1)]

theorem lower3 (hp : G ≤ p) :
    ∃ l, Run (cost G) Dom p l ∧ p+l.length+3 = G+tower (p-G+2) := by
  have row (i j : Nat) (h : G+i ≤ j) : ∃ l, Run (cost G) Dom j l ∧
      j+l.length+3 = G+i+iter 1 (j-G-i+2) ∧ ∀ x ∈ l, x 0 = i := by
    obtain ⟨l,hl,he⟩ := lower2 h
    refine ⟨l.map (pt i),hl.map _ (by intro y _; simp [cost,pt_vol,cost2,Nat.add_assoc])
      (fun _ _ _ _ h => (pt_dom.mp h).2),?_,?_⟩
    · rw [List.length_map,he,Nat.sub_add_eq]; rfl
    · intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  obtain ⟨l,hl,he,_⟩ := stack (r := Dom) (fun x => x 0) (fun _ _ h => h 0)
    iter (fun _ _ => rfl) row (p-G) (p := p) (by omega)
  refine ⟨l,hl,?_⟩
  rw [he,Nat.sub_self,show 0+2 = tower 1 by rfl,iter_tower]

end Tree3.Grid

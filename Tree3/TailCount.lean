import Tree3.Layers
namespace Tree3.Comb
open Grid

variable {c : Color} {a : RT} {r v : Nat} {x y : Pt}

/-- Two long gaps anywhere on the spine. -/
def Long (r : Nat) (x : Pt) :=
  (r ≤ x 0 ∧ r ≤ x 1) ∨ (r ≤ x 0 ∧ r ≤ x 2) ∨ (r ≤ x 1 ∧ r ≤ x 2)

theorem fit (ha : Q c a) (hv : sz a ≤ v) (h : Long v x) : Emb a (two c x) := by
  obtain ⟨p,he,hs⟩ := Q_extend ha
  apply he.trans
  apply one_two
  unfold Long at h
  omega

def slot (c : Color) (r : Ray) (t : RT) := ∃ x, t = two c x ∧ hit r x

private theorem hit_order {l : Ray} (hx : hit l x) (hy : hit l y)
    (le : vol x ≤ vol y) : Dom x y := by
  obtain ⟨ne,h1,h2⟩ := hx
  have h := h1.trans hy.2.1.symm
  have k := h2.trans hy.2.2.symm
  unfold vol at le
  intro i
  by_cases hi : i = l.1.1
  · simp [hi,h]
  by_cases hj : i = l.2.1
  · simp [hj,k]
  have all : ∀ m, m = l.1.1 ∨ m = l.2.1 ∨ m = i := by
    exact fun m => (show ∀ a b c m : Axis, a ≠ b → c ≠ a → c ≠ b →
      m = a ∨ m = b ∨ m = c by decide) _ _ _ m ne hi hj
  have e (m : Axis) : m = i ∨ x m = y m := by
    rcases all m with eq|eq|eq
    · rw [eq]; exact .inr h
    · rw [eq]; exact .inr k
    · exact .inl eq
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  rcases axes i with rfl|rfl|rfl <;> simp at e0 e1 e2 <;> omega

theorem slot_chain (c : Color) (l : Ray) : Chain (slot c l) := by
  rintro _ ⟨x,rfl,hx⟩ _ ⟨y,rfl,hy⟩ le
  rw [size_two,size_two] at le
  exact two_iff.mpr (hit_order hx hy (by omega))

def slots (c : Color) (r : Nat) :=
  let l := cuts (fun _ => 0) (fun _ => r)
  (pairs l l).map (slot c)

private theorem slots_len (c : Color) (r : Nat) :
    (slots c r).length = 9*r*r := by
  unfold slots
  simp only [List.length_map,pairs_len,cut_length (show Dom (fun _ => 0) (fun _ => r)
    from fun _ => Nat.zero_le _),vol]
  grind

private theorem short_slot (c : Color) (h : ¬ Long r x) :
    ∃ S ∈ slots c r, S (two c x) := by
  have pair : ∃ i j : Axis, i ≠ j ∧ x i < r ∧ x j < r := by
    unfold Long at h
    by_cases hx : x 0 < r
    · by_cases hy : x 1 < r
      · exact ⟨0,1,by decide,hx,hy⟩
      · exact ⟨0,2,by decide,hx,by omega⟩
    · exact ⟨1,2,by decide,by omega,by omega⟩
  obtain ⟨i,j,ne,hi,hj⟩ := pair
  have mem (k) (hk : x k < r) : (k,x k) ∈ cuts (fun _ => 0) (fun _ => r) :=
    cut_mem _ _ (Nat.zero_le _) hk
  exact ⟨_,List.mem_map.mpr ⟨_,pairs_mem (mem i hi) (mem j hj),rfl⟩,x,rfl,ne,rfl,rfl⟩

private def row (c : Color) (i : Nat) (t : RT) := ∃ j, t = one c (i,j)
private def col (c : Color) (j : Nat) (t : RT) := ∃ i, t = one c (i,j)
def lines (c : Color) (p : Pair) :=
  Line c :: ((List.range p.1).map (row c) ++ (List.range p.2).map (col c))

theorem lines_chain (c : Color) (p : Pair) : ∀ S ∈ lines c p, Chain S := by
  intro S hs
  simp only [lines,List.mem_cons,List.mem_append,List.mem_map] at hs
  rcases hs with rfl|⟨i,_,rfl⟩|⟨i,_,rfl⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    rw [size_line,size_line] at le
    exact line_iff.mpr (by omega)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    simp only [size_one] at le
    exact one_iff.mpr ⟨Nat.le_refl _,by dsimp; omega⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ le
    simp only [size_one] at le
    exact one_iff.mpr ⟨by dsimp; omega,Nat.le_refl _⟩

theorem lines_cover {p : Pair} (h : Q c a) (no : ¬ Emb (one c p) a) :
    ∃ S ∈ lines c p, S a := by
  rcases h with ⟨q,rfl⟩|ha
  · have b : ¬ (p.1 ≤ q.1 ∧ p.2 ≤ q.2) := fun e => no (one_iff.mpr e)
    by_cases e : q.1 < p.1
    · exact ⟨row c q.1,List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.mpr ⟨_,List.mem_range.mpr e,rfl⟩)),q.2,rfl⟩
    · exact ⟨col c q.2,List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_,List.mem_range.mpr (by omega),rfl⟩)),q.1,rfl⟩
  · exact ⟨Line c,List.mem_cons_self,ha⟩

theorem tail_count {l : List RT} (ha : Q c a) (h : Run sz Emb v (a::l))
    (hl : All (K c) l) (hs : ∀ x, two c x ∈ l → ¬ Long r x) :
    v+1+l.length ≤ (v+1)*2^(9*r*r+v+1) := by
  obtain ⟨ca,avoid,k⟩ := h.uncons
  obtain ⟨p,hp,bp⟩ := Q_extend ha
  let cs := slots c r ++ lines c p
  have valid (S) (hS : S ∈ cs) : Chain S := by
    rcases List.mem_append.mp hS with hS|hS
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hS; exact slot_chain _ _
    · exact lines_chain _ _ _ hS
  have covered (b) (hb : b ∈ l) : b ∈ ([] : List RT) ∨ ∃ S ∈ cs, S b := by
    right
    rcases hl _ hb with ⟨x,rfl⟩|hq
    · obtain ⟨S,hS,he⟩ := short_slot c (hs _ hb)
      exact ⟨_,List.mem_append_left _ hS,he⟩
    · obtain ⟨S,hS,he⟩ := lines_cover (p := p) hq (fun h => avoid _ hb (hp.trans h))
      exact ⟨_,List.mem_append_right _ hS,he⟩
  have len : cs.length ≤ 9*r*r+v+1 := by
    simp only [cs,List.length_append,slots_len,lines,List.length_cons,List.length_map,
      List.length_range]; omega
  have bound := chains_bound k cs valid [] covered
  rw [List.length_nil,Nat.add_zero,Nat.mul_comm] at bound
  exact Nat.le_trans bound (Nat.mul_le_mul_left _ (exp_mono len))

end Tree3.Comb

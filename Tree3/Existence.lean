import Tree3.Tree

namespace Tree3

/-- Only indices 0 through n-1 are constrained. The first tree costs at most p. -/
def BadAt (p n : Nat) (x : Nat → RT) : Prop :=
  (∀ i, i < n → sz (x i) ≤ p+i) ∧
  (∀ i j, i < j → j < n → ¬ Emb (x i) (x j))

def Reach (n : Nat) := ∃ x, BadAt 1 n x

def IsTREE3 (N : Nat) := Reach N ∧ ∀ n, Reach n → n ≤ N

theorem reach_zero : Reach 0 :=
  ⟨fun _ => .node 0 [],fun _ h => by omega,fun _ _ _ h => by omega⟩

private def OpenAt (k : Nat) (x : Nat → RT) :=
  ∀ b, ∃ n, b < n ∧ ∃ y, BadAt 1 n y ∧ Agree k x y

/-- Finite branching makes some child of every unbounded prefix unbounded. -/
private theorem extend_open (k : Nat) (x : Nat → RT) (hx : OpenAt k x) :
    ∃ z, OpenAt (k+1) z ∧ Agree k x z := by
  classical
  apply Classical.byContradiction
  intro fail
  let P (t : RT) (n : Nat) := ∃ y, BadAt 1 n y ∧ Agree k x y ∧ y k = t
  have bounded (t : RT) (_ : t ∈ pool (1+k)) : ∃ b, ∀ n, P t n → n ≤ b := by
    let z (i : Nat) := if i = k then t else x i
    have hz : Agree k x z := by intro i hi; simp [z,Nat.ne_of_lt hi]
    apply Classical.byContradiction
    intro no
    apply fail
    refine ⟨z,?_,hz⟩
    intro b
    have ex : ∃ n, b < n ∧ P t n := by
      apply Classical.byContradiction
      exact fun e => no ⟨b,fun n hn => Nat.le_of_not_gt fun h => e ⟨n,h,hn⟩⟩
    obtain ⟨n,hn,y,hy,ha,ht⟩ := ex
    refine ⟨n,hn,y,hy,?_⟩
    intro i hi
    by_cases e : i = k
    · simp [z,e,ht]
    · simp [z,e,ha i (by omega)]
  obtain ⟨b,hb⟩ := uniform_bound _ P bounded
  obtain ⟨n,hn,y,hy,ha⟩ := hx (b+k)
  have := hb _ (mem_pool (hy.1 k (by omega))) n ⟨y,hy,ha,rfl⟩
  omega

theorem lengths_bounded : ∃ b, ∀ n, Reach n → n ≤ b := by
  classical
  apply Classical.byContradiction
  intro h
  have start : ∃ x, OpenAt 0 x := by
    refine ⟨fun _ => .node 0 [],?_⟩
    intro b
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨b,?_⟩
    rintro n ⟨y,hy⟩
    exact Nat.le_of_not_gt fun hn => no ⟨n,hn,y,hy,by intro i hi; omega⟩
  obtain ⟨x,hx⟩ := branches OpenAt start extend_open
  apply kruskal x
  refine ⟨fun _ => trivial,?_⟩
  intro i j hij
  obtain ⟨z,hz,ha⟩ := hx (j+1)
  obtain ⟨n,hn,y,hy,he⟩ := hz j
  rw [← ha i (by omega),← ha j (by omega),he i (by omega),he j (by omega)]
  exact hy.2 _ _ hij hn

theorem exists_tree3 : ∃ N, IsTREE3 N := by
  obtain ⟨b,hb,hmin⟩ := least_witness (fun b => ∀ n, Reach n → n ≤ b) lengths_bounded
  refine ⟨b,?_,hb⟩
  cases b with
  | zero => exact reach_zero
  | succ b =>
    apply Classical.byContradiction
    intro h
    apply Nat.not_succ_le_self b
    apply hmin b
    intro n hn
    have hne : n ≠ b+1 := by intro e; exact h (e ▸ hn)
    have := hb n hn
    omega

noncomputable def TREE3 := exists_tree3.choose

theorem tree3_spec : IsTREE3 TREE3 := exists_tree3.choose_spec

theorem IsTREE3.unique {n m : Nat} (hn : IsTREE3 n) (hm : IsTREE3 m) : n = m :=
  Nat.le_antisymm (hm.2 _ hn.1) (hn.2 _ hm.1)

end Tree3

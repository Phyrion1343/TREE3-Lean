import Tree3.Rank

namespace Tree3.Binary
open RT Comb

def Rank (r : Nat) (t : RT) := Tall r t ∧ ¬ Tall (r+1) t

variable {c : Color} {x y a b : RT} {i j n : Nat}

theorem tall_pair (ha : Tall i a) (hb : Tall i b) : Tall (i+1) (pair c a b) :=
  .joint 0 1 (show (0 : Fin 2) ≠ 1 by decide) ha hb

theorem tall_cases (h : Tall (n+1) (pair c a b)) :
    Tall (n+1) a ∨ Tall (n+1) b ∨ (Tall n a ∧ Tall n b) := by
  cases h with
  | down h sub =>
    change _ ∈ [a,b] at h
    simp at h; rcases h with rfl|rfl
    · exact .inl sub
    · exact .inr (.inl sub)
  | joint i j ne u v =>
    have cc : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases cc i with rfl|rfl <;> rcases cc j with rfl|rfl
    · exact False.elim (ne rfl)
    · exact .inr (.inr ⟨u,v⟩)
    · exact .inr (.inr ⟨v,u⟩)
    · exact False.elim (ne rfl)

theorem rank_pair (ha : Rank i a) (hb : Rank i b) : Rank (i+1) (pair c a b) := by
  refine ⟨tall_pair ha.1 hb.1,?_⟩
  intro h
  rcases tall_cases h with h|h|h
  · exact ha.2 (h.lower _ (by omega))
  · exact hb.2 (h.lower _ (by omega))
  · exact ha.2 h.1

theorem rank_side (ha : ¬ Tall i a) (hb : Rank i b) : Rank i (pair c a b) := by
  refine ⟨hb.1.mono (pair_r _ _ _),?_⟩
  intro h
  rcases tall_cases h with h|h|h
  · exact ha (h.lower _ (by omega))
  · exact hb.2 h
  · exact ha h.1

theorem rank_up (h : Rank i x) : Rank i (up c x) := by
  refine ⟨h.1.mono (sub_up _ _),?_⟩
  intro e
  cases e with
  | down m e =>
    simp [kids,up] at m
    exact h.2 (m ▸ e)
  | joint j k ne _ _ => exact ne ((show ∀ j k : Fin 1, j = k by decide) j k)

theorem rank_wrap (n : Nat) (h : Rank i x) : Rank i (wrap c n x) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact rank_up ih

theorem rank_perfect (c : Color) (n : Nat) : Rank n (perfect c n) := by
  induction n with
  | zero =>
    refine ⟨.zero _,?_⟩
    intro e
    cases e with
    | down m _ => simp [perfect,leaf,kids] at m
    | joint i _ _ _ _ => exact Fin.elim0 i
  | succ _ ih => exact rank_pair ih ih

theorem size_pair (c : Color) (x y : RT) : sz (pair c x y) = sz x + sz y + 1 := by
  simp only [pair,sz,forestSize,Nat.add_zero]

theorem size_perfect (c : Color) (n : Nat) : sz (perfect c n) + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [perfect,size_pair,Nat.pow_succ 2 (n+1)]; omega

theorem pair_cases (h : Emb (pair c x y) (pair c a b)) :
    Emb (pair c x y) a ∨ Emb (pair c x y) b ∨
      (Emb x a ∧ Emb y b) ∨ (Emb x b ∧ Emb y a) := by
  rcases Emb.node_iff.mp h with ⟨t,ht,he⟩|⟨_,f,inj,e⟩
  · simp at ht; rcases ht with rfl|rfl
    · exact .inl he
    · exact .inr (.inl he)
  · have cc : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    have ne : f 0 ≠ f 1 := fun he => absurd (inj he) (show (0 : Fin 2) ≠ 1 by decide)
    have l := e 0; have r := e 1
    rcases cc (f 0) with h0|h0 <;> rcases cc (f 1) with h1|h1
    · exact False.elim (ne (h0.trans h1.symm))
    · rw [h0] at l; rw [h1] at r; exact .inr (.inr (.inl ⟨l,r⟩))
    · rw [h0] at l; rw [h1] at r; exact .inr (.inr (.inr ⟨l,r⟩))
    · exact False.elim (ne (h0.trans h1.symm))

def table (c : Color) (n : Nat) : List RT → RT
  | [] => perfect c n
  | x::xs => pair c x (table c n xs)

def Light (n : Nat) (xs : List RT) := ∀ x ∈ xs, ¬ Tall n x

theorem table_rank {xs : List RT} (h : Light n xs) : Rank n (table c n xs) := by
  induction xs with
  | nil => exact rank_perfect _ _
  | cons x l ih =>
    exact rank_side (h _ (by simp)) (ih (fun _ hy => h _ (List.mem_cons_of_mem _ hy)))

theorem table_size (c : Color) (n : Nat) (l : List RT) :
    sz (table c n l) = sz (perfect c n) + l.length + forestSize l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [table,size_pair,ih,List.length_cons,forestSize]
    omega

theorem table_big (c : Color) (n : Nat) (x : RT) (l : List RT) :
    sz (perfect c n) < sz (table c n (x::l)) := by
  rw [table_size,List.length_cons]; omega

theorem table_step {xs ys : List RT} (hx : Light n xs) (hy : ¬ Tall n y)
    (he : Emb (table c n (x::xs)) (table c n (y::ys))) :
    Emb (table c n (x::xs)) (table c n ys) ∨
      (Emb x y ∧ Emb (table c n xs) (table c n ys)) := by
  have no : ¬ Emb (table c n xs) y := fun h => hy ((table_rank hx).1.mono h)
  rcases pair_cases he with h|h|h|h
  · exact False.elim (no ((pair_r _ _ _).trans h))
  · exact .inl h
  · exact .inr h
  · exact False.elim (no h.2)

/-- The table gives ordered subsequence matching despite unordered trees. -/
inductive Subseq (r : RT → RT → Prop) : List RT → List RT → Prop
  | nil {ys} : Subseq r [] ys
  | skip {x xs ys} : Subseq r xs ys → Subseq r xs (x::ys)
  | cons {x y xs ys} : r x y → Subseq r xs ys → Subseq r (x::xs) (y::ys)

theorem table_reflect {xs ys : List RT} (hx : Light n xs) (hy : Light n ys)
    (he : Emb (table c n xs) (table c n ys)) : Subseq Emb xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact False.elim (Nat.not_le_of_gt (table_big c n x xs) he.size_le)
  | cons y ys ih =>
    have hy' : Light n ys := fun _ hm => hy _ (List.mem_cons_of_mem _ hm)
    cases xs with
    | nil => exact .nil
    | cons x xs =>
      have hx' : Light n xs := fun _ hm => hx _ (List.mem_cons_of_mem _ hm)
      rcases table_step hx' (hy y (by simp)) he with e|⟨e1,e2⟩
      · exact .skip (ih hx hy' e)
      · exact .cons e1 (ih hx' hy' e2)

theorem Subseq.matches {r : RT → RT → Prop} {l m : List RT} (h : Subseq r l m) :
    Matches r l m := by
  induction h with
  | nil => exact .nil _
  | skip _ ih => exact ih.skip _
  | cons h _ ih => exact .cons h ih
end Tree3.Binary

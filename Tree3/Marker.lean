import Tree3.BinList
namespace Tree3.Binary
open RT Comb

variable {c : Color} {r m i j : Nat} {l t : List RT}

/-- A common marker construction for node colors and copy numbers. -/
def mark (c : Color) (r m i : Nat) := pair c (wrap c i (perfect c r))
  (wrap c (2*m-i) (perfect c r))

theorem mark_rank (c : Color) (r m i : Nat) : Rank (r+1) (mark c r m i) :=
  rank_pair (rank_wrap _ (rank_perfect _ _)) (rank_wrap _ (rank_perfect _ _))

theorem mark_size (c : Color) (r : Nat) (hi : i ≤ m) :
    sz (mark c r m i)+1 = 2^(r+2)+2*m := by
  rw [mark,size_pair,size_wrap,size_wrap,Nat.pow_succ _ (r+1)]
  have := size_perfect c r
  omega

theorem mark_inj (hi : i ≤ m) (hj : j ≤ m)
    (h : Emb (mark c r m i) (mark c r m j)) : i = j := by
  have non : ∀ k, ¬ Emb (mark c r m i) (wrap c k (perfect c r)) :=
    fun k e => (rank_wrap k (rank_perfect c r)).2 ((mark_rank _ _ _ _).1.mono e)
  rcases pair_cases h with e|e|⟨a,b⟩|⟨a,b⟩
  · exact False.elim (non _ e)
  · exact False.elim (non _ e)
  · have ha := a.size_le; have hb := b.size_le
    rw [size_wrap,size_wrap] at ha hb
    omega
  · have ha := a.size_le; have hb := b.size_le
    rw [size_wrap,size_wrap] at ha hb
    omega

theorem mark_not_list (hi : i ≤ 2) (hl : Light (r+1) l) :
    ¬ Emb (mark c (r+1) 2 i) (table c (r+2) l) := by
  intro e
  induction l with
  | nil =>
    have a := mark_size c (r+1) hi
    rw [show r+1+2 = (r+2)+1 by omega] at a
    have b := size_perfect c (r+2)
    have le : sz (mark c (r+1) 2 i) ≤ sz (perfect c (r+2)) := e.size_le
    omega
  | cons x xs ih =>
    have no := hl x (by simp)
    have left (k : Nat) : ¬ Emb (wrap c k (perfect c (r+1))) x :=
      fun h => no ((rank_wrap k (rank_perfect _ _)).1.mono h)
    rcases pair_cases e with e|e|⟨a,_⟩|⟨_,b⟩
    · exact left i ((pair_l _ _ _).trans e)
    · exact ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) e
    · exact left _ a
    · exact left _ b

def row (c : Color) (r : Nat) (a : Color) (l : List RT) :=
  pair c (mark c (r+1) 2 a.val) (table c (r+2) l)

def link (c : Color) (r : Nat) (a : Color) (l : List RT) (rest : RT) :=
  pair c (row c r a l) rest

theorem light_succ (h : Light r l) : Light (r+1) l :=
  fun _ hm he => h _ hm (he.lower _ (by omega))

theorem row_rank (c a : Color) (h : Light (r+1) l) : Rank (r+3) (row c r a l) :=
  rank_pair (mark_rank _ _ _ _) (table_rank (light_succ h))

theorem row_reflect {a b : Color} (hl : Light (r+1) l) (ht : Light (r+1) t)
    (h : Emb (row c r a l) (row c r b t)) : a = b ∧ Matches Emb l t := by
  have ra := (row_rank c a hl).1
  have ha : a.val ≤ 2 := by omega
  have hb : b.val ≤ 2 := by omega
  rcases pair_cases h with h|h|⟨em,et⟩|⟨em,_⟩
  · exact False.elim ((mark_rank _ _ _ _).2 (ra.mono h))
  · exact False.elim ((table_rank (light_succ ht)).2 (ra.mono h))
  · exact ⟨Fin.ext (mark_inj ha hb em),
      (table_reflect (light_succ hl) (light_succ ht) et).matches⟩
  · exact False.elim (mark_not_list ha ht em)

theorem link_rank {a : Color} {z : RT} (hl : Light (r+1) l) (hz : Rank (r+4) z) :
    Rank (r+4) (link c r a l z) := rank_side (row_rank _ _ hl).2 hz

theorem link_compare {a b : Color} {z w : RT} (hl : Light (r+1) l)
    (ht : Light (r+1) t) (hz : Rank (r+4) z)
    (h : Emb (link c r a l z) (link c r b t w)) :
    Emb (link c r a l z) w ∨ (a = b ∧ Matches Emb l t ∧ Emb z w) := by
  have no : ¬ Emb z (row c r b t) := fun e => (row_rank _ _ ht).2 (hz.1.mono e)
  rcases pair_cases h with h|h|⟨er,ez⟩|⟨_,ez⟩
  · exact False.elim (no ((pair_r _ _ _).trans h))
  · exact .inl h
  · have e := row_reflect hl ht er
    exact .inr ⟨e.1,e.2,ez⟩
  · exact False.elim (no ez)

theorem wrap_pure {x : RT} (h : Pure c x) (j : Nat) : Pure c (wrap c j x) := by
  induction j with
  | zero => exact h
  | succ _ ih => exact pure_up ih

theorem pure_perfect (c : Color) (r : Nat) : Pure c (perfect c r) := ⟨r,.refl _⟩
theorem pure_mark (c : Color) (r m i : Nat) : Pure c (mark c r m i) :=
  pure_pair (wrap_pure (pure_perfect _ _) _) (wrap_pure (pure_perfect _ _) _)

theorem link_pure {a : Color} {z : RT} (hl : All (Pure c) l) (hz : Pure c z) :
    Pure c (link c r a l z) := by
  apply pure_pair _ hz
  apply pure_pair (pure_mark _ _ _ _)
  induction l with
  | nil => exact pure_perfect _ _
  | cons b l ih =>
    exact pure_pair (hl _ (by simp)) (ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)))

theorem link_size (c : Color) (r : Nat) (a : Color) (l : List RT) (z : RT) :
    sz (link c r a l z) = sz z + forestSize l + l.length + 2^(r+4) + 4 := by
  rw [link,row,size_pair,size_pair,table_size]
  have h := mark_size c (r+1) (show a.val ≤ 2 by omega)
  have := size_perfect c (r+2)
  rw [show r+1+2 = r+3 by omega] at h
  have p : 2^(r+3) = 2^(r+2)*2 := Nat.pow_succ _ _
  rw [Nat.pow_succ 2 (r+3)]
  omega

end Tree3.Binary

import Phi.Scheme
namespace Phi
open Classical Tree3

variable {a b : T} {L M : List Slot} {s t : Slot} {n i j : Nat}

noncomputable def col (i : Nat) : List Slot → T
  | [] => Z
  | s::l => if s.k = i then s.rank ⊞ col i l else col i l
noncomputable def cols : Nat → List Slot → List T
  | 0,l => [col 0 l]
  | n+1,l => col (n+1) l :: cols n l
/-- The leading argument carries the highest column, shifted by one to
keep the term regular even if that column becomes empty. -/
noncomputable def vr (n : Nat) (l : List Slot) := op (next (col (n+1) l) :: cols n l)
def vw (n : Nat) (l : List Slot) := n+2+load l

theorem col_nf (i l) : NF (col i l) := by
  induction l with
  | nil => exact .zero
  | cons s l ih =>
    rw [col]; split
    · exact s.good.nf.add ih
    · exact ih

theorem col_wt (i l) : wt (col i l) ≤ 8*load l + 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons s l ih =>
    have := s.good.wt
    have := wt_add s.good.nf (col_nf i l)
    rw [col,load]
    split <;> omega

theorem col_lt (hb : NF b) (p : Atom b) (h : ∀ s ∈ L, s.rank < b) (i) : col i L < b := by
  induction L with
  | nil => exact Z_lt p
  | cons s l ih =>
    have k := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    rw [col]; split
    · exact add_lt s.good.nf (col_nf _ _) hb (h _ List.mem_cons_self) k p
    · exact k

theorem col_perm (e : L.Perm M) (i) : col i L = col i M := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [col,ih]
  | swap a b l =>
    simp only [col]
    split <;> split <;> try rfl
    rw [← assoc b.good.nf a.good.nf (col_nf _ _),comm b.rank a.rank,
      assoc a.good.nf b.good.nf (col_nf _ _)]
  | trans _ _ p q => exact p.trans q

theorem col_mem (m : s ∈ L) : s.rank ≤ col s.k L := by
  induction L with
  | nil => contradiction
  | cons t l ih =>
    rw [col]
    rcases List.mem_cons.mp m with rfl|m
    · rw [if_pos rfl]; exact le_add s.good.nf (col_nf _ _)
    · split
      · exact trans (ih m) (le_add' t.good.nf (col_nf _ _))
      · exact ih m

theorem cols_len (n l) : (cols n l).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cols,ih]
theorem mem_cols : a ∈ cols n L ↔ ∃ i ≤ n, a = col i L := by
  induction n with
  | zero => simp [cols]
  | succ n ih =>
    rw [cols,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,m,e⟩)
      · exact ⟨_,Nat.le_refl _,h⟩
      · exact ⟨_,Nat.le_succ_of_le m,e⟩
    · rintro ⟨i,m,e⟩
      rcases Nat.lt_or_eq_of_le m with l|rfl
      · exact .inr ⟨i,by omega,e⟩
      · exact .inl e

theorem cols_skip (p : n < s.k) (l) : cols n (s::l) = cols n l := by
  induction n with
  | zero => simp [cols,col,show s.k ≠ 0 by omega]
  | succ n ih =>
    rw [cols,cols,col,if_neg (by omega),ih (by omega)]

/-- Each slot contributes its rank to just one column. -/
theorem cols_cons (n l) (s : Slot) :
    wts (cols n (s::l)) ≤ wts (cols n l) + wt s.rank + 1 := by
  induction n with
  | zero =>
    simp only [cols,wts,col]
    have := wt_add s.good.nf (col_nf 0 l)
    split <;> omega
  | succ n ih =>
    rw [cols,cols,wts,wts,col]
    split
    · rename_i eq
      rw [cols_skip (by omega)]
      have := wt_add s.good.nf (col_nf (n+1) l)
      omega
    · omega

theorem cols_wt (n l) : wts (cols n l) ≤ n+1+8*load l := by
  induction l with
  | nil =>
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => rw [cols,wts,col,wt_Z]; omega
  | cons s l ih =>
    have := s.good.wt
    have := cols_cons n l s
    rw [load]; omega

theorem vw_bound (n l) : vw n l ≤ (n+2)*(load l + 1) := by
  have := Nat.le_mul_of_pos_left (load l) (by omega : 0 < n+2)
  rw [vw,Nat.mul_add,Nat.mul_one]; omega

theorem vr_nf (n l) : NF (vr n l) := by
  refine .term (.inr (fun e => nlt (col_nf (n+1) l).zle (e ▸ (col_nf (n+1) l).lt_next))) ?_
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact (col_nf _ _).next
  obtain ⟨_,_,rfl⟩ := mem_cols.mp m
  exact col_nf _ _

theorem vr_ok (n l) : ValidRank (vr n l) (vw n l) := by
  refine ⟨vr_nf _ _,by unfold vw; omega,?_⟩
  rw [vr,wt_op,List.length_cons,cols_len,wts,vw]
  have h := cols_wt (n+1) l
  rw [cols,wts] at h
  have := (col_nf (n+1) l).next_wt
  omega

theorem vr_bdd (hb : NF b) (p : Atom b) (u : unit < b) (h : ∀ s ∈ L, s.rank < b) :
    Bdd (next (col (n+1) L) :: cols n L) b := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact add_lt (col_nf _ _) .unit hb (col_lt hb p h _) u p
  obtain ⟨_,_,rfl⟩ := mem_cols.mp m
  exact col_lt hb p h _

theorem vr_small (n) (h : ∀ s ∈ L, s.rank < S j) : vr n L < S j :=
  op_high (vr_bdd (.high _) (.high _) (op_high (by simp [Z_lt (Atom.high _)])) h)

theorem rank_lt (h : MaxK (n+1) L) (m : s ∈ L) : s.rank < vr n L := by
  apply le_lt (col_mem m)
  rcases Nat.lt_or_eq_of_le (h _ m) with l|l
  · exact op_lt (List.mem_cons_of_mem _ (mem_cols.mpr ⟨_,Nat.le_of_lt_succ l,rfl⟩))
  · rw [l]
    exact lt_trans (col_nf _ _).lt_next (op_lt List.mem_cons_self)

theorem cols_lex (e : i ≤ n) (h : col i M < col i L)
    (k : ∀ j, i < j → col j M = col j L) : List.Lex Below (cols n M) (cols n L) := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact .rel h
  | succ n ih =>
    rw [cols,cols]
    rcases Nat.lt_or_eq_of_le e with l|rfl
    · rw [k _ l]; exact .cons (ih (by omega))
    · exact .rel h

theorem vr_lt (h : MaxK (n+1) L) (m : L.Perm (s::M)) {R : List Slot}
    (r : t.k = s.k) (e : t.rank < s.rank)
    (f : ∀ p ∈ R, p.k < s.k ∧ p.rank < vr n L) :
    vr n (t::(R++M)) < vr n L := by
  have p : s ∈ L := m.symm.subset List.mem_cons_self
  have unchanged (j) (hj : s.k ≤ j) : col j (R++M) = col j M := by
    induction R with
    | nil => rfl
    | cons a l ih =>
      have := (f _ List.mem_cons_self).1
      rw [List.cons_append,col,if_neg (show a.k ≠ j by omega)]
      exact ih (fun _ u => f _ (List.mem_cons_of_mem _ u))
  have dec : col s.k (t::(R++M)) < col s.k L := by
    rw [col_perm m,col,if_pos r,col,if_pos rfl,unchanged _ (Nat.le_refl _),
      comm t.rank,comm s.rank]
    exact add_left_lt (col_nf _ _) t.good.nf s.good.nf e
  have eq (j) (lt : s.k < j) : col j (t::(R++M)) = col j L := by
    rw [col_perm m,col,if_neg (show t.k ≠ j by omega),col,if_neg (by omega),unchanged _ (by omega)]
  refine op_less ⟨by simp [cols_len],?_⟩ ?_
  · rcases Nat.lt_or_eq_of_le (h _ p) with l|l
    · rw [eq _ l]
      exact .cons (cols_lex (Nat.le_of_lt_succ l) dec eq)
    · rw [l] at dec
      apply List.Lex.rel
      rw [next,next,comm _ unit,comm _ unit]
      exact add_left_lt .unit (col_nf _ _) (col_nf _ _) dec
  apply vr_bdd (vr_nf n L) (.op _)
    (le_lt (le_add' (col_nf (n+1) L) NF.unit) (op_lt List.mem_cons_self))
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact lt_trans e (rank_lt h p)
  rcases List.mem_append.mp hy with u|u
  · exact (f _ u).2
  · exact rank_lt h (m.symm.subset (List.mem_cons_of_mem _ u))

end Phi

import Phi.Normal
import Tree3.Tree
namespace Phi
open T Classical

mutual
def wt : T → Nat
  | mk n xs => (if n = 2 then max 1 xs.length else 1) + wts xs
def wts : List T → Nat
  | [] => 0
  | a :: l => wt a + wts l
end

variable {a b c d : T} {xs ys : List T} {n m : Nat}

@[simp] theorem wt_Z : wt Z = 1 := rfl
@[simp] theorem wt_S (n) : wt (S n) = 1 := by
  change wt (.mk (3+n) []) = 1
  rw [wt,if_neg (by omega)]; rfl
@[simp] theorem wt_unit : wt unit = 2 := rfl
@[simp] theorem wt_plus (a b) : wt (plus a b) = 1+wt a+wt b := by
  simp [wt,wts,plus,Nat.add_assoc]
theorem wt_op (l) : wt (op l) = max 1 l.length + wts l := by simp [op,wt]
theorem wt_pos (a) : 0 < wt a := by
  cases a
  rw [wt]; split <;> omega

theorem wts_mem (h : a ∈ xs) : wt a ≤ wts xs := by
  induction xs with
  | nil => simp at h
  | cons u l ih =>
    rw [wts]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem wts_len (l) : List.length l ≤ wts l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have := wt_pos a
    rw [wts,List.length_cons]; omega

theorem wt_child (h : a ∈ b.args) : wt a < wt b := by
  have f := wts_mem h
  cases b
  rw [wt]; simp only [args] at f; split <;> omega

theorem wperm (e : xs.Perm ys) : xs.length + wts xs = ys.length + wts ys := by
  induction e with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,wts]; omega
  | swap => simp only [List.length_cons,wts]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem wappend (l k) : wts (l ++ k) = wts l + wts k := by
  induction l with
  | nil => simp [wts]
  | cons x xs ih => simp [wts,ih,Nat.add_assoc]

def mass (t : T) := (parts t).length + wts (parts t)

theorem NF.cost (h : NF a) : mass a = if a = Z then 0 else wt a+1 := by
  induction h with
  | zero => simp [mass,wts]
  | high i => simp [mass,wts,S,Z,parts,Nat.add_comm]
  | term ok l =>
    simp only [mass,parts_op,List.length_cons,List.length_nil,wts]
    rw [if_neg (Atom.op _).ne]; omega
  | sum ha pa hb ne _ _ ih =>
    rw [if_neg ne] at ih
    rw [if_neg (by simp [plus,Z])]
    unfold mass at *
    rw [parts_plus,List.length_cons,wts,wt_plus]
    omega

theorem add_cost (ha : NF a) (hb : NF b) : mass (a ⊞ b) = mass a + mass b := by
  unfold mass
  rw [factors ha hb,wperm (sort_perm _),wappend,List.length_append]; omega

theorem wt_add (ha : NF a) (hb : NF b) : wt (a ⊞ b) ≤ wt a + wt b + 1 := by
  have h := add_cost ha hb
  rw [ha.cost,hb.cost,(ha.add hb).cost] at h
  by_cases k : a ⊞ b = Z
  · rw [k,wt_Z]; omega
  · rw [if_neg k] at h
    split at h <;> split at h <;> omega

theorem add_le_left (ha : NF a) (hb : NF b) (hc : NF c) (h : b ≤ c) :
    a ⊞ b ≤ a ⊞ c := by
  rcases h with h|rfl
  · exact Or.inl (add_left_lt ha hb hc h)
  · exact refl _

theorem add_le_right (ha : NF a) (hb : NF b) (hc : NF c) (h : a ≤ b) :
    a ⊞ c ≤ b ⊞ c := by rw [comm a,comm b]; exact add_le_left hc ha hb h

theorem add_le (ha : NF a) (hb : NF b) (hc : NF c) (hd : NF d) (e : a ≤ c) (f : b ≤ d) :
    a ⊞ b ≤ c ⊞ d := trans (add_le_right ha hc hb e) (add_le_left hc hb hd f)

theorem le_add (ha : NF a) (hb : NF b) : a ≤ a ⊞ b := by
  have := add_le_left ha NF.zero hb hb.zle
  rwa [ha.addZ] at this

theorem le_add' (ha : NF a) (hb : NF b) : b ≤ a ⊞ b := by rw [comm]; exact le_add hb ha

theorem add_cancel (ha : NF a) (hb : NF b) (hc : NF c) (h : a ⊞ b ≤ a ⊞ c) : b ≤ c :=
  le_nlt (fun l => nlt h (add_left_lt ha hc hb l))

theorem high_lt (h : n < m) : S n < S m :=
  Below.root (by simp [S,args]) (.inl (show 3+n < 3+m by omega))

theorem op_high (h : ∀ x ∈ xs, x < S n) : op xs < S n :=
  Below.root h (.inl (show 2 < 3+n by omega))

theorem NF.unit_le (h : NF a) (p : Atom a) : Phi.unit ≤ a := by
  cases h with
  | zero => exact False.elim (p.ne rfl)
  | high => exact Or.inl (op_high (by simp [Z_lt (Atom.high _)]))
  | sum => change 2 ≤ (1:Nat) at p; omega
  | @term xs ok h =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have pos := (h x List.mem_cons_self).zle
      have dom : ∀ t ∈ [Z], t < op (x::xs) := by simp [Z_lt (Atom.op _)]
      cases xs with
      | cons => exact Or.inl (Below.root dom (.inr ⟨rfl,.inl (by simp [Phi.unit,op,args])⟩))
      | nil =>
        rcases pos with e|e
        · exact Or.inl (Below.root dom (.inr ⟨rfl,.inr ⟨rfl,.rel e⟩⟩))
        · subst x; exact refl _

noncomputable def next (a : T) := a ⊞ unit
theorem NF.next (ha : NF a) : NF (Phi.next a) := ha.add .unit

theorem NF.lt_next (ha : NF a) : a < Phi.next a := by
  have := add_left_lt ha NF.zero NF.unit (Z_lt (Atom.op _))
  rwa [ha.addZ] at this

theorem NF.next_wt (ha : NF a) : wt (Phi.next a) ≤ wt a + 3 :=
  Nat.le_trans (wt_add ha .unit) (by rw [wt_unit,Nat.add_assoc]; omega)

theorem NF.pred_wt (ha : NF a) : wt a ≤ wt (Phi.next a) := by
  have h := add_cost ha NF.unit
  change mass (Phi.next a) = _ at h
  rw [ha.cost,NF.unit.cost,ha.next.cost,if_neg (show Phi.unit ≠ Z from (Atom.op _).ne),wt_unit] at h
  by_cases f : a = Z
  · subst a; exact wt_pos _
  · rw [if_neg f] at h; split at h <;> omega

theorem next_parts (ha : NF a) : parts (next a) = parts a ++ [unit] := by
  rw [next,factors ha NF.unit,unit,parts_op]
  apply sort_eq
  exact List.pairwise_append.mpr ⟨ha.ordered.1,by simp,by
    intro x hx b hb
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨h,p⟩ := ha.ordered.2 x hx
    exact h.unit_le p⟩

private theorem lex_succ (e : List.Lex Below xs ys) (k : Good ys) :
    List.Lex Below (xs ++ [unit]) ys ∨ xs ++ [unit] = ys := by
  induction e with
  | @nil y ys =>
    rcases k.head.1.unit_le k.head.2 with t|t
    · exact .inl (.rel t)
    · subst y
      cases ys
      · exact .inr rfl
      · exact .inl (.cons .nil)
  | rel e => exact .inl (.rel e)
  | cons _ ih =>
    rcases ih k.tail with t|t
    · exact .inl (.cons t)
    · exact .inr (congrArg (List.cons _) t)

theorem next_le (ha : NF a) (hb : NF b) (lt : a < b) : next a ≤ b := by
  have e := lex_succ (lex_of_lt ha hb lt) hb.ordered
  rw [← next_parts ha] at e
  rcases e with f|f
  · have := lex_lt f ha.next.ordered hb.ordered
    rw [ha.next.unpack,hb.unpack] at this
    exact Or.inl this
  · have := congrArg pack f
    rw [ha.next.unpack,hb.unpack] at this
    exact Or.inr this

def Lim (a : T) := a ≠ Z ∧ ¬ ∃ b, NF b ∧ a = next b
theorem Lim.closed (h : Lim a) (ha : NF a) (hb : NF b) (g : b < a) :
    next b < a := by
  rcases next_le hb ha g with t|t
  · exact t
  · exact (h.2 ⟨b,hb,t.symm⟩).elim

theorem limit_atom (ha : NF a) (p : Atom a) (gt : unit < a) : Lim a := by
  refine ⟨p.ne,?_⟩
  rintro ⟨b,hb,rfl⟩
  have lt := add_lt hb NF.unit ha hb.lt_next gt p
  exact irrefl _ lt

theorem lim_S (n) : Lim (S n) :=
  limit_atom (.high _) (.high _) (op_high (xs := [Z]) (by simp [Z_lt (Atom.high _)]))

def diag (n : Nat) := op (unit :: List.replicate n Z)

theorem diagNF (n) : NF (diag n) := by
  apply NF.term
  · exact .inr (Atom.op _).ne
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact .unit
    · have := (List.mem_replicate.mp h).2
      subst x
      exact .zero

theorem diag_atom (n) : Atom (diag n) := .op _
theorem diag_hi (n m) : diag n < S m := by
  apply op_high
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact op_high (xs := [Z]) (by simp [Z_lt (Atom.high _)])
  · rw [(List.mem_replicate.mp h).2]
    exact Z_lt (.high _)
theorem diag_gt (n) : unit < diag n := op_lt List.mem_cons_self

theorem diag_inc (lt : n < m) : diag n < diag m := by
  refine Below.root ?_ (.inr ⟨rfl,.inl ?_⟩)
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact diag_gt m
    · rw [(List.mem_replicate.mp h).2]; exact Z_lt (diag_atom m)
  · simp [diag,op,args,lt]

theorem wt_diag (n) : wt (diag n) = 2*n+3 := by
  have e : wts (List.replicate n Z) = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,wts,wt_Z,ih,Nat.add_comm]
  rw [diag,wt_op,wts,wt_unit,e,List.length_cons,List.length_replicate]
  omega

theorem below_diag (h : NF a) (l : a < S 0) (s : wt a ≤ n) : a < diag n := by
  induction h with
  | zero => exact Z_lt (diag_atom _)
  | high j =>
    cases j
    · exact (irrefl _ l).elim
    · exact (irrefl _ (lt_trans (high_lt (by omega)) l)).elim
  | @term xs _ _ ih =>
    apply Below.root
    · intro t ht
      exact ih t ht (lt_trans (op_lt ht) l) (Nat.le_trans (Nat.le_of_lt (wt_child ht)) s)
    · refine .inr ⟨rfl,.inl ?_⟩
      simp only [op,diag,args,List.length_cons,List.length_replicate]
      rw [wt_op] at s
      omega
  | sum _ _ _ _ _ i j =>
    rw [wt_plus] at s
    exact plus_lt (diag_atom _) (i (lt_trans (plusL _ _) l) (by omega))
      (j (lt_trans (plusR _ _) l) (by omega))

theorem diag_cofinal (h : NF a) (l : a < S 0) : ∃ n, a < diag n :=
  ⟨wt a,below_diag h l (Nat.le_refl _)⟩

end Phi

import Tree3.Path

namespace Tree3.Book
open Binary Comb RT
abbrev Cell := Bool × Nat
abbrev Word := List Cell

/-- A digit of the output consists of one structural bit and one coordinate. -/
def mass (l : Word) := (l.map Prod.snd).sum

theorem mass_add (a b : Word) : mass (a++b) = mass a + mass b := by
  simp [mass]

def markColor (c : Color) : Word := [(decide (c = 0),0),(decide (c = 1),0)]

def Reads : Word → Word → Prop
  | [],_ => True
  | _::_,[] => False
  | (b,x)::xs,(c,y)::ys => b = c ∧ x ≤ y ∧ Reads xs ys

variable {a b : Color} {u v w z : Word}

theorem color_eq (h : Reads (markColor a++u) (markColor b++v)) : a = b ∧ Reads u v := by
  simp only [markColor,List.cons_append,List.nil_append,Reads] at h
  obtain ⟨e,_,f,_,g⟩ := h
  refine ⟨?_,g⟩
  rcases Grid.axes a with rfl|rfl|rfl <;> rcases Grid.axes b with rfl|rfl|rfl <;>
    simp at e f ⊢

/-- The small children are recorded by multiplicities in the order of pool 2. -/
inductive Groups : List RT → List RT → Word → Prop
  | nil : Groups [] [] []
  | cons {t p k l s} (tail : Groups p l s) :
      Groups (t::p) (List.replicate k t ++ l) ((false,k)::s)

variable {p l m : List RT}

theorem Groups.len (h : Groups p l u) : u.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [ih]

theorem Groups.weight (h : Groups p l u) : mass u = l.length := by
  induction h with
  | nil => rfl
  | cons _ ih => simp [mass] at ih ⊢; omega

theorem groups_exist (h : l ⊆ p) : ∃ m w, l.Perm m ∧ Groups p m w := by
  classical
  induction p generalizing l with
  | nil =>
    have e : l = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ hm => List.not_mem_nil (h hm))
    subst l; exact ⟨[],[],.refl _,.nil⟩
  | cons t p ih =>
    let test := fun y => decide (y = t)
    let eqs := l.filter test
    let rest := l.filter (fun x => !test x)
    have sub : rest ⊆ p := by
      intro x hx
      obtain ⟨hl,ne⟩ := List.mem_filter.mp hx
      exact (List.mem_cons.mp (h hl)).resolve_left (by simpa [test] using ne)
    have same : eqs = List.replicate eqs.length t := by
      have all (x) (hx : x ∈ eqs) : x = t := by simpa [test] using (List.mem_filter.mp hx).2
      clear sub
      generalize eqs = e at all ⊢
      induction e with
      | nil => rfl
      | cons x xs ih' =>
        have h0 := all x (by simp)
        rw [List.length_cons,List.replicate_succ,h0,← ih' (fun y hy => all y (List.mem_cons_of_mem _ hy))]
    obtain ⟨m,w,pm,gm⟩ := ih sub
    have perm : l.Perm (eqs++m) :=
      (List.filter_append_perm test l).symm.trans (pm.append_left eqs)
    rw [same] at perm
    exact ⟨_,_,perm,.cons gm⟩

theorem prepend_matches {x : RT} {i j : Nat} (h : Matches Emb l m) (lt : i ≤ j) :
    Matches Emb (List.replicate i x++l) (List.replicate j x++m) := by
  induction j generalizing i with
  | zero => rw [show i = 0 by omega]; exact h
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    cases i with
    | zero => exact .skip _ (ih (by omega : 0 ≤ j))
    | succ i =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (.refl _) (ih (by omega))

theorem Groups.compare (h : Groups p l u) (k : Groups p m v)
    (e : Reads (u++w) (v++z)) : Reads w z ∧
    ∀ xs ys, Matches Emb xs ys → Matches Emb (l++xs) (m++ys) := by
  induction h generalizing m v with
  | nil => cases k; exact ⟨e,fun _ _ h => h⟩
  | cons _ ih =>
    cases k with
    | cons k =>
      rw [List.cons_append,List.cons_append,Reads] at e
      obtain ⟨rest,cont⟩ := ih k e.2.2
      refine ⟨rest,?_⟩
      intro xs ys hs
      rw [List.append_assoc,List.append_assoc]
      exact prepend_matches (cont xs ys hs) e.2.1

def Unary (c : Color) (x : RT) := ∃ y, x = up c y

/- Maximal same-color unary runs are single coordinates. Only the
original non-unary vertices can use the node constructor. -/
mutual
inductive TreeWord : RT → Word → Prop
  | run {c k t s} (stop : ¬ Unary c t) (child : TreeWord t s) :
      TreeWord (wrap c (k+1) t) ((true,k+1)::(markColor c++s))
  | node {c l small big a b} (branch : l.length ≠ 1) (perm : l.Perm (small++big))
      (groups : Groups (pool 2) small a) (heavy : ∀ y ∈ big, 3 ≤ sz y)
      (tail : ForestWord big b) :
      TreeWord (RT.node c l) ((false,0)::(markColor c++(a++b)))
inductive ForestWord : List RT → Word → Prop
  | nil : ForestWord [] [(false,0)]
  | cons {t l a b} (first : TreeWord t a) (tail : ForestWord l b) :
      ForestWord (t::l) ((true,0)::(a++b))
end

theorem forest_add (a b : List RT) : forestSize (a++b) = forestSize a+forestSize b := by
  simp [forest_sum]

mutual
theorem TreeWord.weight {t : RT} {u : Word} (h : TreeWord t u) : mass u ≤ sz t := by
  cases h with
  | run stop child =>
    have ih := child.weight
    rw [size_wrap]
    simp [mass,markColor] at ih ⊢; omega
  | @node c l small big a b _ perm groups _ tail =>
    have ih := tail.weight
    have eq := groups.weight
    have := length_le_size small
    rw [perm_size c perm,sz,forest_add]
    simp [mass,markColor] at eq ih ⊢; omega
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
theorem ForestWord.weight {l : List RT} {u : Word} (h : ForestWord l u) :
    mass u ≤ forestSize l := by
  cases h with
  | nil => exact Nat.le_refl _
  | @cons t l a b first tail =>
    have a' := first.weight; have b' := tail.weight
    simp [mass,forestSize] at a' b' ⊢; omega
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

mutual
theorem TreeWord.compare {x y : RT} {u v w z : Word} (h : TreeWord x u) (k : TreeWord y v)
    (e : Reads (u++w) (v++z)) : Emb x y ∧ Reads w z := by
  cases h with
  | run _ child =>
    cases k with
    | node => simp [Reads] at e
    | run _ child' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨rfl,rest⟩ := color_eq e.2.2
      obtain ⟨he,read⟩ := child.compare child' rest
      exact ⟨Comb.wrap_mono e.2.1 he,read⟩
  | node _ perm groups _ tail =>
    cases k with
    | run => simp [Reads] at e
    | node _ perm' groups' _ tail' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨rfl,rest⟩ := color_eq e.2.2
      obtain ⟨next,pre⟩ := groups.compare groups' rest
      obtain ⟨hs,read⟩ := tail.compare tail' next
      exact ⟨(perm_emb _ perm).trans ((root_emb (pre _ _ hs)).trans (perm_emb _ perm'.symm)),read⟩
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
theorem ForestWord.compare {l m : List RT} {u v w z : Word}
    (h : ForestWord l u) (k : ForestWord m v) (e : Reads (u++w) (v++z)) :
    Matches Emb l m ∧ Reads w z := by
  cases h with
  | nil =>
    cases k with
    | nil => exact ⟨.nil _,e.2.2⟩
    | cons => simp [Reads] at e
  | cons first tail =>
    cases k with
    | nil => simp [Reads] at e
    | cons first' tail' =>
      simp only [List.cons_append,Reads,List.append_assoc] at e
      obtain ⟨he,next⟩ := first.compare first' e.2.2
      obtain ⟨ht,read⟩ := tail.compare tail' next
      exact ⟨.cons he ht,read⟩
termination_by u.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

end Tree3.Book

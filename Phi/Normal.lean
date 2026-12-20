import Phi.Order
namespace Phi
open T
def Z := mk 0 []
def plus (x y : T) := mk 1 [x,y]
def op (xs : List T) := mk 2 xs
def S (j : Nat) := mk (3+j) []
def unit := op [Z]
def Atom (x : T) := 2 ≤ x.tag
def Regular : List T → Prop
  | [] => False
  | a::l => l = [] ∨ a ≠ Z

def parts : T → List T
  | mk 0 _ => []
  | mk 1 [a,b] => a :: parts b
  | t => [t]
termination_by t => sizeOf t
decreasing_by simp; omega

inductive NF : T → Prop where
  | zero : NF Z
  | high (j : Nat) : NF (S j)
  | term {l : List T} (ok : Regular l) (args : ∀ x ∈ l, NF x) : NF (op l)
  | sum {a b : T} (ha : NF a) (pa : Atom a) (hb : NF b) (ne : b ≠ Z)
      (lo : ∀ c ∈ parts b, c ≤ a) : NF (plus a b)

def Sorted (xs : List T) := xs.Pairwise (fun a b => b ≤ a)
def Good (xs : List T) := Sorted xs ∧ ∀ x ∈ xs, NF x ∧ Atom x

def join (a : T) (xs : List T) (y : T) := if xs.isEmpty then a else plus a y
def pack : List T → T
  | [] => Z
  | a::xs => join a xs (pack xs)

variable {a b c d : T} {xs ys zs : List T}

@[simp] theorem parts_Z : parts Z = [] := by rw [Z,parts]
@[simp] theorem parts_op (l) : parts (op l) = [op l] := by rw [op,parts] <;> simp
@[simp] theorem parts_S (i) : parts (S i) = [S i] := by
  cases i <;> rw [S,parts] <;> simp
@[simp] theorem parts_plus (a b) : parts (plus a b) = a :: parts b := by rw [plus,parts]
theorem Atom.ne (h : Atom a) : a ≠ Z := by
  rintro rfl; exact (by decide : ¬ 2 ≤ (0:Nat)) h

theorem Atom.parts (h : Atom a) : Phi.parts a = [a] := by
  cases a with
  | mk n l =>
    change 2 ≤ n at h
    cases n with
    | zero => omega
    | succ n =>
      cases n
      · omega
      · rw [Phi.parts] <;> simp

theorem Atom.op (l) : Atom (Phi.op l) := Nat.le_refl _
theorem Atom.high (i) : Atom (S i) := by change 2 ≤ 3+i; omega

theorem plusL (a b) : a < plus a b := Below.edge (by simp [plus,args])
theorem plusR (a b) : b < plus a b := Below.edge (by simp [plus,args])
theorem op_lt {x} (h : x ∈ xs) : x < op xs := Below.edge h

theorem plus_lt (hc : Atom c) (h : a < c) (k : b < c) : plus a b < c := by
  refine Below.root ?_ (.inl (show 1 < c.tag from hc))
  simp [plus,args,h,k]

theorem Z_lt (h : Atom a) : Z < a := by
  exact Below.root (by simp [Z,args]) (.inl (Nat.lt_of_lt_of_le (by decide : 0 < 2) h))

theorem NF.pos (h : NF a) (e : a ≠ Z) : Z < a := by
  cases h with
  | zero => exact (e rfl).elim
  | high => exact Z_lt (.high _)
  | term => exact Z_lt (.op _)
  | sum _ pa => exact lt_trans (Z_lt pa) (plusL _ _)

theorem NF.zle (h : NF a) : Z ≤ a := by
  by_cases e : a = Z
  · exact Or.inr e.symm
  · exact Or.inl (h.pos e)

theorem NF.unit : NF Phi.unit := .term (l := [Z]) (.inl rfl) (by simp [NF.zero])
theorem NF.parts_ne (h : NF a) (e : a ≠ Z) : parts a ≠ [] := by
  cases h <;> simp_all

theorem NF.ordered (h : NF a) : Good (parts a) := by
  induction h with
  | zero => simp [Good,Sorted]
  | high i => simp [Good,Sorted,NF.high,Atom.high]
  | term ok hs =>
    have e := NF.term ok hs
    simp [Good,Sorted,e,Atom.op]
  | sum ha pa hb ne lo _ ih =>
    rw [parts_plus]
    refine ⟨.cons lo ih.1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨ha,pa⟩
    · exact ih.2 x hx

theorem Good.tail (h : Good (a::xs)) : Good xs :=
  ⟨(List.pairwise_cons.mp h.1).2,fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩
theorem Good.head (h : Good (a::xs)) : NF a ∧ Atom a := h.2 _ List.mem_cons_self
theorem Good.low (h : Good (a::xs)) : ∀ x ∈ xs, x ≤ a := (List.pairwise_cons.mp h.1).1

theorem pack_single (a) : pack [a] = a := rfl
theorem pack_many (a b l) : pack (a::b::l) = plus a (pack (b::l)) := rfl
theorem NF.unpack (h : NF a) : pack (parts a) = a := by
  induction h with
  | zero => rw [parts_Z]; rfl
  | high i => rw [parts_S]; rfl
  | term => rw [parts_op]; rfl
  | sum ha _ hb ne _ _ ih =>
    rw [parts_plus,pack,join,ih,if_neg (by simpa using hb.parts_ne ne)]

theorem Good.out (h : Good xs) : NF (pack xs) ∧ parts (pack xs) = xs := by
  induction xs with
  | nil => exact ⟨.zero,parts_Z⟩
  | cons a l ih =>
    obtain ⟨nf,e⟩ := ih h.tail
    have p := h.head
    cases l with
    | nil => exact ⟨p.1,p.2.parts⟩
    | cons b l =>
      have ne : pack (b::l) ≠ Z := by
        intro z
        rw [z,parts_Z] at e
        contradiction
      rw [pack_many]
      exact ⟨.sum p.1 p.2 nf ne (e.symm ▸ h.low),by rw [parts_plus,e]⟩

theorem pack_mem (h : a ∈ xs) : a ≤ pack xs := by
  induction xs with
  | nil => simp at h
  | cons b l ih =>
    cases l with
    | nil => rw [List.mem_singleton] at h; exact Or.inr h
    | cons c l =>
      rw [pack_many]
      rcases List.mem_cons.mp h with rfl|m
      · exact Or.inl (plusL _ _)
      · exact Or.inl (le_lt (ih m) (plusR _ _))

theorem pack_lt (p : Atom b) (h : ∀ x ∈ xs, x < b) : pack xs < b := by
  induction xs with
  | nil => exact Z_lt p
  | cons a l ih =>
    have e := h _ List.mem_cons_self
    cases l with
    | nil => exact e
    | cons => exact plus_lt p e (ih fun _ hu => h _ (List.mem_cons_of_mem _ hu))

theorem pack_cons_lt (h : pack xs < pack ys) (g : Good xs) (_k : Good ys)
    (_p : Atom a) : pack (a::xs) < pack (a::ys) := by
  cases ys with
  | nil => exact (nlt g.out.1.zle h).elim
  | cons b ys =>
    rw [pack_many]
    cases xs with
    | nil => exact plusL _ _
    | cons c xs =>
      rw [pack_many]
      refine Below.root ?_ (.inr ⟨rfl,.inr ⟨rfl,.cons (.rel h)⟩⟩)
      have u := plusL a (pack (b::ys))
      have v := lt_trans h (plusR a (pack (b::ys)))
      change ∀ x ∈ [a,pack (c::xs)], x < plus a (pack (b::ys))
      simp [u,v]

theorem lex_lt (l : List.Lex Below xs ys) (g : Good xs) (k : Good ys) :
    pack xs < pack ys := by
  induction l with
  | nil => exact k.out.1.pos (by intro e; have := k.out.2; rw [e,parts_Z] at this; contradiction)
  | @rel a xs b ys e =>
    refine lt_le (pack_lt k.head.2 ?_) (pack_mem List.mem_cons_self)
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact e
    · exact le_lt (g.low _ m) e
  | cons _ ih => exact pack_cons_lt (ih g.tail k.tail) g.tail k.tail g.head.2

theorem lex_of_lt (ha : NF a) (hb : NF b) (h : a < b) :
    List.Lex Below (parts a) (parts b) := by
  rcases lex_tri (parts a) (parts b) (fun _ _ _ _ => tri _ _) with e|e|e
  · exact e
  · have := congrArg pack e
    rw [ha.unpack,hb.unpack] at this
    exact (nle h (Or.inr this.symm)).elim
  · have f := lex_lt e hb.ordered ha.ordered
    rw [ha.unpack,hb.unpack] at f
    exact (irrefl _ (lt_trans h f)).elim

open Classical in
noncomputable def put (u : T) : List T → List T
  | [] => [u]
  | x::l => if u < x then x::put u l else u::x::l

theorem put_perm (u : T) (l) : (put u l).Perm (u::l) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih =>
    rw [put]
    split
    · exact (ih.cons _).trans (.swap _ _ _)
    · exact .refl _

theorem put_sorted (u : T) (s : Sorted xs) : Sorted (put u xs) := by
  induction xs with
  | nil => exact .cons (by simp) .nil
  | cons a xs ih =>
    obtain ⟨lo,so⟩ := List.pairwise_cons.mp s
    rw [put]
    split
    · rename_i h
      refine .cons ?_ (ih so)
      intro b hb
      rcases List.mem_cons.mp ((put_perm _ _).subset hb) with rfl|m
      · exact Or.inl h
      · exact lo _ m
    · rename_i h
      refine .cons ?_ s
      intro b hb
      rcases List.mem_cons.mp hb with rfl|m
      · exact le_nlt h
      · exact trans (lo _ m) (le_nlt h)

theorem put_lex (u : T) (e : List.Lex Below xs ys) :
    List.Lex Below (put u xs) (put u ys) := by
  induction e with
  | @nil a l =>
    rw [put,put]
    split
    · exact .rel (by assumption)
    · exact .cons .nil
  | @rel a xs b ys lt =>
    rw [put,put]
    split <;> split
    · exact .rel lt
    · rename_i ua ub
      exact (ub (lt_trans ua lt)).elim
    · exact .rel (by assumption)
    · exact .cons (.rel lt)
  | cons _ ih =>
    rw [put,put]
    split
    · exact .cons ih
    · exact .cons (.cons (by assumption))

noncomputable def sort : List T → List T
  | [] => []
  | x::xs => put x (sort xs)

theorem sort_perm (l) : (sort l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a l ih => exact (put_perm _ _).trans (ih.cons _)

theorem sorted (l) : Sorted (sort l) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact put_sorted _ ih

theorem sort_eq (h : Sorted xs) : sort xs = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ f g => eq_of_le g f) (sorted _) h (sort_perm _)

theorem sort_same (h : xs.Perm ys) : sort xs = sort ys :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ f g => eq_of_le g f) (sorted _) (sorted _)
    ((sort_perm _).trans (h.trans (sort_perm _).symm))

noncomputable def add (x y : T) := pack (sort (parts x ++ parts y))

infixl:65 " ⊞ " => Phi.add

theorem good_add (h : NF a) (k : NF b) : Good (sort (parts a ++ parts b)) := by
  refine ⟨sorted _,?_⟩
  intro x hx
  exact (List.mem_append.mp ((sort_perm _).subset hx)).elim (h.ordered.2 x) (k.ordered.2 x)

theorem NF.add (h : NF a) (k : NF b) : NF (a ⊞ b) := (good_add h k).out.1
theorem factors (h : NF a) (k : NF b) : parts (a ⊞ b) = sort (parts a ++ parts b) :=
  (good_add h k).out.2

theorem comm (a b : T) : a ⊞ b = b ⊞ a := congrArg pack (sort_same List.perm_append_comm)

theorem NF.addZ (h : NF a) : a ⊞ Z = a := by
  rw [Phi.add,parts_Z,List.append_nil,sort_eq h.ordered.1,h.unpack]

theorem NF.Zadd (h : NF a) : Z ⊞ a = a := by rw [comm,h.addZ]

theorem assoc (h : NF a) (k : NF b) (l : NF c) : a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by
  unfold add
  rw [(good_add h k).out.2,(good_add k l).out.2]
  apply congrArg pack
  apply sort_same
  apply List.Perm.trans ((sort_perm _).append (List.Perm.refl _))
  rw [List.append_assoc]
  exact (List.Perm.refl _).append (sort_perm _).symm

theorem add_left_lt (ha : NF a) (hb : NF b) (hc : NF c) (h : b < c) :
    a ⊞ b < a ⊞ c := by
  apply lex_lt _ (good_add ha hb) (good_add ha hc)
  suffices ∀ l, List.Lex Below (sort (l ++ parts b)) (sort (l ++ parts c)) from this _
  intro l
  induction l with
  | nil =>
    simp only [List.nil_append,sort_eq hb.ordered.1,sort_eq hc.ordered.1]
    exact lex_of_lt hb hc h
  | cons a l ih => exact put_lex a ih

theorem add_lt (ha : NF a) (hb : NF b) (_hc : NF c) (h : a < c) (g : b < c)
    (p : Atom c) : a ⊞ b < c := by
  apply pack_lt p
  intro x hx
  rcases List.mem_append.mp ((sort_perm _).subset hx) with t|t
  · apply le_lt _ h
    rw [← ha.unpack]
    exact pack_mem t
  · apply le_lt _ g
    rw [← hb.unpack]
    exact pack_mem t

end Phi

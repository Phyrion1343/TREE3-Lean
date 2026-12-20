import Phi.Hierarchy

/-! Finite Veblen functions in least-closed form. At a lowered coordinate,
the leading parameters stay fixed, and all trailing parameters range below
the proposed value. No uncountable object or collapsing function is used. -/
namespace Phi
open T Classical
abbrev Normal (l : List T) := ∀ t ∈ l, NF t
abbrev Bdd (l : List T) (v : T) := ∀ t ∈ l, t < v
def Smaller (l k : List T) := l.length = k.length ∧ List.Lex Below l k

theorem listWF : WellFounded Smaller := by
  constructor
  intro l
  apply Classical.byContradiction
  intro h
  let P (k : List T) := ¬ Acc Smaller k ∧ k.length = l.length
  obtain ⟨m,⟨bad,e⟩,mini⟩ := lmin l.length P (fun _ h => ⟨h.2,fun _ _ => wf.apply _⟩) ⟨l,h,rfl⟩
  apply bad
  constructor
  intro y lt
  apply Classical.byContradiction
  intro p
  exact mini y ⟨p,lt.1.trans e⟩ lt.2

inductive Cut (v : T) : List T → List T → Prop where
  | lower {x y l k} (lt : x < y) (tail : Bdd l v) (len : List.length l = List.length k) :
      Cut v (x::l) (y::k)
  | same {x l k} (tail : Cut v l k) : Cut v (x::l) (x::k)

variable {v u a b c : T} {xs ys zs : List T}

theorem Cut.lt (h : Cut v xs ys) : Smaller xs ys := by
  induction h with
  | lower e _ n => exact ⟨congrArg Nat.succ n,.rel e⟩
  | same _ ih => exact ⟨congrArg Nat.succ ih.1,.cons ih.2⟩

theorem Cut.ne (h : Cut v xs ys) : xs ≠ [] := by cases h <;> simp
theorem Cut.of_lex (h : Smaller xs ys) (g : Bdd xs v) : Cut v xs ys := by
  obtain ⟨e,h⟩ := h
  induction h with
  | nil => simp at e
  | rel r => exact .lower r (fun _ m => g _ (List.mem_cons_of_mem _ m)) (Nat.succ.inj e)
  | cons _ ih => exact .same (ih (fun _ m => g _ (List.mem_cons_of_mem _ m)) (Nat.succ.inj e))

theorem Cut.bound (h : Cut v xs ys) (b : Bdd ys v) : Bdd xs v := by
  induction h with
  | lower e g _ =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact lt_trans e (b _ List.mem_cons_self)
    · exact g x hx
  | same _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact b _ List.mem_cons_self
    · exact ih (fun _ m => b _ (List.mem_cons_of_mem _ m)) x hx

theorem cut_same (h : Cut v xs ys) (l) : Cut v (l ++ xs) (l ++ ys) := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact .same ih

theorem bumpNF (e : xs ≠ []) (h : Normal xs) : NF (op (xs.map next)) := by
  apply NF.term
  · cases xs with
    | nil => contradiction
    | cons t l =>
      right
      intro g
      have p := h t List.mem_cons_self
      exact nle p.lt_next (g.symm ▸ p.zle)
  · intro t ht
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp ht
    exact (h _ m).next

theorem bump_atom {l : List T} (e : l ≠ []) (h : Normal l) :
    unit < op (l.map next) := by
  cases l with
  | nil => contradiction
  | cons a l =>
    have p := h a List.mem_cons_self
    have hl : unit ≤ next a := le_add' p .unit
    exact le_lt hl (op_lt List.mem_cons_self)

theorem bump_lt (e : Smaller xs ys) (h : Normal xs) (g : Normal ys) :
    Smaller (xs.map next) (ys.map next) := by
  refine ⟨by simp [e.1],?_⟩
  have l := e.2
  clear e
  induction l with
  | nil => exact .nil
  | @rel a _ b _ r =>
    apply List.Lex.rel
    change a ⊞ unit < b ⊞ unit
    rw [comm a,comm b]
    exact add_left_lt .unit (h _ List.mem_cons_self) (g _ List.mem_cons_self) r
  | cons _ ih => exact .cons (ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
                                   (fun _ m => g _ (List.mem_cons_of_mem _ m)))

theorem op_less (k : Smaller xs ys) (e : Bdd xs (op ys)) : op xs < op ys :=
  Below.root e (.inr ⟨rfl,.inr k⟩)

def closedFor (xs : List T) (r : ∀ ys, Smaller ys xs → T) (v : T) :=
  NF v ∧ Atom v ∧ ∀ ys, Normal ys → ∀ h : Cut v ys xs, r ys h.lt < v

noncomputable def evalStep (xs : List T) (r : ∀ ys, Smaller ys xs → T) : T :=
  if h : ∃ v, closedFor xs r v then (min_witness _ h).choose else Z

noncomputable def φ : List T → T := listWF.fix (C := fun _ => T) evalStep

def ClosedAt (xs : List T) (v : T) :=
  NF v ∧ Atom v ∧ ∀ ys, Normal ys → Cut v ys xs → φ ys < v

theorem eval_aux (xs : List T) (e : xs ≠ []) (g : Normal xs) :
    ClosedAt xs (φ xs) ∧ (∀ v, ClosedAt xs v → φ xs ≤ v) ∧ φ xs ≤ op (xs.map next) := by
  induction xs using listWF.induction with
  | h xs ih =>
    have hn := bumpNF e g
    have hp := Atom.op (xs.map next)
    have lim := limit_atom hn hp (bump_atom e g)
    have b : Bdd xs (op (xs.map next)) := fun y hy =>
      lt_trans (g y hy).lt_next (op_lt (List.mem_map.mpr ⟨y,hy,rfl⟩))
    have ca : ClosedAt xs (op (xs.map next)) := by
      refine ⟨hn,hp,?_⟩
      intro ys hs h
      have j := ih ys h.lt h.ne hs
      apply le_lt j.2.2
      apply op_less (bump_lt h.lt hs g)
      intro t ht
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp ht
      exact lim.closed hn (hs _ m) (h.bound b x m)
    have w : ∃ v, ClosedAt xs v := ⟨_,ca⟩
    have eq : φ xs = (min_witness _ w).choose := by
      rw [φ,WellFounded.fix_eq,evalStep]
      split
      · rfl
      · exact False.elim (by apply ‹¬ _›; exact ⟨_,ca⟩)
    rw [eq]
    exact ⟨(min_witness _ w).choose_spec.1,(min_witness _ w).choose_spec.2,
      (min_witness _ w).choose_spec.2 _ ca⟩

theorem reg_ne (r : Regular xs) : xs ≠ [] := by rintro rfl; exact r

theorem normAPP {l k} : Normal (l ++ k) ↔ Normal l ∧ Normal k := by
  simp [Normal,or_imp,forall_and]
theorem normCONS {x l} : Normal (x::l) ↔ NF x ∧ Normal l := by
  simp [Normal]
theorem normZeros (n) : Normal (List.replicate n Z) :=
  fun _ h => (List.mem_replicate.mp h).2.symm ▸ NF.zero

theorem member_le (ok : Normal xs) (m : a ∈ xs) : a ≤ φ xs := by
  induction xs using listWF.induction generalizing a with
  | h l ih =>
    obtain ⟨l,r,rfl⟩ := List.append_of_mem m
    have h := (eval_aux _ (by simp) ok).1
    let y := φ (l ++ a::r)
    apply le_nlt
    intro less
    have e : Cut y (l ++ y :: List.replicate r.length Z) (l ++ a::r) := by
      apply cut_same
      apply Cut.lower less _ (by simp)
      intro w m
      rw [(List.mem_replicate.mp m).2]; exact Z_lt h.2.1
    have kr : Normal (l ++ y :: List.replicate r.length Z) := normAPP.mpr ⟨(normAPP.mp ok).1,normCONS.mpr ⟨h.1,normZeros _⟩⟩
    exact nlt (ih _ e.lt kr (List.mem_append_right l List.mem_cons_self)) (h.2.2 _ kr e)

theorem normNext (h : Normal xs) : Normal (xs.map next) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact (h _ hx).next

def pad (n : Nat) (xs : List T) := List.replicate n Z ++ xs

theorem padNorm (n) (h : Normal xs) : Normal (pad n xs) :=
  normAPP.mpr ⟨normZeros _,h⟩

theorem padLex (n : Nat) (g : Normal xs) (r : Regular xs)
    (neY : ys ≠ []) (h : ys.length < xs.length ∨ Smaller ys xs) :
    ∃ j, Smaller (pad j ys) (pad n xs) := by
  induction n with
  | zero =>
    rcases h with h|h
    · cases xs with
      | nil => simp at h
      | cons x xs =>
        have ne : x ≠ Z := by
          rcases r with r|r
          · subst xs
            cases ys
            · exact (neY rfl).elim
            · simp at h
          · exact r
        refine ⟨xs.length-ys.length+1,?_,?_⟩
        · simp [pad]; simp at h; omega
        · rw [pad,pad,List.replicate_succ,List.cons_append]
          exact .rel ((normCONS.mp g).1.pos ne)
    · exact ⟨0,h⟩
  | succ n ih =>
    obtain ⟨j,e,f⟩ := ih
    exact ⟨j+1,congrArg Nat.succ e,.cons f⟩

theorem eval_limit (e : xs ≠ []) (g : Normal xs) : Lim (φ (xs.map next)) := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    have p := (eval_aux _ (by simp) (normNext g)).1
    have q : Normal (Z :: List.replicate (xs.map next).length Z) :=
      normCONS.mpr ⟨.zero,normZeros _⟩
    have q' := (eval_aux _ (by simp) q).1
    refine limit_atom p.1 p.2.1 (le_lt (q'.1.unit_le q'.2.1) (p.2.2 _ q ?_))
    apply Cut.lower (le_lt (normCONS.mp g).1.zle (normCONS.mp g).1.lt_next) _ (by simp)
    intro t m
    rw [(List.mem_replicate.mp m).2]
    exact Z_lt p.2.1

theorem pad_ne {n} (e : xs ≠ []) : pad n xs ≠ [] := by simp [pad,e]

instance : WellFoundedRelation T := ⟨Below,wf⟩

theorem op_le_eval {xs : List T} (r : Regular xs) (g : Normal xs) (i : Nat) :
    op xs ≤ φ ((pad i xs).map next) := by
  let l := (pad i xs).map next
  have ne := pad_ne (n := i) (reg_ne r)
  have ca := (eval_aux _ (by simpa [l] using ne) (normNext (padNorm i g))).1
  have all : Bdd xs (φ l) := by
    intro a m
    exact lt_le (g _ m).lt_next (member_le (normNext (padNorm i g))
      (List.mem_map.mpr ⟨a,List.mem_append_right _ m,rfl⟩))
  apply le_nlt
  intro bad
  have lem (v : T) (eq : v = φ l) (hv : NF v) (p : Atom v) (b : v < op xs) : False := by
    cases hv with
    | zero => exact p.ne rfl
    | sum => change 2 ≤ (1:Nat) at p; omega
    | high j => exact irrefl _ (lt_trans b (op_high (eq.symm ▸ all)))
    | @term ys ry gy =>
      have cmp : ys.length < xs.length ∨ Smaller ys xs := by
        rcases split_lt b with ⟨t,mt,e⟩|⟨_,k⟩
        · have u := all t mt
          rw [← eq] at u
          exact (nlt e u).elim
        · rcases k with h|⟨_,h⟩
          · exact (Nat.lt_irrefl _ h).elim
          · exact h
      obtain ⟨j,ly⟩ := padLex i g r (reg_ne ry) cmp
      have low : Bdd ((pad j ys).map next) (φ l) := by
        intro t mt
        obtain ⟨x,m,rfl⟩ := List.mem_map.mp mt
        refine (eval_limit ne (padNorm i g)).closed ca.1 (padNorm j gy _ m) ?_
        rcases List.mem_append.mp m with m|m
        · rw [(List.mem_replicate.mp m).2]; exact Z_lt ca.2.1
        · rw [← eq]; exact op_lt m
      have h := ca.2.2 _ (normNext (padNorm j gy))
        (Cut.of_lex (bump_lt ly (padNorm j gy) (padNorm i g)) low)
      have le := op_le_eval ry gy j
      rw [eq] at le
      exact nlt le h
  exact lem _ rfl ca.1 ca.2.1 bad
termination_by (op xs)
decreasing_by exact b

noncomputable def diagonal (k : Nat) (x : T) := φ (x :: List.replicate k Z)
def Common (v : T) := NF v ∧ ∀ k, diagonal k v = v

theorem high_eval (n) (ne : xs ≠ []) (h : Normal xs) (b : Bdd xs (S n)) :
    φ xs < S n := by
  apply le_lt (eval_aux xs ne h).2.2
  apply op_high
  intro t m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact (lim_S n).closed (.high _) (h _ hx) (b _ hx)

theorem cut_zero {n : Nat} (p : Normal xs) (e : Cut v xs (List.replicate n Z)) : False := by
  induction n generalizing xs with
  | zero => cases e
  | succ n ih =>
    rw [List.replicate_succ] at e
    cases e with
    | lower t => exact nlt (normCONS.mp p).1.zle t
    | same h => exact ih (normCONS.mp p).2 h

theorem high_common (j : Nat) : Common (S j) := by
  refine ⟨.high _,?_⟩
  intro k
  have h := normCONS.mpr (show NF (S j) ∧ Normal (List.replicate k Z) from ⟨.high _,normZeros _⟩)
  apply eq_of_le _ (member_le h List.mem_cons_self)
  apply (eval_aux _ (by simp) h).2.1
  refine ⟨.high _,.high _,?_⟩
  intro ys g e
  cases e with
  | lower t tail =>
    apply high_eval j (by simp) g
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact t
    · exact tail _ m
  | same ht => exact (cut_zero (normCONS.mp g).2 ht).elim

theorem Common.atom (h : Common v) : Atom v := by
  have hn : Normal [v] := by simp [Normal,h.1]
  have := (eval_aux [v] (by simp) hn).1.2.1
  exact (h.2 0) ▸ (show Atom (diagonal 0 v) from this)

theorem Common.limit (h : Common v) : Lim v := by
  have hn : Normal [v] := by simp [Normal,h.1]
  have hz : Normal [Z] := by simp [Normal,NF.zero]
  have p := (eval_aux _ (by simp) hz).1
  have e : φ [Z] < φ [v] := (eval_aux [v] (by simp) hn).1.2.2 _ hz
    (.lower (Z_lt h.atom) (by simp [Bdd]) rfl)
  change φ [Z] < diagonal 0 v at e
  rw [h.2 0] at e
  exact limit_atom h.1 h.atom (le_lt (p.1.unit_le p.2.1) e)

theorem Common.all (h : Common v) (g : Normal xs) (ne : xs ≠ []) (b : Bdd xs v) :
    φ xs < v := by
  cases xs with
  | nil => contradiction
  | cons a l =>
    have hn : Normal (v :: List.replicate l.length Z) := normCONS.mpr ⟨h.1,normZeros _⟩
    have he := (eval_aux _ (by simp) hn).1
    change ClosedAt _ (diagonal l.length v) at he
    rw [h.2] at he
    exact he.2.2 _ g (.lower (b _ List.mem_cons_self) (fun _ m => b _ (List.mem_cons_of_mem _ m))
      (by simp))

theorem common_iff : Common v ↔ ∃ i, v = S i := by
  refine ⟨fun h => ?_,by rintro ⟨i,rfl⟩; exact high_common i⟩
  have ha := h.atom
  have hn := h.1
  cases hn with
  | zero => exact (ha.ne rfl).elim
  | sum => change 2 ≤ (1:Nat) at ha; omega
  | high j => exact ⟨j,rfl⟩
  | @term xs r g =>
    have e := op_le_eval r g 0
    have lt : φ (xs.map next) < op xs := by
      apply h.all (normNext g) (by simpa using reg_ne r)
      intro t m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact h.limit.closed h.1 (g _ hx) (op_lt hx)
    exact (nlt e lt).elim

/-- Enumerate the common fixed points, starting at index zero. -/
noncomputable def least (p : T → Prop) : T :=
  if h : ∃ v, p v then (min_witness p h).choose else Z

theorem least_eq {p : T → Prop} (h : p a) (lo : ∀ b, p b → a ≤ b) : least p = a := by
  have t : ∃ x, p x := ⟨a,h⟩
  rw [least,dif_pos t]
  exact eq_of_le ((min_witness p t).choose_spec.2 _ h) (lo _ (min_witness p t).choose_spec.1)

noncomputable def φω : Nat → T
  | 0 => least Common
  | j+1 => least fun t => Common t ∧ φω j < t

theorem φω_eq (j) : φω j = S j := by
  induction j with
  | zero =>
    rw [φω]
    apply least_eq (high_common _)
    intro b h
    obtain ⟨i,rfl⟩ := common_iff.mp h
    exact high_mono (Nat.zero_le _)
  | succ j ih =>
    rw [φω,ih]
    apply least_eq ⟨high_common _,high_lt (Nat.lt_succ_self _)⟩
    rintro b ⟨hb,lt⟩
    obtain ⟨i,rfl⟩ := common_iff.mp hb
    exact high_mono (Nat.lt_of_not_ge fun e => nlt (high_mono e) lt)

noncomputable def Λ := φω 3 ⊞ φω 0

end Phi

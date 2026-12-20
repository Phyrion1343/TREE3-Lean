import Phi.Growth

/-! Recover the usual finite Veblen recursion (with zero-based
enumeration) from the least-closure formulation in Phi.Veblen. -/
namespace Phi
open T Classical
variable {a b x v : T} {p q l ys : List T} {n : Nat}

def Principal (v : T) := v ≠ Z ∧ ∀ a b, NF a → NF b → a < v → b < v → a ⊞ b < v

theorem principal (h : NF v) : Principal v ↔ Atom v := by
  refine ⟨fun e => ?_,fun k => ⟨k.ne,fun _ _ u w s t => add_lt u w h s t k⟩⟩
  cases h with
  | zero => exact (e.1 rfl).elim
  | high i => exact .high _
  | term => exact .op _
  | sum ha pa hb ne lo =>
    have k := e.2 _ _ ha hb (plusL _ _) (plusR _ _)
    rw [sum_eq (.sum ha pa hb ne lo) pa] at k
    exact (irrefl _ k).elim

/-- With a prefix fixed, the last argument enumerates the additive
principal points fixed by every permitted earlier-coordinate substitution. -/
def Fixed (p : List T) (v : T) :=
  NF v ∧ Principal v ∧
    ∀ u a l, p = u ++ a::l → ∀ b, NF b → b < a →
      φ (u ++ b::v::List.replicate l.length Z) = v

def Entry (p : List T) (x v : T) :=
  Fixed p v ∧ ∀ y, NF y → y < x → φ (p ++ [y]) < v

theorem shift_cut (h : b < a) (g : Normal ys)
    (k : Cut v ys (p ++ b::v::List.replicate l.length Z)) :
    Cut v ys (p ++ a::(l++[x])) := by
  induction p generalizing ys with
  | nil =>
    simp only [List.nil_append] at *
    cases k with
    | lower r e len => exact .lower (lt_trans r h) e (by simpa [Nat.add_comm] using len)
    | same f =>
      cases f with
      | lower t e len =>
        refine .lower h ?_ (by simpa using len)
        intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact t
        exact e y m
      | same z => exact (cut_zero (normCONS.mp (normCONS.mp g).2).2 z).elim
  | cons t p ih =>
    simp only [List.cons_append] at *
    cases k with
    | lower f b len => exact .lower f b (by simpa using len)
    | same e => exact .same (ih (normCONS.mp g).2 e)

theorem fixed_of_closed (g : Normal p) (h : ClosedAt (p++[x]) v) : Fixed p v := by
  refine ⟨h.1,(principal h.1).mpr h.2.1,?_⟩
  rintro u a l rfl b nb lt
  have f := (normAPP.mp g).1
  have q : Normal (u ++ b::v::List.replicate l.length Z) :=
    normAPP.mpr ⟨f,normCONS.mpr ⟨nb,normCONS.mpr ⟨h.1,normZeros _⟩⟩⟩
  refine eq_of_le ((eval_aux _ (by simp) q).2.1 _ ?_) (member_le q (by simp))
  refine ⟨h.1,h.2.1,?_⟩
  intro ys gy e
  apply h.2.2 _ gy
  rw [List.append_assoc,List.cons_append]
  exact shift_cut lt gy e

theorem closed_of_entry (g : Normal p) (h : Entry p x v) : ClosedAt (p++[x]) v := by
  refine ⟨h.1.1,(principal h.1.1).mp h.1.2.1,?_⟩
  intro ys gy e
  suffices ∀ u l, p = u++l → ∀ t, Normal t → Cut v t (l++[x]) → φ (u++t) < v by
    exact this [] p rfl ys gy e
  intro u l
  induction l generalizing u with
  | nil =>
    intro eq t nt k
    rw [List.append_nil] at eq
    subst u
    cases k with
    | @lower b _ l _ lt _ len =>
      have le : l = [] := List.eq_nil_of_length_eq_zero len
      subst l
      exact h.2 _ (normCONS.mp nt).1 lt
    | same r => cases r
  | cons a l ih =>
    intro eq t nt k
    cases k with
    | same r =>
      have u' := ih (u++[a]) (by simpa using eq) _ (normCONS.mp nt).2 r
      simpa using u'
    | @lower b _ l' _ lt low len =>
      have nb := (normCONS.mp nt).1
      have z := h.1.2.2 u a l eq b nb lt
      have nu : Normal u := (normAPP.mp (eq ▸ g)).1
      have f : Normal (u++b::v::List.replicate l.length Z) :=
        normAPP.mpr ⟨nu,normCONS.mpr ⟨nb,normCONS.mpr ⟨h.1.1,normZeros _⟩⟩⟩
      have w := (eval_aux _ (by simp) f).1
      rw [z] at w
      apply w.2.2 _ (normAPP.mpr ⟨nu,nt⟩)
      apply cut_same
      apply Cut.same
      cases l' with
      | nil => simp at len
      | cons d r =>
        exact .lower (low d List.mem_cons_self) (fun _ m => low _ (List.mem_cons_of_mem _ m))
          (by simpa using len)

theorem φ_enumerates (g : Normal p) (h : NF x) :
    Entry p x (φ (p++[x])) ∧ ∀ v, Entry p x v → φ (p++[x]) ≤ v := by
  have u := eval_aux _ (by simp) (normAPP.mpr ⟨g,show Normal [x] by simp [Normal,h]⟩)
  refine ⟨⟨fixed_of_closed g u.1,?_⟩,fun _ m => u.2.1 _ (closed_of_entry g m)⟩
  intro y k l
  exact u.1.2.2 _ (normAPP.mpr ⟨g,by simp [Normal,k]⟩)
    (cut_same (.lower l (by simp [Bdd]) rfl) p)

theorem φ_strict (g : Normal p) (ha : NF a) (hb : NF b) (e : a < b) :
    φ (p++[a]) < φ (p++[b]) := (φ_enumerates g hb).1.2 a ha e

theorem φ_range (g : Normal p) : Fixed p v ↔ ∃ x, NF x ∧ φ (p++[x]) = v := by
  refine ⟨fun h => ?_,by rintro ⟨x,hx,rfl⟩; exact (φ_enumerates g hx).1.1⟩
  let D (b : T) := NF b ∧ v ≤ φ (p++[b])
  have dv : D v := ⟨h.1,member_le (normAPP.mpr ⟨g,show Normal [v] by simp [Normal,h.1]⟩) (by simp)⟩
  obtain ⟨x,hx,k⟩ := min_witness D ⟨v,dv⟩
  refine ⟨x,hx.1,eq_of_le ((φ_enumerates g hx.1).2 v ?_) hx.2⟩
  exact ⟨h,fun y hy e => lt_nle (fun b => nlt (k y ⟨hy,b⟩) e)⟩

theorem φ_zero (g : Normal l) (ne : l ≠ []) : φ (Z::l) = φ l := by
  induction l using listWF.induction with
  | h l ih =>
    have a := eval_aux _ (by simp) (normCONS.mpr ⟨NF.zero,g⟩)
    have b := eval_aux _ ne g
    apply eq_of_le
    · refine a.2.1 _ ⟨b.1.1,b.1.2.1,?_⟩
      intro ys h k
      cases k with
      | lower e => exact (nlt (normCONS.mp h).1.zle e).elim
      | same e =>
        have f := (normCONS.mp h).2
        rw [ih _ e.lt f e.ne]
        exact b.1.2.2 _ f e
    · refine b.2.1 _ ⟨a.1.1,a.1.2.1,?_⟩
      intro ys h k
      rw [← ih ys k.lt h k.ne]
      exact a.1.2.2 _ (normCONS.mpr ⟨.zero,h⟩) (.same k)

theorem φ_unit : φ [Z] = unit := by
  have a := eval_aux [Z] (by simp) (by simp [Normal,NF.zero])
  refine eq_of_le (a.2.1 _ ⟨.unit,.op _,?_⟩) (a.1.1.unit_le a.1.2.1)
  intro ys h k
  exact (cut_zero (n := 1) h k).elim

theorem φ_pad (n) (g : Normal l) (ne : l ≠ []) : φ (pad n l) = φ l := by
  induction n with
  | zero => rfl
  | succ n ih => exact (φ_zero (padNorm n g) (pad_ne ne)).trans ih

theorem op_bound (r : Regular l) (g : Normal l) : op l ≤ φ (l.map next) :=
  op_le_eval r g 0

theorem small_unit (h : NF a) (p : a < unit) : a = Z := by
  apply Classical.byContradiction
  intro e
  have l := next_le .zero h (h.pos e)
  unfold next at l
  rw [NF.unit.Zadd] at l
  exact nlt l p

theorem lex_zeros (g : Normal ys) (e : ys.length = n)
    (k : List.Lex Below ys (List.replicate n Z)) : False := by
  induction n generalizing ys with
  | zero => rw [List.eq_nil_of_length_eq_zero e] at k; cases k
  | succ n ih =>
    rw [List.replicate_succ] at k
    cases k with
    | nil => contradiction
    | rel r => exact nlt (normCONS.mp g).1.zle r
    | cons r => exact ih (normCONS.mp g).2 (Nat.succ.inj e) r

theorem diag_norm (n) : Normal (unit :: List.replicate n Z) :=
  normCONS.mpr ⟨.unit,normZeros _⟩

theorem below_arity (r : Regular l) (g : Normal l) (e : unit < op l)
    (h : op l < diag n) : l.length ≤ n := by
  rcases split_lt h with ⟨t,m,p⟩|⟨_,d⟩
  · rcases List.mem_cons.mp m with rfl|m
    · exact (nlt p e).elim
    rw [(List.mem_replicate.mp m).2] at p
    exact (nlt p (Z_lt (.op _))).elim
  rcases d with d|⟨_,d|⟨eq,k⟩⟩
  · exact (Nat.lt_irrefl _ d).elim
  · change l.length < (unit::List.replicate n Z).length at d
    simp at d; omega
  change l.length = (unit::List.replicate n Z).length at eq
  change List.Lex Below l (unit::List.replicate n Z) at k
  cases k with
  | nil => contradiction
  | rel lt =>
    have q := small_unit (normCONS.mp g).1 lt
    rcases r with r|r
    · subst_vars
      exact (irrefl _ e).elim
    · exact (r q).elim
  | cons p =>
    exact (lex_zeros (normCONS.mp g).2 (by simpa using eq) p).elim

theorem diag_eval (n) : diag n = diagonal n unit := by
  let u := diagonal n unit
  have h := eval_aux _ (by simp) (diag_norm n)
  have f : ClosedAt (unit :: List.replicate n Z) u := h.1
  have g : unit < u := by
    have z : Normal (Z::List.replicate n Z) := normCONS.mpr ⟨NF.zero,normZeros n⟩
    have p := (eval_aux _ (by simp) z).1
    apply le_lt (p.1.unit_le p.2.1)
    apply f.2.2 _ z
    exact .lower (Z_lt (.op _)) (fun _ m => by
      rw [(List.mem_replicate.mp m).2]; exact Z_lt f.2.1) rfl
  have lim := limit_atom f.1 f.2.1 g
  apply eq_of_le
  · apply le_nlt
    have lem (v : T) (hv : NF v) (p : Atom v) (eq : v = u) (bad : v < diag n) : False := by
      cases hv with
      | zero => exact p.ne rfl
      | high j => exact irrefl _ (lt_trans bad (diag_hi _ _))
      | sum => change 2 ≤ (1:Nat) at p; omega
      | @term ys r gy =>
        have ar := below_arity r gy (eq.symm ▸ g) bad
        let bump := ys.map next
        let tail := pad (n-ys.length) bump
        have norm : Normal tail := padNorm _ (normNext gy)
        have low : Bdd tail u := by
          intro a ha
          rcases List.mem_append.mp ha with m|m
          · rw [(List.mem_replicate.mp m).2]; exact Z_lt f.2.1
          obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
          exact lim.closed f.1 (gy _ mt) (eq ▸ op_lt mt)
        have z := f.2.2 _ (normCONS.mpr ⟨NF.zero,norm⟩)
          (.lower (Z_lt (.op _)) low (by simp [tail,pad,bump]; omega))
        have ne : bump ≠ [] := by simp [bump,reg_ne r]
        rw [φ_zero norm (pad_ne ne),φ_pad _ (normNext gy) ne] at z
        have le := op_bound r gy
        rw [eq] at le
        exact nlt le z
    exact lem _ f.1 f.2.1 rfl
  · apply h.2.1
    refine ⟨diagNF _,diag_atom _,?_⟩
    intro ys ny e
    cases e with
    | same z => exact (cut_zero (normCONS.mp ny).2 z).elim
    | @lower b _ l _ k bdd len =>
      have eq := small_unit (normCONS.mp ny).1 k
      subst b
      cases l with
      | nil => rw [φ_unit]; exact diag_gt _
      | cons a l =>
        have norm := (normCONS.mp ny).2
        rw [φ_zero norm (by simp)]
        apply le_lt (eval_aux _ (by simp) norm).2.2
        refine Below.root ?_ (.inr ⟨rfl,.inl ?_⟩)
        · intro t m
          obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
          exact (limit_atom (diagNF _) (diag_atom _) (diag_gt _)).closed
            (diagNF _) (norm _ mx) (bdd _ mx)
        · simp only [op,args,diag,List.length_map,List.length_cons,List.length_replicate] at *
          omega

end Phi

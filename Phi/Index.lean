import Phi.Uniform
namespace Phi
open Classical
variable {a b : T} {l : List T} {n : Nat}

/-- Ordinal addition in additive normal form. A final block smaller than
the first principal summand of the right argument is absorbed. -/
noncomputable def ordinalSum (a b : T) :=
  match parts b with
  | [] => a
  | t::r => pack ((parts a).takeWhile (fun s => decide (t ≤ s)) ++ t::r)

theorem ordinary_shift (h : NF a) (e : a ≤ V) :
    ordinalSum B a = B ⊞ a := by
  have k := head_sum (NF.high 3) (.high _) h (v_le_B e)
  have p := ((NF.high 3).add h).unpack
  rw [k] at p
  rw [ordinalSum,parts_S]
  cases f : parts a with
  | nil => rw [f] at p; exact p
  | cons t l =>
    have u : t ≤ B := by
      have m : t ∈ parts a := by rw [f]; simp
      have g := pack_mem m
      rw [h.unpack] at g
      exact trans g (v_le_B e)
    rw [f] at p
    simp [u,B] at *
    exact p

theorem ordinary_Λ : ordinalSum (φω 3) (φω 0) = Λ := by
  rw [φω_eq,φω_eq,sum_Λ]
  exact ordinary_shift (.high _) (refl _)

theorem ordinary_fs (n) :
    fundamental Λ n = ordinalSum (φω 3) (φ (unit :: List.replicate n Z)) := by
  rw [fundamental_Λ,φω_eq]
  change B ⊞ diagonal n unit = ordinalSum B (diagonal n unit)
  rw [← diag_eval,ordinary_shift (diagNF _) (.inl (diag_hi _ _))]

/-- Allow unnormalised natural sums anywhere in a term, including in a
coefficient. A witness records the actual cost of such an expression. -/
inductive Represents : T → Nat → Prop where
  | zero : Represents Z 1
  | high (j) : Represents (S j) 1
  | add {a b : T} {i j : Nat} : Represents a i → Represents b j →
      Represents (a ⊞ b) (1+i+j)
  | node (xs : List (T × Nat)) (regular : Regular (xs.map Prod.fst))
      (ok : ∀ p ∈ xs, Represents p.1 p.2) :
      Represents (op (xs.map Prod.fst)) (xs.length + (xs.map Prod.snd).sum)

theorem wts_map {xs : List (T × Nat)} (h : ∀ x ∈ xs, wt x.1 ≤ x.2) :
    wts (xs.map Prod.fst) ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons t l ih =>
    rw [List.map_cons,wts,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem Represents.bound (e : Represents a n) : NF a ∧ wt a ≤ n := by
  induction e with
  | zero => exact ⟨.zero,Nat.le_refl _⟩
  | high => exact ⟨.high _,by simp⟩
  | add _ _ p q =>
    exact ⟨p.1.add q.1,by have := wt_add p.1 q.1; have := p.2; have := q.2; omega⟩
  | node xs r _ ih =>
    refine ⟨.term r ?_,?_⟩
    · intro x m
      obtain ⟨p,k,rfl⟩ := List.mem_map.mp m
      exact (ih p k).1
    have p := List.length_pos_iff.mpr (reg_ne r)
    rw [wt_op,Nat.max_eq_right p,List.length_map]
    exact Nat.add_le_add_left (wts_map (fun _ m => (ih _ m).2)) _

theorem shortest (h : NF a) : Represents a (wt a) ∧ ∀ n, Represents a n → wt a ≤ n := by
  refine ⟨?_,fun _ e => e.bound.2⟩
  induction h with
  | zero => exact .zero
  | high j => rw [wt_S]; exact .high _
  | @term xs r _ ih =>
    have p := List.length_pos_iff.mpr (reg_ne r)
    have e (l : List T) : wts l = (l.map wt).sum := by
      induction l with
      | nil => rfl
      | cons t l h => simp [wts,h]
    rw [wt_op,Nat.max_eq_right p,e]
    have w := Represents.node (xs.map (fun x => (x,wt x))) (by simpa [Function.comp_def] using r)
      (by
        intro p m
        obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
        exact ih t k)
    simpa [Function.comp_def] using w
  | sum ha p hb ne lo i j =>
    rw [wt_plus,← sum_eq (.sum ha p hb ne lo) p]
    exact .add i j


def StrictValue (xs : List T) (v : T) :=
  NF v ∧ Principal v ∧ Bdd xs v ∧ ∀ ys, Regular ys → Normal ys →
    (ys.length < xs.length ∨ Smaller ys xs) → Bdd ys v → op ys < v

theorem op_minimum (r : Regular l) (g : Normal l) :
    StrictValue l (op l) ∧ ∀ v, StrictValue l v → op l ≤ v := by
  refine ⟨⟨.term r g,(principal (.term r g)).mpr (.op _),fun _ m => op_lt m,?_⟩,?_⟩
  · rintro ys _ _ (h|h) e
    · exact Below.root e (.inr ⟨rfl,.inl h⟩)
    · exact op_less h e
  · rintro v ⟨h,p,b,k⟩
    have q := (principal h).mp p
    apply le_nlt
    intro bad
    cases h with
    | zero => exact q.ne rfl
    | high j => exact irrefl _ (lt_trans bad (op_high b))
    | sum => change 2 ≤ (1:Nat) at q; omega
    | @term ys ry gy =>
      rcases split_lt bad with ⟨u,m,e⟩|⟨_,d⟩
      · exact nlt e (b _ m)
      rcases d with z|⟨_,d⟩
      · exact Nat.lt_irrefl _ z
      exact irrefl _ (k _ ry gy d (fun _ m => op_lt m))

end Phi

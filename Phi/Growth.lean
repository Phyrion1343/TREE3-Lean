import Phi.Veblen
import FGHIteration

namespace Phi
open T Classical
variable {a b c : T} {n x : Nat}

theorem sum_eq (h : NF (plus a b)) (p : Atom a) : a ⊞ b = plus a b := by
  unfold add
  rw [p.parts,List.singleton_append,← parts_plus,sort_eq h.ordered.1,h.unpack]

theorem head_sum (ha : NF a) (pa : Atom a) (hb : NF b) (le : b ≤ a) :
    parts (a ⊞ b) = a :: parts b := by
  rw [factors ha hb,pa.parts,List.singleton_append,sort_eq]
  exact List.pairwise_cons.mpr ⟨fun _ m => trans (hb.unpack ▸ pack_mem m) le,hb.ordered.1⟩

/-- The unshifted and shifted recursions joined at the initial term B. -/
noncomputable def f (a : T) : Nat → Nat :=
  match parts a with
  | [] => F a
  | x::xs => if x = B then G (pack xs) else F a

theorem f_small (ha : NF a) (l : a < B) : f a = F a := by
  unfold f
  split
  · rfl
  · rename_i x xs he
    have le : x ≤ a := by
      simpa only [ha.unpack] using (pack_mem (a := x) (xs := parts a) (by rw [he]; simp))
    rw [if_neg (show x ≠ B by rintro rfl; exact nlt le l)]

theorem f_shift (ha : NF a) (l : a ≤ B) : f (B ⊞ a) = G a := by
  rw [f,head_sum (.high _) (.high _) ha l]
  simp [ha.unpack]

theorem Λ_sum : Λ = plus (φω 3) (φω 0) := by
  rw [Λ,φω_eq,φω_eq]
  have p : NF (plus B V) := .sum (.high _) (.high _) (.high _) (Atom.high _).ne
    (by simp [V,B]; exact high_mono (by decide))
  exact sum_eq p (.high _)

theorem Λ_eq : f Λ = target := by
  rw [Λ,φω_eq,φω_eq]
  exact f_shift (.high _) (high_mono (by decide))

noncomputable abbrev two := next unit
noncomputable abbrev three := next two
theorem two_nf : NF two := NF.unit.next
theorem three_nf : NF three := two_nf.next
theorem three_cost : wt three ≤ 8 :=
  Nat.le_trans two_nf.next_wt (Nat.add_le_add_right NF.unit.next_wt 3)
theorem three_low (n) : three < S n :=
  (lim_S _).closed (.high _) two_nf ((lim_S _).closed (.high _) NF.unit
    (op_high (by simp; exact Z_lt (.high _))))

theorem F_one (x) : F unit x = 2*x+1 := by
  have e : next Z = unit := NF.unit.Zadd
  rw [← e,F,hier_succ _ _ .zero,hier_zero]
  suffices ∀ i j, iter Nat.succ i j = i+j by rw [this]; omega
  intro i j
  induction i generalizing j with
  | zero => rw [iter]; omega
  | succ i ih => rw [iter,ih]; omega

theorem F_two (x) : F two x + 1 = 2^(x+1)*(x+1) := by
  have it (i j) : iter (F unit) i j + 1 = 2^i*(j+1) := by
    induction i generalizing j with
    | zero => simp [iter]
    | succ i ih =>
      rw [iter,ih,F_one,Nat.pow_succ,Nat.mul_assoc]
      congr 1
  rw [F,two,hier_succ _ _ .unit]
  exact it _ _

theorem F_exp (hx : 1 ≤ x) : 2^(x+1) ≤ F two x := by
  have e := F_two x
  rw [Nat.mul_succ] at e
  have h := Nat.mul_pos (Nat.two_pow_pos (x+1)) hx
  omega

theorem iter_eq (g : Nat → Nat) (i j) :
    iter g i j = Tree3.Position.repeatFn g i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => rw [iter,Tree3.Position.repeatFn,ih]

theorem F_three (hx : 2 ≤ x) : 2^(2^(2^(x+1))) ≤ F three x := by
  rw [F,three,hier_succ _ _ two_nf,iter_eq]
  exact Tree3.Position.three_exponentials hx (fun _ => F_exp)

theorem G_triple (ha : NF a) (hx : 2 ≤ x) : 2^(2^(2^(x+1))) ≤ G a x :=
  Nat.le_trans (F_three hx)
    (F_G three_nf (three_low _) (by have := three_cost; omega) ha)

end Phi

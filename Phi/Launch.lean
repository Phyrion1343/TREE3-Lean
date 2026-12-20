import Phi.Rows
namespace Phi
open Tree3 Position Classical

def Done (i : Nat) (l : List RT) := ∀ z, F (S 1) 3 ≤ z → i+l.length ≤ target z
noncomputable def E := mf (next V)
noncomputable def first := F E 3
noncomputable def secondArg := F E first
def scale := overhead 20 + 2^100
variable {a b : T} {i j u v w z : Nat} {l : List RT} {P Q A : RT → Prop}
  {R : List RT → Prop} {c : Color}

theorem E_nf : NF E := (NF.high 0).next.mf
theorem E_lim : Lim E :=
  limit_atom E_nf (.op _) (op_lt List.mem_cons_self)
theorem E_small : E < S 1 :=
  (Small.mf (show Small 1 (next V) from
    ⟨(NF.high _).next,(lim_S _).closed (.high _) (.high _) (high_lt (by decide))⟩)).lt
theorem V_E : V < E := lt_trans (NF.high 0).lt_next (mf_more _)
theorem three_E : three < E := lt_trans (three_low _) V_E
theorem E_budget : wt (next E) ≤ 13 := by
  have k := E_nf.next_wt
  rw [E,wt_mf] at k
  have := (NF.high 0).next_wt
  unfold E
  unfold V at *
  rw [wt_S] at this
  omega

theorem pow2 {i j : Nat} (e : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) e

set_option exponentiation.threshold 65536 in
theorem first_big : 2^30000 ≤ first := by
  have e := Nat.le_trans (F_three (x := 3) (by decide))
    (F_le three_nf E_nf (.inl three_E) (by have := three_cost; omega))
  exact Nat.le_trans (n := 2^30000) (m := 2^(2^(2^(3+1)))) (pow2
    (show 30000 ≤ 2^(2^(3+1)) by decide)) e

set_option exponentiation.threshold 65536 in
theorem scale_big : 1000000*scale ≤ first := by
  have a : overhead 20 ≤ 2^10000 :=
    Nat.le_trans (m := 2^(20*(20+1)^2)) (overhead_bound 20) (pow2 (by decide))
  have b : 2^100 ≤ 2^10000 := pow2 (by decide)
  have k : scale ≤ 2^10001 := by
    exact Nat.le_trans (Nat.add_le_add a b) (Nat.le_of_eq (by rw [Nat.pow_succ 2 10000,Nat.mul_two]))
  apply Nat.le_trans _ first_big
  apply Nat.le_trans (Nat.mul_le_mul (show 1000000 ≤ 2^20 by decide) k)
  rw [← Nat.pow_add]
  exact pow2 (by decide)

theorem scale_pos : 1 ≤ scale := Nat.le_trans (overhead_pos 20) (Nat.le_add_right _ _)
theorem first_huge : 1000000 ≤ first := Nat.le_trans
  (Nat.le_mul_of_pos_right _ scale_pos) scale_big

theorem launch : F E secondArg ≤ F (S 1) 3 := by
  have k := F_le E_nf.next (.high 1) (.inl
    ((lim_S _).closed (.high _) E_nf E_small)) (x := 3) E_budget
  apply Nat.le_trans _ k
  rw [F,hier_succ _ _ E_nf]
  exact Nat.le_of_lt (F_gt E (F E secondArg))

theorem first_le : first ≤ F (S 1) 3 := Nat.le_trans (Nat.le_of_lt (F_gt E first))
  (Nat.le_trans (Nat.le_of_lt (F_gt E secondArg)) launch)

theorem second_le : secondArg ≤ F (S 1) 3 :=
  Nat.le_trans (Nat.le_of_lt (F_gt E secondArg)) launch

theorem Done.cons {x} (h : Done (i+1) l) : Done i (x::l) := by
  intro z p
  rw [List.length_cons,show i+(l.length+1) = i+1+l.length by omega]
  exact h _ p

theorem trivial_end (s : i+l.length ≤ 1000000) : Done i l := by
  intro z p
  exact Nat.le_trans s (Nat.le_trans first_huge (Nat.le_trans first_le (Nat.le_trans p
    (Nat.le_of_lt (G_gt V z)))))

def Rated (X : Space) (P : X.α → Prop) (b : T) (w : Nat) : Prop :=
  ∃ a, Rate X P a w ∧ a < b

theorem Rated.relax {X : Space} {P : X.α → Prop} (h : Rated X P a u) (e : u ≤ v) :
    Rated X P a v := by
  obtain ⟨b,g,t⟩ := h
  exact ⟨b,g.weaken e,t⟩

theorem Rated.sub {X : Space} {P Q : X.α → Prop} (h : Rated X P a u) (p : ∀ x, Q x → P x) :
    Rated X Q a u := by
  obtain ⟨b,g,t⟩ := h
  exact ⟨b,g.sub p,t⟩

theorem Rated.union {X : Space} {P Q : X.α → Prop} (h : Rated X P a u) (g : Rated X Q a v)
    (n : NF a) (at' : Atom a) : Rated X (fun x => P x ∨ Q x) a (1+u+v) := by
  obtain ⟨b,r,t⟩ := h
  obtain ⟨c,s,p⟩ := g
  exact ⟨_,r.union s,add_lt r.nf s.nf n t p at'⟩

theorem Rated.sum {X : Space} {P Q : X.α → Prop} (h : Rated X P (S j) u)
    (g : Rated X Q (S j) v) : Rated X (fun x => P x ∨ Q x) (S j) (1+u+v) :=
  h.union g (.high _) (.high _)

theorem Rated.prod {X Y : Space} {P : X.α → Prop} {Q : Y.α → Prop}
    (h : Rated X P (S j) u) (g : Rated Y Q (S j) v) :
    Rated (X.pair Y) (X.both Y P Q) (S j) (1+u+v) := by
  obtain ⟨b,r,t⟩ := h
  obtain ⟨d,s,p⟩ := g
  exact ⟨_,r.prod s,((Small.add ⟨r.nf,t⟩ ⟨s.nf,p⟩).pow).lt⟩

theorem Rated.bag (h : Rated Tree P (S j) u) : Rated Forest (All P) (S j) (u+1) := by
  obtain ⟨b,r,t⟩ := h
  exact ⟨_,r.bag,(Small.mf ⟨r.nf,t⟩).lt⟩

theorem Rated.pull {X Y : Space} {P : X.α → Prop} {Q : Y.α → Prop}
    (h : Rated Y Q a u) (e : X.α → Y.α → Prop)
    (cov : ∀ x, P x → ∃ y, Q y ∧ e x y ∧ Y.cost y ≤ X.cost x)
    (back : ∀ x y v z, e x y → e v z → Y.rel y z → X.rel x v) : Rated X P a u := by
  obtain ⟨b,r,t⟩ := h
  exact ⟨_,r.pull e cov back,t⟩

theorem Rated.up {X : Space} {P : X.α → Prop}
    (h : Rated X P a u) (p : a < b) : Rated X P b u := by
  obtain ⟨d,r,t⟩ := h
  exact ⟨_,r,lt_trans t p⟩

theorem small_end (h : Rated Tree P B w) (u : w ≤ 10000*scale)
    (r : Run sz Emb i l) (ok : All P l) (p : 1 ≤ i) (e : i ≤ 10) : Done i l := by
  intro z t
  obtain ⟨a,k,j⟩ := h
  exact k.low j r ok p (by have := first_le; have := scale_big; have := scale_pos; omega) (.high _)

theorem high_end (h : Rate Tree A B 11)
    (r : Run sz Emb i l) (ok : All A l) (p : 1 ≤ i) (e : i ≤ 10) : Done i l := by
  intro z t
  apply mixed_end (c := 0) (empty Tree) (Z_lt (.high _))
    (point (X := Forest) (P := (· = [])) (by rintro _ rfl _ rfl; exact Matches.nil _))
    (op_high (by simp [Z_lt (Atom.high _)])) h r _ p
  · have := first_le; have := first_huge; omega
  · exact fun x m => .inr ⟨x,[],ok _ m,rfl,.inl ⟨rfl,rfl⟩⟩

end Phi

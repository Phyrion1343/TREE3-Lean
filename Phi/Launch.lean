import Phi.Rows
import Phi.Compare
namespace Phi
open Tree3 Position Classical

noncomputable def E := mf (next V)
noncomputable def first := F three 3
noncomputable def secondArg := F β first
noncomputable def threshold := F three secondArg
def Done (i : Nat) (l : List RT) := ∀ z, threshold ≤ z → i+l.length ≤ target z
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
theorem three_β : three < β := lt_trans (three_low _) V_β

theorem pow2 {i j : Nat} (e : i ≤ j) : 2^i ≤ 2^j := Nat.pow_le_pow_right (by decide) e

set_option exponentiation.threshold 65536 in
theorem first_big : 2^30000 ≤ first := by
  have e := F_three (x := 3) (by decide)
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

theorem second_le : secondArg ≤ threshold := Nat.le_of_lt (F_gt _ _)
theorem first_le : first ≤ threshold :=
  Nat.le_trans (Nat.le_of_lt (F_gt β first)) second_le

theorem surplus {d : T} (hd : NF d) (e : three ≤ d) {n} (big : 5 ≤ n) :
    32*n+32 ≤ F d n := by
  have p := F_le two_nf hd (.inl (lt_le two_nf.lt_next e)) (x := n)
    (by have t := NF.unit.next_wt; rw [wt_unit] at t; unfold two; omega)
  have q := Nat.mul_le_mul_right (n+1) (show 64 ≤ 2^(n+1) from pow2 (i := 6) (by omega))
  rw [← F_two] at q
  omega

private theorem three_mono {x y : Nat} (le : x ≤ y) : F three x ≤ F three y := by
  have aux {j k : Nat} (u : j ≤ k) : F two j ≤ F two k := by
    have h := Nat.mul_le_mul (pow2 (Nat.succ_le_succ u)) (Nat.succ_le_succ u)
    rw [← F_two,← F_two] at h
    omega
  have it (m n i j) (k : m ≤ n) (p : i ≤ j) : iter (F two) m i ≤ iter (F two) n j := by
    induction m generalizing n i j with
    | zero => exact Nat.le_trans p (Nat.le_trans (Nat.le_add_right _ _) (gain _ (F_gt _) _ _))
    | succ m ih =>
      cases n with
      | zero => omega
      | succ n => rw [iter,iter]; exact ih n _ _ (Nat.le_of_succ_le_succ k) (aux p)
  rw [F,three,hier_succ _ _ two_nf,hier_succ _ _ two_nf]
  exact it _ _ _ _ (Nat.succ_le_succ le) le

private theorem second_cover : secondArg ≤ F β (F β 3) := by
  have big := first_huge
  have u : 32*first+32 ≤ F β 3 := by
    have k := F_le three_nf.next β_nf (next_le three_nf β_nf three_β)
      (x := 3) (by have := three_nf.next_wt; have := three_cost; omega)
    apply Nat.le_trans _ k
    rw [F,hier_succ _ _ three_nf]
    exact Nat.le_trans (surplus three_nf (refl _) (n := first) (by omega))
      (second (F_gt _) (by decide))
  obtain ⟨n,lt,w⟩ := fs_spec false β_nf β_lim first
  have := wt_β
  have k := F_sim n (x := first) (y := F β 3) (by omega)
  have j := F_le n.next β_nf (next_le n β_nf lt) (x := F β 3) (by have := n.next_wt; omega)
  have eq : secondArg = F (fs false β first) first := hier_lim _ _ β_nf β_lim _
  omega

theorem launch : 12*threshold+16 ≤ F (next β) 3 := by
  have g : first < secondArg := F_gt β first
  have := first_huge
  have e := second_cover
  have le : threshold ≤ F β (F β (F β 3)) := Nat.le_trans (three_mono e)
    (F_le three_nf β_nf (.inl three_β) (by have := three_cost; omega))
  have := second_le
  have v := surplus β_nf (.inl three_β) (n := F β (F β (F β 3))) (by omega)
  rw [F,hier_succ _ _ β_nf]
  change _ ≤ F β (F β (F β (F β 3)))
  omega

theorem next_cover : F (next β) 3 ≤ F (τ 2) 3 :=
  F_gap β_nf.next (τ_nf 2) (lt_trans V_β β_nf.lt_next)
    (next_le β_nf (τ_nf _) β_lt) (τ_small 2).lt (by have := β_nf.next_wt; have := wt_β; omega)

theorem previous_gap : 12*F (τ 2) 3+16 ≤ F (S 1) 3 := by
  have k := F_le (τ_nf 2).next (.high 1)
    (.inl ((lim_S _).closed (.high _) (τ_nf _) (τ_small 2).lt)) (x := 3)
    (by have s := (τ_nf 2).next_wt; rw [wt_τ] at s; omega)
  apply Nat.le_trans _ k
  rw [F,hier_succ _ _ (τ_nf 2)]
  apply Nat.le_trans _ (second (F_gt _) (by decide))
  change 12*F (τ 2) 3+16 ≤ F (τ 2) (F (τ 2) 3)
  have := launch
  have := next_cover
  have := surplus (n := F (τ 2) 3) (τ_nf 2) (.inl (lt_trans three_β β_lt)) (by omega)
  omega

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

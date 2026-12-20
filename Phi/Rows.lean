import Phi.Length
namespace Phi
open Tree3 RT Binary Position Classical

def Row (c : Color) (t x : RT) (k : List RT) :=
  (k = [] ∧ t = x) ∨ (k ≠ [] ∧ ∃ l, t = node c l ∧ l.Perm (x::k))

def Rows (c : Color) (A : RT → Prop) (R : List RT → Prop) (t : RT) :=
  ∃ x k, A x ∧ R k ∧ Row c t x k

variable {c : Color} {x y t s : RT} {k m : List RT} {a b : T} {i j u v z n : Nat}
  {L A : RT → Prop} {R : List RT → Prop} {l : List RT}

theorem Row.size (h : Row c t x k) : sz x + forestSize k ≤ sz t := by
  rcases h with ⟨rfl,rfl⟩|⟨_,p,rfl,e⟩
  · exact Nat.le_refl _
  · rw [sz,perm_cost e,forestSize]; omega
theorem Row.incl (h : Row c t x k) : Emb x t := by
  rcases h with ⟨_,rfl⟩|⟨_,p,rfl,e⟩
  · exact .refl _
  · exact below (e.symm.subset List.mem_cons_self)

theorem Row.link (h : Row c t x k) (g : Row c s y m) (p : Emb x y) (q : Matches Emb k m) :
    Emb t s := by
  rcases h with ⟨_,rfl⟩|⟨ne,f,rfl,e⟩
  · exact p.trans g.incl
  rcases g with ⟨rfl,_⟩|⟨_,r,rfl,d⟩
  · exact (ne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero q.len))).elim
  exact (perm_emb _ e).trans ((root_emb (q.cons p)).trans (perm_emb _ d.symm))

theorem Rate.rows (h : Rate Tree A a u) (g : Rate Forest R b v) (c) :
    Rate Tree (Rows c A R) (pow (a ⊞ b)) (1+u+v) := by
  refine (h.prod g).pull (fun t y => Row c t y.1 y.2) ?_ ?_
  · rintro t ⟨x,k,p,q,e⟩
    exact ⟨(x,k),⟨p,q⟩,e,e.size⟩
  · intro _ _ _ _ p q h
    exact p.link q h.1 h.2

def Mixed (c : Color) (L A : RT → Prop) (R : List RT → Prop) (t : RT) :=
  L t ∨ Rows c A R t

theorem initial_split (h : Rate Tree L a u) (ha : a < B)
    (g : Rate Forest R b v) (hb : b < V)
    (hA : Rate Tree A B 11)
    (e : Rows c A R t) (cost : sz t ≤ j)
    (hj : 1 ≤ j) (le : j ≤ z) (big : 256 ≤ z) (start : u+v+32 ≤ z) :
    ∃ L' R' a' b' u' v', Rate Tree L' a' u' ∧ a' < B ∧ Rate Forest R' b' v' ∧ b' < b ∧
      16*(u'+v'+32+(j+1)+1) ≤ 2^(2^(2^(z+1))) ∧
      ∀ s, Mixed c L A R s → ¬ Emb t s → Mixed c L' A R' s := by
  obtain ⟨x,k,px,pk,q⟩ := e
  obtain ⟨d,w,lt,cap,r⟩ := hA.cut px
  obtain ⟨f,y,lt',cap',r'⟩ := g.cut pk
  have p := h.union (r.rows g c)
  have dn : Small 3 d := ⟨r.nf,lt⟩
  have bn : Small 3 b := ⟨g.nf,Small.base ⟨g.nf,hb⟩⟩
  have an : Small 3 a := ⟨h.nf,ha⟩
  refine ⟨_,_,_,_,_,_,p,(an.add (dn.add bn).pow).lt,r',lt',?_,?_⟩
  · have v1 := q.size
    have v2 : z+1 ≤ (z+1)^2 := by
      rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    have t₁ := Nat.le_trans cap (overhead_mono
      (show 11+Tree.cost x ≤ 2*(z+1)^2 by change 11+sz x ≤ _; omega))
    have t₂ := Nat.le_trans cap' (overhead_mono
      (show v+Forest.cost k ≤ 2*(z+1)^2 by change v+forestSize k ≤ _; omega))
    have := overhead_pos (2*(z+1)^2)
    simpa only [Nat.one_mul] using split_budget (M := 1) (m := 1)
      (v := 1+u+(1+w+v)+y+32) big hj le (by decide) (by omega) (by omega) (by omega)
  · rintro s (p|⟨x',k',u',v',k⟩) bad
    · exact .inl (.inl p)
    by_cases t : Emb x x'
    · exact .inr ⟨_,_,u',⟨v',fun f => bad (q.link k t f)⟩,k⟩
    · exact .inl (.inr ⟨_,_,⟨u',t⟩,v',k⟩)

theorem mixed_length (h : Rate Tree L a u) (ha : a < B)
    (g : Rate Forest R b v) (hb : b < V) (hA : Rate Tree A B 11)
    (r : Run sz Emb i l) (ok : All (Mixed c L A R) l) (p : 1 ≤ i)
    (start : 16*(u+v+32+i+1) ≤ z) :
    i+l.length ≤ G (next b) z := by
  induction b using wf.induction generalizing L R l a i u v z with
  | h b ih =>
    rcases first_out L l with all|⟨k,t,m,rfl,q,bad⟩
    · exact h.low ha r all p (by omega) g.nf.next
    have lo := h.low (x := z) ha r.split.1 q p (by omega) g.nf
    obtain ⟨cost,avoid,tail⟩ := r.split.2.1.uncons
    have eq : G (next b) z = repeatFn (G b) (z+1) z := by
      rw [G,hier_succ _ _ g.nf,iter_eq]
    rw [eq,List.length_append,List.length_cons,show i+(k.length+(m.length+1)) =
      i+k.length+1+m.length by omega]
    refine consume_three (by omega) (fun _ => Nat.le_of_lt (G_gt _ _)) lo
      (fun _ e _ => G_triple g.nf (by omega)) ?_
    intro y pay
    have tag := (ok t (List.mem_append_right _ List.mem_cons_self)).resolve_left bad
    have big := G_gt b z
    obtain ⟨L',R',a',b',u',v',r',e,t',d,step,cover⟩ :=
      initial_split h ha g hb hA tag cost (by omega) lo (by omega) (by omega)
    have after := Nat.le_trans step pay
    have ok' : All (Mixed c L' A R') m := fun x mx =>
      cover _ (ok _ (List.mem_append_right _ (List.mem_cons_of_mem _ mx))) (avoid _ mx)
    exact Nat.le_trans (ih _ d r' e t' (lt_trans d hb) tail ok' (by omega) after)
      (G_le t'.nf.next g.nf (next_le t'.nf g.nf d)
        (by have := t'.nf.next_wt; have := t'.wt; omega))

theorem mixed_end (h : Rate Tree L a u) (ha : a < B)
    (g : Rate Forest R b v) (hb : b < V) (hA : Rate Tree A B 11)
    (r : Run sz Emb i l) (ok : All (Mixed c L A R) l) (p : 1 ≤ i)
    (start : 16*(u+v+32+i+1) ≤ z) : i+l.length ≤ target z := by
  have k := mixed_length h ha g hb hA r ok p start
  have w := g.wt
  have e := g.nf.next_wt
  rw [target_eq]
  exact Nat.le_trans k (G_le g.nf.next (diagNF _) (.inl
    (below_diag g.nf.next ((lim_S _).closed (.high _) g.nf hb) (by omega))) (by omega))

end Phi

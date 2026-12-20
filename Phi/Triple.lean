import Phi.Twice

/-! Three lexicographic counters. Repeating the previous children inside
each later one prevents an unordered matching from bypassing a counter. -/
namespace Phi.Seed.Triple
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark

structure Reg where
  a : T
  b : T
  c : T

def Ready (s : Reg) := Small 0 s.a ∧ Small 0 s.b ∧ Small 0 s.c
def Bound (r s : Reg) := r.a ≤ s.a ∧ (r.a = s.a → r.b ≤ s.b ∧ (r.b = s.b → r.c ≤ s.c))
def Down (r s : Reg) := r.a < s.a ∨ r.a = s.a ∧ (r.b < s.b ∨ r.b = s.b ∧ r.c < s.c)

variable {r s t : Reg} {a b c d e f u v : RT} {x y z q : Nat}

theorem self (s) : Bound s s := ⟨refl _,fun _ => ⟨refl _,fun _ => refl _⟩⟩

theorem Down.extend (h : Down s t) (k : Bound r s) : Down r t := by
  rcases h with lt|⟨eq,l⟩
  · exact .inl (le_lt k.1 lt)
  rcases k.1 with lt|e
  · exact .inl (lt_le lt (.inr eq))
  refine .inr ⟨e.trans eq,?_⟩
  rcases l with lt|⟨eq,l⟩
  · exact .inl (le_lt (k.2 e).1 lt)
  rcases (k.2 e).1 with lt|j
  · exact .inl (lt_le lt (.inr eq))
  exact .inr ⟨j.trans eq,le_lt ((k.2 e).2 j) l⟩

theorem Down.bound (h : Down r s) : Bound r s := by
  rcases h with lt|⟨e,lt|⟨j,l⟩⟩
  · exact ⟨.inl lt,fun k => (nle lt (.inr k.symm)).elim⟩
  · exact ⟨.inr e,fun _ => ⟨.inl lt,fun k => (nle lt (.inr k.symm)).elim⟩⟩
  · exact ⟨.inr e,fun _ => ⟨.inr j,fun _ => .inl l⟩⟩

def fork (a b : RT) := node 0 [a,b]
theorem fork_plain (h : Pale a) (g : Pale b) : Pale (fork a b) :=
  ⟨absent_node (by decide) (by simp [All,h.1,g.1]),absent_node (by decide) (by simp [All,h.2,g.2])⟩

theorem fork_cancel (h : Emb (fork a b) (fork a c)) : Emb b c := by
  rcases Emb.node_iff.mp h with ⟨t,m,e⟩|⟨_,f,hf,g⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (Nat.not_le.mpr (child_lt (x := t) (y := fork t b) List.mem_cons_self) e.size_le).elim
    · exact (below (List.mem_cons_of_mem a List.mem_cons_self)).trans e
  · have k : tally b [a,b] ≤ tally b [a,c] := by
      refine slot_sum f hf ?_
      intro i
      by_cases p : Emb b ([a,b].get i)
      · rw [tick p,tick (p.trans (g i))]
        exact Nat.le_refl _
      · rw [miss p]; exact Nat.zero_le _
    simp only [cons,empty,tick (Emb.refl _)] at k
    exact Classical.byContradiction fun n => by rw [miss n] at k; omega

theorem ordered (h : Valid [d,e,f]) (i : Emb a b) (j : Emb b c)
    (k : Emb (R [a,b,c]) (R [d,e,f])) :
    Emb a d ∧ (a = d → Emb b e ∧ (b = e → Emb c f)) := by
  constructor
  · have t := tally_le h k a
    simp only [cons,empty,tick (Emb.refl _),tick i,tick (i.trans j)] at t
    have := one a e
    have := one a f
    exact Classical.byContradiction fun n => by rw [miss n] at t; omega
  rintro rfl
  constructor
  · have t := tally_le h k b
    simp only [cons,empty,tick (Emb.refl _),tick j] at t
    have := one b f
    exact Classical.byContradiction fun n => by rw [miss n] at t; omega
  rintro rfl
  exact cancel (k := [a,b]) h k

noncomputable def mid (s : Reg) := fork (C s.a) (C s.b)
noncomputable def last (s : Reg) (u : RT) := box (fork (mid s) (C s.c)) u
noncomputable def slots (s : Reg) (u : RT) := [C s.a,mid s,last s u]
noncomputable def emit (s : Reg) (u : RT) := R (slots s u)

theorem pale (h : Ready s) (k : K 0 u) : Pale (C s.a) ∧ Pale (mid s) ∧ Pale (last s u) := by
  have p := plain_C h.1
  have m := fork_plain p (plain_C h.2.1)
  exact ⟨p,m,box_plain (fork_plain m (plain_C h.2.2)) k⟩

theorem valid (h : Ready s) (k : K 0 u) : Valid (slots s u) := by
  obtain ⟨a,b,c⟩ := pale h k
  simp [slots,Valid,All,plain a.1 a.2,plain b.1 b.2,plain c.1 c.2]

theorem clear (h : Ready s) (k : K 0 u) : Clear (emit s u) := by
  obtain ⟨a,b,c⟩ := pale h k
  refine ⟨_,rfl,valid h k,?_⟩
  simp [slots,cons,empty,miss (u := I) a.1,miss (u := I) b.1,miss (u := I) c.1,
    miss (safe_of_plain a.1),miss (safe_of_plain b.1),miss (safe_of_plain c.1)]

theorem separates (h : Ready s) (g : Ready r) (k : K 0 v) (d : Down r s) :
    ¬ Emb (emit s u) (emit r v) := by
  intro e
  have p := ordered (a := C s.a) (b := mid s) (c := last s u) (valid g k)
    (below List.mem_cons_self) ((show Emb (mid s) (fork (mid s) (C s.c)) from below List.mem_cons_self).trans
      (below List.mem_cons_self)) e
  rcases d with l|⟨i,d⟩
  · exact nlt (reflect h.1.nf g.1.nf h.1.base g.1.base p.1) l
  have t := p.2 (congrArg C i.symm)
  rcases d with l|⟨j,l⟩
  · have eq := t.1
    unfold mid at eq
    rw [i] at eq
    exact nlt (reflect h.2.1.nf g.2.1.nf h.2.1.base g.2.1.base (fork_cancel eq)) l
  have eq : mid s = mid r := by unfold mid; rw [i,j]
  have z := (box_reflect k (t.2 eq)).1
  rw [← eq] at z
  exact nlt (reflect h.2.2.nf g.2.2.nf h.2.2.base g.2.2.base (fork_cancel z)) l

def Zone (s : Reg) (u : RT) := lastZone u ∨ ∃ r, Ready r ∧ Bound r s ∧ ∃ v, K 0 v ∧ u = emit r v
def Won (q : Nat) (s : Reg) (y : Nat) :=
  ∃ l, Run sz Emb q l ∧ All (Zone s) l ∧ target y < q+l.length

def weight (s : Reg) := 64+wt s.a+wt s.b+wt s.c
def cost (s : Reg) (x : Nat) := weight s + 4*x
noncomputable def fee (s : Reg) := 11+4*sz (C s.a)+3*sz (C s.b)+2*sz (C s.c)
def Can (s : Reg) (x y : Nat) := ∀ q, budget (cost s x) ≤ q → Won q s y
def Go (s : Reg) (x : Nat) (r : Reg) (y : Nat) :=
  ∀ z, Can r y z → Can s x z

theorem Go.join (p : Go s x r y) (h : Go r y t z) : Go s x t z :=
  fun i g => p i (h i g)

theorem Zone.clear (h : Zone s u) : Clear u := by
  rcases h with h|⟨r,b,_,v,k,rfl⟩
  · exact Seed.Zone.clear (i := 0) (.inl h)
  · exact Triple.clear b k

theorem block (h : Ready s) (d : Down r s) {p : Nat}
    (pay : p + fee s = q) (room : 100 ≤ p) (next : cost r y ≤ 512*p)
    (g : Can r y z) : Won q s z := by
  obtain ⟨w,rw,kw,eq⟩ := K_lower 0 (p := p) (by omega)
  have run : Run sz Emb q (w.map (emit s)) := by
    apply rw.map_offset (e := fee s) _ (Nat.le_of_eq pay)
    · intro t _
      simp only [emit,slots,mid,last,box,fork,R,sz,forestSize,fee,show sz mark = 4 by rfl]
      omega
    · intro x _ y m e
      have t := cancel (k := [C s.a,mid s]) (a := last s x) (b := last s y)
        (valid h (kw _ m)) e
      exact (box_reflect (kw _ m) t).2 rfl
  have b := comb_pay room next
  obtain ⟨l,rl,v,lt⟩ := g (q+(w.map (emit s)).length) (by rw [List.length_map]; omega)
  refine ⟨_ ++ l,run.append rl ?_,?_,?_⟩
  · intro a m t n e
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    rcases v _ n with ⟨f,rfl,j,k,_⟩|⟨i,j,b,y,ky,rfl⟩
    · have z := degree (l := slots s u) j e
      rw [k] at z
      exact (by decide : ¬ 3 ≤ 2) z
    · exact separates h j ky (d.extend b) e
  · intro t m
    rcases List.mem_append.mp m with a|a
    · obtain ⟨u,f,rfl⟩ := List.mem_map.mp a
      exact .inr ⟨_,h,self _,_,kw _ f,rfl⟩
    · rcases v _ a with u|⟨i,j,k,u⟩
      · exact .inl u
      · exact .inr ⟨_,j,(d.extend k).bound,u⟩
  · rw [List.length_append,← Nat.add_assoc]; exact lt

theorem move (h : Ready s) (d : Down r s)
    (e : cost r y ≤ 32*(cost s x+1)^2) : Go s x r y := by
  intro z g q b
  let n := cost s x
  have hi : 64 ≤ n := by unfold n cost weight; omega
  have mul : 64*n ≤ n*n := Nat.mul_le_mul_right n hi
  have f : 16*space n ≤ q := by
    apply Nat.le_trans _ b
    unfold budget space
    rw [show 16 = 2^4 by decide,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change 4+4*n^2 ≤ 16*n^2
    rw [Nat.pow_two]; omega
  have a (u) (k : Small 0 u) (le : wt u ≤ n) : sz (C u) ≤ space n :=
    Nat.le_trans (size_bound k.nf k.base) (space_mono le)
  have v := a _ h.1 (by unfold n cost weight; omega)
  have w := a _ h.2.1 (by unfold n cost weight; omega)
  have t := a _ h.2.2 (by unfold n cost weight; omega)
  have p : 2^n ≤ space n := by
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.pow_two]; omega
  have j := double_exponent n (by omega)
  change 32*(cost s x+1)^2 ≤ 2^n at j
  have l := Nat.lt_two_pow_self (n := n)
  apply block h d (p := q-fee s) _ _ _ g <;> unfold fee <;> omega

theorem finish {y x : Nat} (le : y ≤ x) : Can ⟨Z,Z,Z⟩ x y := by
  intro q h
  have k : budget (60+4*y) ≤ q := by
    apply Nat.le_trans _ h
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold cost weight; omega
  obtain ⟨s,z,tr,b,u⟩ := final_run k
  obtain ⟨l,r,e,v⟩ := expand_trace tr
  exact ⟨_,r,fun _ m => .inl (emitted_last b (e _ m)),by omega⟩

end Phi.Seed.Triple

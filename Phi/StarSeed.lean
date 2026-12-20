import Phi.Term
import Phi.Offsets
import Phi.Legs
import Phi.Fixed

/-! A star tests the arity of every subterm of a code.
Three copies allow the initial block to avoid materialising the code. -/
namespace Phi.Seed.Triple
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {a : T} {n x : Nat} {u v : RT}

theorem offset_cost (h : NF a) (lo : a < V) (ne : a ≠ Z) : 2 ≤ wt a := by
  cases h with
  | zero => contradiction
  | high i => exact (nlt (high_mono (by omega)) lo).elim
  | @term xs reg _ =>
    have := List.length_pos_iff.mpr (reg_ne reg)
    have := wts_len xs
    rw [wt_op]; omega
  | @sum a b _ _ _ _ _ => rw [wt_plus]; have := wt_pos a; omega

theorem half_diag (p : 2 ≤ n) (h : NF a) (l : a < S 0) (s : wt a ≤ 2*n+2) : a < diag n := by
  induction h with
  | zero => exact Z_lt (diag_atom _)
  | high j =>
    cases j
    · exact (irrefl _ l).elim
    · exact (irrefl _ (lt_trans (high_lt (by omega)) l)).elim
  | @term xs r g ih =>
    have ar : xs.length ≤ n := by
      rw [wt_op] at s
      cases xs with
      | nil => simp
      | cons b l' =>
        rcases r with r|r
        · subst l'; simp; omega
        have u := offset_cost (normCONS.mp g).1 (lt_trans (op_lt List.mem_cons_self) l) r
        have v := wts_len l'
        rw [wts,List.length_cons] at s
        rw [List.length_cons]; omega
    apply Below.root
    · intro t ht
      exact ih t ht (lt_trans (op_lt ht) l) (Nat.le_trans (Nat.le_of_lt (wt_child ht)) s)
    · refine .inr ⟨rfl,.inl ?_⟩
      simp only [op,diag,T.args,List.length_cons,List.length_replicate]
      omega
  | sum _ _ _ _ _ i j =>
    rw [wt_plus] at s
    exact plus_lt (diag_atom _) (i (lt_trans (plusL _ _) l) (by omega))
      (j (lt_trans (plusR _ _) l) (by omega))

theorem two_mass : mass (blocks 2) = 4 := by rw [mass,blocks_parts]; rfl

theorem fine_block (x : Nat) :
    ∃ a, Small 0 a ∧ wt a ≤ 3*x+4 ∧ F κ x = F (blocks 2 ⊞ a) x := by
  obtain ⟨g,t,w⟩ := fs_spec false κ_nf κ_spec.1 x
  have hi : blocks 2 ≤ fs false κ x := fs_max κ_nf κ_spec.1 (by simp)
    ⟨blocks_nf 2,blocks_inc 2,by have := two_weight; have := wt_pos κ; omega⟩
  obtain ⟨a,h,e⟩ := strip_blocks 2 g t hi
  refine ⟨a,h,?_,by rw [F,hier_lim _ _ κ_nf κ_spec.1,e]⟩
  rw [e] at w
  have m := add_cost (blocks_nf 2) h.nf
  rw [two_mass,((blocks_nf 2).add h.nf).cost,h.nf.cost] at m
  by_cases z : a = Z
  · rw [z,wt_Z]; omega
  rw [if_neg z] at m
  have := wt_κ
  split at m <;> omega

theorem branch_short {l} (h : Branch a l) (lt : a < diag n) (p : 2 ≤ n) :
    l.length ≤ n+2 := by
  cases h with
  | sum => simp
  | @large xs r g =>
    rw [slots_len]
    have u := (NF.term r g).unit_le (.op _)
    rcases u with k|k
    · exact Nat.add_le_add_right (below_arity r g k lt) 2
    · have t : [Z] = xs := congrArg T.args k
      rw [← t]; simp; omega

theorem exclude_star (p : 2 ≤ n) (h : NF a) (l : a < diag n) :
    ¬ Emb (star 0 (n+3)) (C a) := by
  induction a using wf.induction with
  | h a ih =>
    intro e
    rcases shapes h with rfl|⟨i,rfl⟩|⟨xs,b⟩
    · have s := e.size_le
      rw [star_size,C_Z,show sz (leaf 0) = 1 by rfl] at s
      omega
    · exact irrefl _ (lt_trans l (diag_hi _ i))
    rw [b.enc] at e
    rcases Emb.node_iff.mp e with ⟨t,m,g⟩|⟨_,f,i,_⟩
    · obtain ⟨z,y,rfl⟩ := List.mem_map.mp m
      obtain ⟨k,d,_⟩ := b.good y
      exact ih _ d k (lt_trans d l) g
    · have s := slot_length f i
      rw [List.length_replicate,List.length_map] at s
      have := branch_short b l p
      omega

def fan (n : Nat) (u : RT) := node 0 (u :: List.replicate (n+2) (leaf 0))
def gate (n : Nat) (u : RT) := R [star 0 (n+3),star 0 (n+3),fan n u]

theorem fan_size (n) (u) : sz (fan n u) = sz u + (n+3) := by
  have m := star_size 0 (n+2)
  rw [star,sz] at m
  rw [fan,sz,forestSize]; omega

theorem leaf_in (k : Pale v) : Emb (leaf 0) v := by
  have choices : ∀ c : Color, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases choices (color v) with e|e|e
  · exact root_leaf e
  · exact (k.1 (root_leaf e)).elim
  · exact (k.2 (root_leaf e)).elim

theorem star_fan (n) (k : Pale u) : Emb (star 0 (n+3)) (fan n u) := by
  rw [star,List.replicate_succ]
  exact Emb.node_iff.mpr (.inr ⟨rfl,.cons (leaf_in k) (.refl Emb.refl _)⟩)

theorem fan_back (k : Pale v) (h : Emb (fan n u) (fan n v)) : Emb u v := by
  have g (t) (m : t ∈ v :: List.replicate (n+2) (leaf 0)) : Emb t v := by
    rcases List.mem_cons.mp m with rfl|m
    · exact .refl _
    rw [(List.mem_replicate.mp m).2]
    exact leaf_in k
  rcases Emb.node_iff.mp h with ⟨t,m,e⟩|⟨_,f,_,e⟩
  · exact (show Emb u (fan n u) from below List.mem_cons_self).trans (e.trans (g _ m))
  · exact (e 0).trans (g _ (List.get_mem _ (f 0)))

theorem gate_clear (n) (k : Pale u) : Clear (gate n u) := by
  have a : Pale (star 0 (n+3)) := ⟨star_absent (by decide) _,star_absent (by decide) _⟩
  have aux (c : Color) (ne : c ≠ 0) : Absent c (fan n u) := by
    apply absent_node ne
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · have choices : ∀ c : Color, c ≠ 0 → c = 1 ∨ c = 2 := by decide
      rcases choices c ne with rfl|rfl
      · exact k.1
      · exact k.2
    rw [(List.mem_replicate.mp m).2]
    exact absent_leaf ne
  have b : Pale (fan n u) := ⟨aux _ (by decide),aux _ (by decide)⟩
  refine ⟨_,rfl,?_,?_⟩
  · simp [Valid,Comb.All,plain a.1 a.2,plain b.1 b.2]
  simp [cons,empty,miss (u := I) a.1,miss (u := I) b.1,
    miss (safe_of_plain a.1),miss (safe_of_plain b.1)]

theorem gate_valid (n) (k : Pale u) :
    Valid [star 0 (n+3),star 0 (n+3),fan n u] := by
  obtain ⟨l,e,v,_⟩ := gate_clear n k
  unfold gate R at e
  cases e
  exact v

def Short (t : RT) := Clear t ∧ ∃ l, t = R l ∧ Valid l ∧ l.length ≤ 3

set_option exponentiation.threshold 65536 in
theorem pay8 {z : Nat} (h : z ≤ 2^52) : budget z ≤ 2^(Tree3.tower (8-3)+2) := by
  apply pow2
  apply Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left h 2))
  rw [show 16*(2^52)^2 = 2^108 by decide]
  exact Nat.le_trans (pow2 (by decide : 108 ≤ 65536)) (Nat.le_add_right _ _)

theorem fuel8 {z : Nat} (h : z ≤ 2^52) :
    ∃ l, Run sz Emb 8 l ∧ Comb.All (K 0) l ∧ budget z ≤ 8+l.length := by
  obtain ⟨l,r,k,e⟩ := K_lower 0 (p := 8) (by decide)
  exact ⟨l,r,k,e.symm ▸ pay8 h⟩

theorem fuel5 {z : Nat} (h : z ≤ 2^52) :
    ∃ l, Run sz Emb 5 l ∧ Comb.All Pale l ∧ budget z ≤ 5+l.length := by
  obtain ⟨l,r,k,e⟩ := fuel8 h
  let a := star 0 4
  let b := star 0 3
  have p : Pale a := ⟨star_absent (by decide) _,star_absent (by decide) _⟩
  have q : Pale b := ⟨star_absent (by decide) _,star_absent (by decide) _⟩
  have m : Pale (up 0 b) := ⟨absent_up (by decide) q.1,absent_up (by decide) q.2⟩
  have t : ¬ Emb a b := fun f => (by decide : ¬ 5 ≤ 4) f.size_le
  have n : ¬ Emb a (up 0 b) := by
    intro f
    rcases Emb.node_iff.mp f with ⟨x,g,u⟩|⟨_,f,i,_⟩
    · rw [List.mem_singleton.mp g] at u; exact t u
    · exact (by decide : ¬ 4 ≤ 1) (slot_length f i)
  refine ⟨a::up 0 b::b::l,.cons (by decide) ?_ (.cons (by decide) ?_ (.cons (by decide) ?_ r)),
    ?_,by rw [List.length_cons,List.length_cons,List.length_cons]; omega⟩
  · intro x g
    rcases List.mem_cons.mp g with rfl|g
    · exact n
    rcases List.mem_cons.mp g with rfl|g
    · exact t
    exact star_not_K (by decide : 3 ≤ 4) (k _ g)
  · intro x g f
    rcases List.mem_cons.mp g with rfl|g
    · exact (by decide : ¬ 5 ≤ 4) f.size_le
    exact star_not_K (by decide : 3 ≤ 3) (k _ g) ((sub_up 0 b).trans f)
  · intro x g
    exact star_not_K (by decide : 3 ≤ 3) (k _ g)
  · intro x g
    simp only [List.mem_cons] at g
    rcases g with rfl|rfl|rfl|g
    · exact p
    · exact m
    · exact q
    · exact ⟨plain_fig (by decide) (k _ g),plain_fig (by decide) (k _ g)⟩

theorem gate_run (q : Nat) (hx : x ≤ 187649984473766)
    (lo : 2 ≤ n) (hi : 3*x+4 ≤ 2*n+2) (room : 5+(7+3*(n+3)) ≤ q) {y} (bound : y ≤ F κ x) :
    ∃ l, Run sz Emb q l ∧ Comb.All Short l ∧ target y < q+l.length := by
  obtain ⟨a,k,w,e⟩ := fine_block x
  have l := half_diag lo k.nf k.lt (by omega)
  have d : pow a < diag n := pow_close (by simp; omega) l
  have p := high k (Small.zero 0) x
  rw [k.pow.nf.Zadd,← e] at p
  obtain ⟨w',rw',kw,b⟩ := fuel5 (z := cost ⟨pow a,Z,Z⟩ x)
    (by simp only [cost,weight,wt_pow,wt_Z]; omega)
  have run : Run sz Emb q (w'.map (gate n)) := by
    apply rw'.map_offset (e := 7+3*(n+3)) _ room
    · intro t _
      simp only [gate,R,sz,forestSize,star_size,fan_size,show sz mark = 4 by rfl]
      omega
    · intro t _ u mu emb
      exact fan_back (kw _ mu) (cancel (k := [star 0 (n+3),star 0 (n+3)])
        (a := fan n t) (b := fan n u) (gate_valid n (kw _ mu)) emb)
  obtain ⟨l,rl,v,lt⟩ := p _ (finish bound) (q+(w'.map (gate n)).length)
    (by rw [List.length_map]; exact Nat.le_trans b (Nat.add_le_add_right (by omega : 5 ≤ q) _))
  refine ⟨_ ++ l,run.append rl ?_,?_,?_⟩
  · intro t m u mu emb
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp m
    rcases v _ mu with ⟨f,rfl,h,e,_⟩|⟨r,h,g,y,ky,rfl⟩
    · have s := degree (l := [star 0 (n+3),star 0 (n+3),fan n z]) h emb
      rw [e] at s
      exact (by decide : ¬ 3 ≤ 2) s
    · exact exclude_star lo h.1.nf (le_lt g.1 d)
        (ordered (a := star 0 (n+3)) (valid h ky) (.refl _) (star_fan n (kw _ j)) emb).1
  · intro t m
    rcases List.mem_append.mp m with j|j
    · obtain ⟨z,k,rfl⟩ := List.mem_map.mp j
      exact ⟨gate_clear n (kw _ k),_,rfl,gate_valid n (kw _ k),Nat.le_refl 3⟩
    refine ⟨(v _ j).clear,?_⟩
    rcases v _ j with ⟨f,rfl,h,e,_⟩|⟨r,h,_,y,ky,rfl⟩
    · exact ⟨_,rfl,h,by omega⟩
    · exact ⟨_,rfl,valid h ky,Nat.le_refl 3⟩
  · rw [List.length_append,← Nat.add_assoc]; exact lt

theorem star_lower {y} (hx : x ≤ 187649984473766) (bound : y ≤ F κ x) : target y < TREE3 := by
  obtain ⟨w,hw,szw⟩ := Legs.long_seed
  have one : Run sz Emb 12 (w.map fourSlot) := by
    apply hw.1.map_offset (e := 8) _ (by decide)
    · intro t _
      simp only [fourSlot,R,sz,forestSize,show sz mark = 4 by rfl,show sz O = 1 by rfl]
      omega
    · intro t _ u m a
      exact cancel (k := [O,O,O]) (val_four (hw.2 _ m)) a
  obtain ⟨l,r,v,g⟩ := gate_run (12+(w.map fourSlot).length) hx
    (n := 281474976710650) (by decide) (by omega) (by rw [List.length_map]; omega) bound
  have run := one.append r (by
    intro t m u k h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,rfl,p,d⟩ := (v _ k).2
    have := degree (l := [O,O,O,a]) p h
    change 4 ≤ f.length at this
    omega)
  have a := start_clear run (by
    intro t m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨u,k,rfl⟩ := List.mem_map.mp p
      exact four_clear (hw.2 _ k)
    · exact (v _ p).1)
  have s := H_bound (b := []) ⟨a.1,a.2,by intro t _ b m; cases m⟩
  rw [List.length_append,List.length_append,show starter.length = 10 by rfl] at s
  rw [exact_value]
  have := tower_gt (H [] 2)
  omega

end Phi.Seed.Triple

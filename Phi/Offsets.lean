import Phi.Triple
import Phi.Power

/-! Fundamental sequences on a block V·j + a. The offset is recovered
from the actual maximum defining fs, with a bound on its norm. -/
namespace Phi.Seed.Triple
open Tree3 Position RT Comb Exact Classical
variable {a b t u v : T} {j x : Nat}

theorem blocks_add (j) : blocks j ⊞ V = blocks (j+1) := comm _ _

theorem strip_blocks (j : Nat) (ha : NF a) (le : a < blocks (j+1)) (hi : blocks j ≤ a) :
    ∃ b, Small 0 b ∧ a = blocks j ⊞ b := by
  induction j generalizing a with
  | zero =>
    rw [blocks,blocks,(NF.high 0).addZ] at le
    exact ⟨_,⟨ha,le⟩,ha.Zadd.symm⟩
  | succ j ih =>
    have big : V ≤ a := trans (le_add (.high 0) (blocks_nf j)) hi
    have ne : a ≠ Z := fun h => nlt big (h.symm ▸ Z_lt (.high _))
    obtain ⟨t,u,n,p,g,rfl,bound⟩ := lead ha ne
    have lo : V ≤ t := by
      apply le_nlt
      intro l
      apply nlt big
      apply pack_lt (.high _)
      intro x m
      rcases List.mem_append.mp ((sort_perm _).subset m) with v|v
      · rw [p.parts] at v
        rw [List.mem_singleton.mp v]; exact l
      · exact le_lt (bound _ v) l
    have up : t ≤ V := le_nlt fun k =>
      nlt (le_add n g) (lt_trans le (blocks_lt n p k _))
    have eq := eq_of_le up lo
    subst t
    have k : u < blocks (j+1) := lt_nle fun m =>
      nlt (add_le_left (.high 0) (blocks_nf _) g m) le
    obtain ⟨b,hb,e⟩ := ih g k (add_cancel (.high 0) (blocks_nf _) g hi)
    exact ⟨b,hb,by rw [e,← assoc (.high 0) (blocks_nf _) hb.nf]; rfl⟩

theorem shift (j : Nat) (ha : NF a) (e : a ≤ V) (h : Lim a) : Lim (blocks j ⊞ a) := by
  have n := blocks_nf j
  have hi := add_left_lt n .zero ha (ha.pos h.1)
  rw [n.addZ] at hi
  refine ⟨fun z => nlt n.zle (z ▸ hi),?_⟩
  rintro ⟨t,ht,k⟩
  have p := add_le_left n ha (.high 0) e
  rw [k] at hi p
  have lo : blocks j ≤ t := le_nlt (fun l => nlt (next_le ht n l) hi)
  rw [blocks_add] at p
  obtain ⟨b,hb,rfl⟩ := strip_blocks j ht (lt_le ht.lt_next p) lo
  rw [show next (blocks j ⊞ b) = blocks j ⊞ next b from assoc n hb.nf .unit] at k
  exact h.2 ⟨b,hb.nf,eq_of_le (add_cancel n ha hb.nf.next (.inr k))
    (add_cancel n hb.nf.next ha (.inr k.symm))⟩

theorem reduce (j : Nat) (ha : NF a) (e : a ≤ V) (h : Lim a) (x : Nat) :
    ∃ b, Small 0 b ∧ b < a ∧ wt b ≤ wt a+wt (blocks j)+1+3*(x+1) ∧
      F (blocks j ⊞ a) x = F (blocks j ⊞ b) x := by
  have p := blocks_nf j
  have n := p.add ha
  have l := shift j ha e h
  obtain ⟨g,t,w⟩ := fs_spec false n l x
  have u := add_left_lt p .zero ha (ha.pos h.1)
  rw [p.addZ] at u
  have v : blocks j ≤ fs false (blocks j ⊞ a) x := fs_max n l (by simp)
    ⟨p,u,by have := wt_tail p ha; omega⟩
  have up := add_le_left p ha (.high 0) e
  rw [blocks_add] at up
  obtain ⟨b,m,eq⟩ := strip_blocks j g (lt_le t up) v
  rw [eq] at t w
  have k : b < a := lt_nle fun y => nlt (add_le_left p ha m.nf y) t
  refine ⟨b,m,k,?_,?_⟩
  · have z := wt_tail m.nf p
    rw [comm] at z
    have := wt_add p ha
    omega
  · rw [F,hier_lim _ _ n l,eq]

theorem lower_block (j x : Nat) (w : wt (blocks j) ≤ 3) :
    ∃ a, Small 0 a ∧ wt (pow a) ≤ 6+3*(x+1) ∧ F (blocks (j+1)) x = F (blocks j ⊞ a) x := by
  obtain ⟨a,m,_,k,e⟩ := reduce j (.high _) (refl V) (lim_S 0) x
  rw [wt_S] at k
  rw [blocks_add] at e
  exact ⟨_,m,by rw [wt_pow]; omega,e⟩

/-- One varying coordinate with the other two held fixed. -/
structure Place where
  put : T → Reg
  bias : Nat
  large : 64 ≤ bias
  size : ∀ t, weight (put t) = bias + wt t
  ok : ∀ {t}, Small 0 t → Ready (put t)
  down : ∀ {u v}, u < v → Down (put u) (put v)

theorem climb (p : Place) (w : wt (blocks j) ≤ 3)
    (base : ∀ t, Small 0 t → ∀ x, Go (p.put (t ⊞ pow Z)) x (p.put t) (F (blocks j) x))
    (ha : Small 0 a) (ht : Small 0 t) (x) :
    Go (p.put (t ⊞ pow a)) x (p.put t) (F (blocks j ⊞ a) x) := by
  induction a using wf.induction generalizing t x with
  | h a ih =>
    have hi := p.large
    by_cases z : a = Z
    · subst a
      rw [(blocks_nf j).addZ]
      exact base _ ht x
    by_cases s : ∃ b, Prev a b
    · obtain ⟨b,p⟩ := s
      have hb := ha.sub p.1 p.lt
      obtain ⟨_,rfl⟩ := p
      have rep (n x) : Go (p.put (t ⊞ many b n)) x (p.put t) (iter (F (blocks j ⊞ b)) n x) := by
        induction n generalizing x with
        | zero =>
          rw [many,ht.nf.addZ]
          exact fun _ h => h
        | succ n wh =>
          rw [many,← assoc ht.nf (hb.many n).nf hb.pow.nf,iter]
          exact Go.join (ih b hb.nf.lt_next hb (ht.add (hb.many n)) _) (wh _)
      rw [show blocks j ⊞ next b = next (blocks j ⊞ b) from (assoc (blocks_nf j) hb.nf .unit).symm,
        F,hier_succ _ _ ((blocks_nf j).add hb.nf)]
      refine Go.join ?_ (rep (x+1) x)
      have dec := add_left_lt ht.nf (hb.many (x+1)).nf ha.pow.nf (many_lt hb ha hb.nf.lt_next _)
      apply move (p.ok (ht.add ha.pow)) (p.down dec)
      apply basic_cost (n := x) (by rw [cost,p.size]; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have low := hb.nf.pred_wt
      have w := wt_add ht.nf (hb.many (x+1)).nf
      have s := wt_many hb (x+1)
      have extra := Nat.mul_le_mul_left (x+1) (show wt b+2 ≤ cost (p.put (t ⊞ pow (next b))) x + 1 by
        rw [cost,p.size]; omega)
      simp only [cost,p.size] at *
      omega
    · obtain ⟨b,hb,lt,w,eq⟩ := reduce j ha.nf (.inl ha.lt) ⟨z,s⟩ x
      rw [eq]
      refine Go.join ?_ (ih _ lt hb ht x)
      apply move (p.ok (ht.add ha.pow)) (p.down (add_left_lt ht.nf hb.pow.nf ha.pow.nf (pow_lt lt)))
      apply basic_cost (n := x) (by rw [cost,p.size]; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have h := wt_add ht.nf hb.pow.nf
      rw [wt_pow] at h
      simp only [cost,p.size] at *
      omega

theorem low (hu : Small 0 u) (hv : Small 0 v) (ha : Small 0 a) (ht : Small 0 t) (x) :
    Go ⟨u,v,t ⊞ pow a⟩ x ⟨u,v,t⟩ (F (blocks 0 ⊞ a) x) := by
  let p : Place := ⟨fun b => ⟨u,v,b⟩,64+wt u+wt v,by omega,fun _ => rfl,
    fun h => ⟨hu,hv,h⟩,fun h => .inr ⟨rfl,.inr ⟨rfl,h⟩⟩⟩
  refine climb p (by rw [blocks,wt_Z]; decide) ?_ ha ht x
  intro t h i
  rw [blocks,F,hier_zero]
  apply move (p.ok (h.add (Small.zero 0).pow)) (p.down h.nf.lt_next)
  apply basic_cost (n := i) (by unfold cost; omega)
  have := wt_tail h.nf (Small.zero 0).pow.nf
  simp only [cost,p.size,Nat.succ_eq_add_one]
  have := p.large
  omega

theorem mid_run (hu : Small 0 u) (ha : Small 0 a) (ht : Small 0 t) (x) :
    Go ⟨u,t ⊞ pow a,Z⟩ x ⟨u,t,Z⟩ (F (blocks 1 ⊞ a) x) := by
  let p : Place := ⟨fun b => ⟨u,b,Z⟩,64+wt u+1,by omega,
    fun _ => by simp only [weight,wt_Z]; omega,
    fun h => ⟨hu,h,Small.zero _⟩,fun h => .inr ⟨rfl,.inl h⟩⟩
  refine climb p (by rw [blocks,blocks,(NF.high 0).addZ,wt_S]; decide) ?_ ha ht x
  intro t h i
  obtain ⟨b,k,sz,e⟩ := lower_block 0 i (by rw [blocks,wt_Z]; decide)
  have m := low hu h k (Small.zero 0) i
  rw [k.pow.nf.Zadd] at m
  rw [e]
  refine Go.join ?_ m
  apply move (r := ⟨u,t,pow b⟩) (p.ok (h.add (Small.zero 0).pow)) (.inr ⟨rfl,.inl h.nf.lt_next⟩)
  apply basic_cost (n := i) (by unfold cost; omega)
  have := wt_tail h.nf (Small.zero 0).pow.nf
  simp only [cost,weight,p,wt_Z]
  omega

theorem two_weight : wt (blocks 2) ≤ 3 := by
  have k : wt (pow (blocks 2)) ≤ 4 := short_wt 1
  rw [wt_pow] at k; omega

theorem high (ha : Small 0 a) (ht : Small 0 t) (x) :
    Go ⟨t ⊞ pow a,Z,Z⟩ x ⟨t,Z,Z⟩ (F (blocks 2 ⊞ a) x) := by
  let p : Place := ⟨fun b => ⟨b,Z,Z⟩,66,by decide,
    fun _ => by simp only [weight,wt_Z]; omega,
    fun h => ⟨h,Small.zero _,Small.zero _⟩,fun h => .inl h⟩
  refine climb p two_weight ?_ ha ht x
  intro t h i
  obtain ⟨b,k,sz,e⟩ := lower_block 1 i (by rw [blocks,blocks,(NF.high 0).addZ,wt_S]; decide)
  have m := mid_run h k (Small.zero 0) i
  rw [k.pow.nf.Zadd] at m
  rw [e]
  refine Go.join ?_ m
  apply move (p.ok (h.add (Small.zero 0).pow)) (.inl h.nf.lt_next)
  apply basic_cost (n := i) (by unfold cost; omega)
  have := wt_tail h.nf (Small.zero 0).pow.nf
  simp only [cost,weight,p,wt_Z]
  omega

/-- A single initial comb block pays for the first ordinal encoding. -/
theorem launch (q) (big : 512+49*x ≤ q) {y}
    (bound : y ≤ F (blocks 3) x) : Won q ⟨diag (6+3*(x+1)),Z,Z⟩ y := by
  obtain ⟨a,k,w,e⟩ := lower_block 2 x two_weight
  let n := 6+3*(x+1)
  let s : Reg := ⟨diag n,Z,Z⟩
  have h : Ready s := ⟨⟨diagNF _,diag_hi _ _⟩,Small.zero _,Small.zero _⟩
  have d := below_diag k.pow.nf k.pow.lt w
  have p := high k (Small.zero 0) x
  rw [k.pow.nf.Zadd,← e] at p
  have pay : fee s ≤ 240+48*x := by
    simp only [fee,s,C_Z,show sz (leaf 0) = 1 by rfl]
    have := diag_size n
    unfold n at *
    omega
  apply block (r := ⟨pow a,Z,Z⟩) (y := x) h (.inl d) (p := q-fee s)
    (by omega) (by omega) _ (p _ (finish bound))
  simp only [cost,weight,wt_Z]
  omega

theorem lower_from {w y} (hw : WeakRun 3 w) (limit : 512+49*x ≤ 12+w.length)
    (bound : y ≤ F (blocks 3) x) : target y < TREE3 := by
  have one : Run sz Emb 12 (w.map fourSlot) := by
    apply hw.1.map_offset (e := 8) _ (by decide)
    · intro t _
      simp only [fourSlot,R,sz,forestSize,show sz mark = 4 by rfl,show sz O = 1 by rfl]
      omega
    · intro t _ u m a
      exact cancel (k := [O,O,O]) (val_four (hw.2 _ m)) a
  obtain ⟨l,r,v,g⟩ := launch (12+(w.map fourSlot).length) (by rw [List.length_map]; exact limit) bound
  have run := one.append r (by
    intro t m u k h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    rcases v _ k with ⟨f,rfl,p,d,_⟩|⟨j,b,_,z,c,rfl⟩
    · have t := degree (l := [O,O,O,a]) p h
      rw [d] at t
      exact (by decide : ¬ 4 ≤ 2) t
    · exact (by decide : ¬ 4 ≤ 3) (degree (l := [O,O,O,a]) (valid b c) h))
  have a := start_clear run (by
    intro t m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨u,k,rfl⟩ := List.mem_map.mp p
      exact four_clear (hw.2 _ k)
    · exact (v _ p).clear)
  have s := H_bound (b := []) ⟨a.1,a.2,by intro t _ b m; cases m⟩
  rw [List.length_append,List.length_append,show starter.length = 10 by rfl] at s
  rw [exact_value]
  have := tower_gt (H [] 2)
  omega

theorem lower {y} (limit : x ≤ 5000) (bound : y ≤ F (blocks 3) x) : target y < TREE3 := by
  obtain ⟨w,hw,e⟩ := first_weak
  exact lower_from hw (by omega) bound

end Phi.Seed.Triple

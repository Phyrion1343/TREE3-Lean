import Phi.Stack

/-! Evaluate the part of the unshifted hierarchy from V up to V + V
by descending through the offsets below V. -/
namespace Phi.Seed
open Tree3 Position RT Comb Exact Classical
open Tree3.Binary hiding mark
variable {a b t : T} {x : Nat}

private theorem strip (ha : NF a) (le : a < V ⊞ V) (hi : V ≤ a) :
    ∃ b, Small 0 b ∧ a = V ⊞ b := by
  have ne : a ≠ Z := fun h => nlt hi (h.symm ▸ Z_lt (.high _))
  obtain ⟨t,u,n,p,g,rfl,bound⟩ := lead ha ne
  have lo : V ≤ t := by
    apply le_nlt
    intro l
    apply nlt hi
    apply pack_lt (.high _)
    intro x m
    rcases List.mem_append.mp ((sort_perm _).subset m) with v|v
    · rw [p.parts] at v
      rw [List.mem_singleton.mp v]; exact l
    · exact le_lt (bound _ v) l
  have up : t ≤ V := by
    apply le_nlt
    intro k
    have lt := add_lt (NF.high 0) (.high 0) n k k p
    exact nlt (le_add n g) (lt_trans le lt)
  have e := eq_of_le up lo
  subst t
  exact ⟨u,⟨g,lt_nle (fun m => nlt (add_le_left (.high _) (.high _) g m) le)⟩,rfl⟩

theorem shiftV (ha : NF a) (e : a ≤ V) (h : Lim a) : Lim (V ⊞ a) := by
  have hi := add_left_lt (NF.high 0) .zero ha (ha.pos h.1)
  rw [(NF.high 0).addZ] at hi
  refine ⟨fun z => nlt NF.zero.zle (lt_trans (Z_lt (.high _)) (z ▸ hi)),?_⟩
  rintro ⟨t,ht,k⟩
  have p := add_le_left (NF.high 0) ha (.high 0) e
  rw [k] at hi p
  have lo : V ≤ t := le_nlt (fun l => nlt (next_le ht (.high _) l) hi)
  obtain ⟨b,hb,rfl⟩ := strip ht (lt_le ht.lt_next p) lo
  rw [show next (V ⊞ b) = V ⊞ next b from assoc (.high _) hb.nf .unit] at k
  exact h.2 ⟨b,hb.nf,eq_of_le (add_cancel (.high _) ha hb.nf.next (.inr k))
    (add_cancel (.high _) hb.nf.next ha (.inr k.symm))⟩

theorem downV (ha : NF a) (e : a ≤ V) (h : Lim a) (x : Nat) :
    ∃ b, Small 0 b ∧ b < a ∧ wt b ≤ wt a+2+3*(x+1) ∧ F (V ⊞ a) x = F (V ⊞ b) x := by
  have n := (NF.high 0).add ha
  have l := shiftV ha e h
  obtain ⟨g,t,w⟩ := fs_spec false n l x
  have u := add_left_lt (NF.high 0) .zero ha (ha.pos h.1)
  rw [(NF.high 0).addZ] at u
  have v : V ≤ fs false (V ⊞ a) x := fs_max n l (by simp)
    ⟨.high _,u,by rw [wt_S]; omega⟩
  obtain ⟨b,m,eq⟩ := strip g (lt_le t (add_le_left (.high _) ha (.high _) e)) v
  rw [eq] at t w
  have k : b < a := lt_nle fun p => nlt (add_le_left (.high _) ha m.nf p) t
  refine ⟨b,m,k,?_,?_⟩
  · have z := wt_tail m.nf (NF.high 0)
    rw [comm] at z
    have j := wt_add (NF.high 0) ha
    unfold V at w
    rw [wt_S] at j
    omega
  · rw [F,hier_lim _ _ n l,eq]

theorem runV (ha : Small 0 a) (ht : Small 0 t) (x) :
    Route (t ⊞ pow a) x t (F (V ⊞ a) x) := by
  induction a using wf.induction generalizing t x with
  | h a ih =>
    by_cases z : a = Z
    · subst a
      rw [(NF.high 0).addZ]
      exact base_jump (ht.add ha.pow) ht.nf.lt_next (wt_tail ht.nf ha.pow.nf)
    by_cases s : ∃ b, Prev a b
    · obtain ⟨b,p⟩ := s
      have hb := ha.sub p.1 p.lt
      obtain ⟨_,rfl⟩ := p
      have rep (n x) : Route (t ⊞ many b n) x t (iter (F (V ⊞ b)) n x) := by
        induction n generalizing x with
        | zero =>
          rw [many,ht.nf.addZ]
          exact fun _ h => h
        | succ n wh =>
          rw [many,← assoc ht.nf (hb.many n).nf hb.pow.nf,iter]
          exact Route.join (ih b hb.nf.lt_next hb (ht.add (hb.many n)) _) (wh _)
      rw [show V ⊞ next b = next (V ⊞ b) from (assoc (.high 0) hb.nf .unit).symm,
        F,hier_succ _ _ ((NF.high 0).add hb.nf)]
      refine Route.join ?_ (rep (x+1) x)
      have dec := add_left_lt ht.nf (hb.many (x+1)).nf ha.pow.nf (many_lt hb ha hb.nf.lt_next _)
      apply jump (ht.add ha.pow) dec
      apply basic_cost (n := x) (by unfold fuel; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have low := hb.nf.pred_wt
      have w := wt_add ht.nf (hb.many (x+1)).nf
      have s := wt_many hb (x+1)
      have extra := Nat.mul_le_mul_left (x+1) (show wt b+2 ≤ fuel (t ⊞ pow (next b)) x + 1 by
        unfold fuel; omega)
      unfold fuel at *
      omega
    · obtain ⟨b,hb,lt,w,eq⟩ := downV ha.nf (.inl ha.lt) ⟨z,s⟩ x
      rw [eq]
      refine Route.join ?_ (ih _ lt hb ht x)
      apply jump (ht.add ha.pow) (add_left_lt ht.nf hb.pow.nf ha.pow.nf (pow_lt lt))
      apply basic_cost (n := x) (by unfold fuel; omega)
      have arg := wt_arg ht.nf ha.nf
      have tail := wt_tail ht.nf ha.pow.nf
      have h := wt_add ht.nf hb.pow.nf
      rw [wt_pow] at h
      unfold fuel at *
      omega

theorem diag_size (n : Nat) : sz (C (diag n)) ≤ 4*n+20 := by
  have z (i) : sums unit (List.replicate i Z) = List.replicate i unit := by
    induction i with
    | zero => rfl
    | succ i h => rw [List.replicate_succ,sums,NF.unit.addZ,h,List.replicate_succ]
  have s : sz (C unit) = 4 := by
    have e := (Branch.large (xs := [Z]) (.inl rfl) (by simp [Normal,NF.zero])).enc
    change sz (C (op [Z])) = 4
    rw [e,slots,sums,NF.zero.addZ,sums,List.map_cons,List.map_cons,List.map_cons,C_Z]
    rfl
  have g := (Branch.large (xs := unit::List.replicate n Z)
    (.inr (Atom.op _).ne) (diag_norm n)).enc
  rw [diag,g,slots,sums,NF.unit.Zadd,z]
  have w (i) : forestSize ((List.replicate i unit).map C) = 4*i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.map_cons,forestSize,s,ih]; omega
  simp only [sz,List.map_cons,forestSize,w,C_Z,s,show sz (leaf 0) = 1 by rfl]
  omega

theorem start_size : sz (C (diag 20)) ≤ 200 := Nat.le_trans (diag_size 20) (by decide)

theorem large_group (q) (big : 262140 ≤ q) {y}
    (e : y ≤ F (V ⊞ V) 3) : Win q (diag 20) y := by
  obtain ⟨a,ha,lt,w,eq⟩ := downV (.high 0) (refl _) (lim_S 0) 3
  rw [wt_S] at w
  have u : Small 0 (diag 20) := ⟨diagNF _,diag_hi _ _⟩
  have d := below_diag ha.pow.nf ha.pow.lt (n := 20) (by rw [wt_pow]; omega)
  have p := runV ha (Small.zero 0) 3
  rw [ha.pow.nf.Zadd,← eq] at p
  have g : Enough Z (F (V ⊞ V) 3) y := by
    intro j h
    apply end_game
    apply Nat.le_trans _ h
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold fuel; omega
  have pay : charge (diag 20) ≤ 405 := by unfold charge; have := start_size; omega
  exact group_block (l := []) (x := q-charge (diag 20)) u d ⟨.nil,by simp [All]⟩
    (by simp) (by omega) (by simp; omega)
    (by rw [fuel,wt_pow,List.length_nil]; omega) (p y g)

theorem lower_double {y} (bound : y ≤ F (V ⊞ V) 3) : target y < TREE3 := by
  obtain ⟨w,hw,e⟩ := first_weak
  have one : Run sz Emb 12 (w.map fourSlot) := by
    apply hw.1.map_offset (e := 8) _ (by decide)
    · intro t _
      simp only [fourSlot,R,sz,forestSize,show sz mark = 4 by rfl,show sz O = 1 by rfl]
      omega
    · intro t _ u m a
      exact cancel (k := [O,O,O]) (val_four (hw.2 _ m)) a
  obtain ⟨l,r,v,g⟩ := large_group (12+(w.map fourSlot).length) (by rw [List.length_map,e]; decide) bound
  have run := one.append r (by
    intro t m u k h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    rcases v _ k with ⟨f,rfl,p,d,_⟩|⟨j,b,_,z,c,rfl⟩
    · have t := degree (l := [O,O,O,a]) p h
      rw [d] at t
      exact (by decide : ¬ 4 ≤ 2) t
    · exact (by decide : ¬ 4 ≤ 3) (degree (l := [O,O,O,a]) (group_valid b c) h))
  have a := start_clear run (by
    intro t m
    rcases List.mem_append.mp m with p|p
    · obtain ⟨u,k,rfl⟩ := List.mem_map.mp p
      exact four_clear (hw.2 _ k)
    · exact (v _ p).clear)
  have s := H_bound (b := []) ⟨a.1,a.2,by simp [All,Free]⟩
  rw [List.length_append,List.length_append,show starter.length = 10 by rfl] at s
  rw [exact_value]
  have := tower_gt (H [] 2)
  omega

end Phi.Seed

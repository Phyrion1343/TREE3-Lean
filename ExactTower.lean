import Tree3

/-! Exact tower height for the three-label problem. The height is itself
a controlled length on two labels with the small one-color combs removed. -/
namespace Tree3.Exact
open RT Comb

/-- An attainable length starting at budget 2, using only colors 0 and 1
and excluding color-0 combs with at most two forks, in either orientation. -/
def Eligible (t : RT) : Prop := (¬ Emb (leaf 2) t) ∧ ¬ Fig 0 2 t

def Length (h : Nat) : Prop :=
  ∃ l : List RT, Run sz Emb 2 l ∧ All Eligible l ∧ l.length = h

def Longest (h : Nat) : Prop := Length h ∧ ∀ n, Length n → n ≤ h

/-- Stably move all non-combs before the optimal comb tail. -/
theorem split_exact :
    ∃ c u, Run sz Emb 1 u ∧ All (Outside c) u ∧ 2^32 ≤ 1+u.length ∧
      TREE3 + 1 = 4 * tower (u.length - 1) := by
  have hn := tree3_spec
  have hf := frontier_of_sparse hn
    (sparse_of_stage hn (stage_of_seed hn (seed_of_skeleton skeleton _ hn)))
  obtain ⟨c,u,l,run,eq,hk,hu,cases'⟩ := hf
  obtain ⟨ru,rl,cross⟩ := run.split
  let P := fun t => Outside c t ∧ sz t ≤ 1+u.length ∧ t ∈ l
  have cov (y) (hy : y ∈ l) : P y ∨ K c y := by
    rcases cases' _ hy with h | ⟨ho,hb⟩
    · exact .inr h
    · exact .inl ⟨ho,hb,hy⟩
  obtain ⟨v,t,len,rv,rt,pv,kt⟩ := rl.partition cov (fun _ _ e => e.2.1)
  have newrun := ru.append rv (fun x hx y hy => cross x hx y (pv _ hy).2.2)
  have newout : All (Outside c) (u++v) := fun x hx =>
    (List.mem_append.mp hx).elim (hu _) (fun hv => (pv _ hv).1)
  have best := hn.compete newrun newout
  rw [List.length_append] at eq
  rw [List.length_append,← Nat.add_assoc] at best
  have total : 1+u.length+v.length+t.length = TREE3+1 := by omega
  rw [← total] at best
  refine ⟨c,u++v,newrun,newout,by rw [List.length_append]; omega,?_⟩
  rw [← total,K_exact (by omega) rt kt best,List.length_append]
  rw [show u.length+v.length-1 = (1+u.length+v.length-3)+1 by omega,
      tower,Nat.pow_add,Nat.mul_comm]

/-- Recoloring is used to place the first color at 2 and the tail color at 0. -/
def paint (f : Color → Color) : RT → RT
  | node c l => node (f c) (l.map (paint f))

theorem paint_size (f : Color → Color) (t : RT) : sz (paint f t) = sz t := by
  induction t using RT.rec (motive_2 := fun l => forestSize (l.map (paint f)) = forestSize l) with
  | node c l ih => rw [paint,sz,sz,ih]
  | nil => rfl
  | cons x l ih jh => rw [List.map_cons,forestSize,forestSize,ih,jh]

theorem paint_inv {f g : Color → Color} (e : ∀ x, g (f x) = x) (t : RT) :
    paint g (paint f t) = t := by
  induction t using RT.rec (motive_2 := fun l => (l.map (paint f)).map (paint g) = l) with
  | node c l ih => rw [paint,paint,e,ih]
  | nil => rfl
  | cons x l ih jh => rw [List.map_cons,List.map_cons,ih,jh]

theorem paint_emb (f : Color → Color) {s t : RT} (h : Emb s t) :
    Emb (paint f s) (paint f t) := by
  induction h with
  | @down x y z mem _ ih =>
    apply Emb.down _ ih
    cases z with
    | node c l => rw [paint,kids]; exact List.mem_map.mpr ⟨y,mem,rfl⟩
  | @root c l m d hd _ ih =>
    rw [paint,paint]
    let i' (i : Fin (l.map (paint f)).length) : Fin l.length := i.cast (List.length_map _)
    let d' (i : Fin (l.map (paint f)).length) : Fin (m.map (paint f)).length :=
      (d (i' i)).cast (List.length_map _).symm
    refine .root d' ?_ ?_
    · intro i j e
      have a : d (i' i) = d (i' j) :=
        Fin.ext (congrArg (@Fin.val (m.map (paint f)).length) e)
      exact Fin.ext (congrArg (@Fin.val l.length) (hd a))
    · intro i
      rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
      exact ih (i' i)

theorem paint_fig (f : Color → Color) {s : RT} {d : Nat} {c : Color}
    (h : Fig c d s) : Fig (f c) d (paint f s) := by
  induction h with
  | tip => simp only [leaf,paint,List.map_nil]; exact .tip
  | stem _ ih => simp only [up,paint,List.map_cons,List.map_nil]; exact .stem ih
  | left _ ih => simp only [fork,leaf,paint,List.map_cons,List.map_nil]; exact .left ih
  | right _ ih => simp only [leaf,paint,List.map_cons,List.map_nil]; exact .right ih

def code (a c x : Color) : Color := if x = a then 2 else if x = c then 0 else 1
def back (a c x : Color) : Color := if x = 2 then a else if x = 0 then c
  else ⟨(3-a.val-c.val) % 3,Nat.mod_lt _ (by decide)⟩

theorem inverse_colors : ∀ a c : Color, a ≠ c → ∀ x, back a c (code a c x) = x := by
  decide

theorem normalize {a c : Color} (ne : a ≠ c) {l}
    (h : Run sz Emb 2 l) (free : ∀ x ∈ l, ¬ Emb (leaf a) x) (ho : All (Outside c) l) :
    Length l.length := by
  let f := code a c
  let g := back a c
  have inv : ∀ x, g (f x) = x := inverse_colors a c ne
  have r := h.map (v := sz) (s := Emb) (paint f)
    (fun x _ => Nat.le_of_eq (paint_size _ _)) (fun x _ y _ e => by
      have k := paint_emb g e
      rwa [paint_inv inv,paint_inv inv] at k)
  refine ⟨_,r,?_,List.length_map _⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  constructor
  · intro e
    have k := paint_emb g e
    rw [paint_inv inv] at k
    simp only [leaf,paint,List.map_nil] at k
    exact free y hy k
  · intro e
    have k := paint_fig g e
    rw [paint_inv inv] at k
    exact (outside_iff.mp (ho y hy)) k

theorem singleton {t : RT} (le : sz t ≤ 1) : ∃ a, t = leaf a := by
  cases t with
  | node a l =>
    have := length_le_size l
    rw [sz] at le
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨a,by rw [e]; rfl⟩

theorem extracted :
    ∃ h, 2^32 ≤ h+2 ∧ Length h ∧ TREE3+1 = 4*tower h := by
  obtain ⟨c,u,run,out,big,eq⟩ := split_exact
  cases u with
  | nil => simp at big
  | cons t l =>
    obtain ⟨st,fr,rl⟩ := run.uncons
    obtain ⟨a,rfl⟩ := singleton st
    have ne : a ≠ c := by
      rintro rfl
      exact outside_iff.mp (out _ List.mem_cons_self) .tip
    have tail : All (Outside c) l := fun x hx => out _ (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons] at big eq
    refine ⟨l.length,by omega,normalize ne rl fr tail,?_⟩
    simpa only [Nat.add_sub_cancel] using eq

/-- Any eligible two-color prefix can be sandwiched between an initial
singleton of the third color and the explicit optimal comb construction. -/
theorem lower {h : Nat} (hh : Length h) (big : 3 ≤ h) :
    4*tower h ≤ TREE3+1 := by
  obtain ⟨l,r,ok,rfl⟩ := hh
  have run : Run sz Emb 1 (leaf 2 :: l) :=
    .cons (Nat.le_refl _) (fun x hx => (ok x hx).1) r
  have out : All (Outside 0) (leaf 2 :: l) := by
    intro x hx
    apply outside_iff.mpr
    rcases List.mem_cons.mp hx with rfl | m
    · intro impossible; cases impossible
    · exact (ok _ m).2
  have bound := tree3_spec.compete run out
  obtain ⟨s,rs,ks,eq⟩ := K_lower 0 (show 5 ≤ 1+(leaf 2 :: l).length by
    rw [List.length_cons]; omega)
  have b := bound s rs ks
  rw [eq,List.length_cons,show 1+(l.length+1)-3 = l.length-1 by omega] at b
  have e : tower l.length = 2 ^ tower (l.length-1) := by
    cases l with
    | nil => simp at big
    | cons a l => rw [List.length_cons,Nat.add_sub_cancel,tower]
  rw [e,Nat.mul_comm]
  rw [Nat.pow_add] at b
  exact b

theorem longest_exists : ∃ h, Longest h ∧ 2^32 ≤ h+2 ∧ TREE3+1 = 4*tower h := by
  obtain ⟨h,b,hh,e⟩ := extracted
  refine ⟨h,⟨hh,?_⟩,b,e⟩
  intro n hn
  apply Nat.le_of_not_gt
  intro lt
  have a := lower hn (by omega)
  have := tower_strict lt
  omega

theorem exact_of_longest {h} (hmax : Longest h) : TREE3 = 4*tower h - 1 := by
  obtain ⟨k,hk,_,e⟩ := longest_exists
  have eq := Nat.le_antisymm (hmax.2 _ hk.1) (hk.2 _ hmax.1)
  rw [eq] at e
  omega

#print axioms longest_exists
#print axioms exact_of_longest

end Tree3.Exact

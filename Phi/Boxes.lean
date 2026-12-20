import Phi.Coordinates

/-! A length bound for bad sequences covered by finitely many boxes.
One step in dimension d+1 creates at most (d+1) times the current
position many boxes of dimension d. -/
namespace Phi.Finite
open Tree3 Position Classical

abbrev Family := List (RT → Prop)
def GoodAt (d : Nat) (cs : Family) := ∀ P ∈ cs, Box Tree d P

variable {d p x n : Nat} {a : T} {l : List RT} {cs bs : Family}

private theorem discard {P} (m : P ∈ cs) :
    ∃ ds : Family, cs.length = ds.length+1 ∧ ds ⊆ cs ∧
      ∀ t, Hit cs t → P t ∨ Hit ds t := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem m
  refine ⟨s++t,by simp [Nat.add_assoc],?_,?_⟩
  · intro x h
    rcases List.mem_append.mp h with b|b
    · exact List.mem_append_left _ b
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ b)
  · rintro x ⟨r,h,g⟩
    simp only [List.mem_append,List.mem_cons] at h
    rcases h with b|rfl|b
    · exact .inr ⟨_,List.mem_append_left _ b,g⟩
    · exact .inl g
    · exact .inr ⟨_,List.mem_append_right _ b,g⟩

private theorem zero_len (h : Run sz Emb p l) (g : GoodAt 0 cs)
    (k : All (Hit cs) l) : l.length ≤ cs.length := by
  induction h generalizing cs with
  | nil => simp
  | @cons i t l _ bad _ ih =>
    obtain ⟨⟨P,m,pt⟩,ok⟩ := all_cons k
    obtain ⟨b,e,s,u⟩ := discard m
    rw [List.length_cons,e]
    apply Nat.succ_le_succ
    apply ih (fun C n => g C (s n))
    intro y v
    refine (u _ (ok _ v)).resolve_left (fun py => bad _ v ?_)
    obtain ⟨_,f,j⟩ := g _ m
    obtain ⟨_,r,_⟩ := f _ pt
    obtain ⟨_,z,_⟩ := f _ py
    exact j _ _ _ _ r z (by simp [Le])

def Controls (d : Nat) (a : T) :=
  ∀ {p l cs x}, Run sz Emb p l → GoodAt d cs → All (Hit cs) l →
    p+8*cs.length+8 ≤ x → p+l.length+1 ≤ F a x

theorem base : Controls 0 unit := by
  intro p l cs x r g k e
  rw [F_one]
  have := zero_len r g k
  omega

private theorem pay (large : ∀ u, 2*u+1 ≤ F a u) (x) :
    64*F a x+63 ≤ iter (F a) 7 x := by
  have h (n v) : 2^n*(v+1) ≤ iter (F a) n v+1 := by
    induction n generalizing v with
    | zero => simp [iter]
    | succ n ih =>
      rw [iter,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (by have := large v; omega)) (ih _)
  have t := h 6 (F a x)
  change 64*(F a x+1) ≤ iter (F a) 7 x+1 at t
  omega

private theorem iter_sum (g : Nat → Nat) (i j v : Nat) :
    iter g (i+j) v = iter g i (iter g j v) := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih => exact ih (g v)

private theorem mixed {bills : Nat} (pos : 1 ≤ bills)
    (charge : ∀ x, 8 ≤ x → 64*F a x+63 ≤ iter (F a) bills x) (low : Controls d a) (small : d ≤ 3) (large : ∀ u, 2*u+1 ≤ F a u)
    (r : Run sz Emb p l) (g : GoodAt d cs) (b : GoodAt (d+1) bs)
    (k : All (fun t => Hit cs t ∨ Hit bs t) l)
    (s : p+8*cs.length+8 ≤ x) (e : bills*bs.length+1 ≤ n) :
    p+l.length+1 ≤ iter (F a) n x := by
  induction n using Nat.strongRecOn generalizing p x l cs bs with
  | ind n ih =>
  rcases first_out (Hit cs) l with y|⟨v,t,w,rfl,h,f⟩
  · have u := low r g y s
    cases n with
    | zero => omega
    | succ j =>
      rw [iter]
      have := gain _ (F_gt a) j (F a x)
      omega
  obtain ⟨i,j,_⟩ := r.split
  obtain ⟨z,no,tail⟩ := j.uncons
  obtain ⟨C,m,tC⟩ := (k t (List.mem_append_right _ List.mem_cons_self)).resolve_left f
  obtain ⟨us,eq,sub,rest⟩ := discard m
  obtain ⟨ds,len,y,hit⟩ := (b C m).slice tC
  have cov : All (fun u => Hit (cs++ds) u ∨ Hit us u) w := by
    intro u hw
    rcases k _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw)) with ⟨B,r,l⟩|q
    · exact .inl ⟨_,List.mem_append_left _ r,l⟩
    rcases rest _ q with c|c
    · obtain ⟨_,p,m⟩ := hit _ ⟨c,no _ hw⟩
      exact .inl ⟨_,List.mem_append_right _ p,m⟩
    · exact .inr c
  have u := low i g h s
  have l : ds.length ≤ 4*(p+v.length) := Nat.le_trans len (Nat.mul_le_mul (by omega) z)
  have start : p+v.length+1+8*(cs++ds).length+8 ≤ iter (F a) bills x := by
    rw [List.length_append]
    have := charge x (by omega)
    have := large x
    omega
  rw [eq,Nat.mul_succ] at e
  have nxt := ih (n-bills) (by omega) tail (fun C m => (List.mem_append.mp m).elim (g _) (y _))
    (fun C m => b _ (sub m)) cov start (by omega)
  have eqi := iter_sum (F a) (n-bills) bills x
  rw [Nat.sub_add_cancel (by omega)] at eqi
  rw [eqi,List.length_append,List.length_cons]
  omega


theorem advance (h : Controls d a) (s : d ≤ 3) (ha : NF a) (large : ∀ u, 2*u+1 ≤ F a u) :
    Controls (d+1) (next a) := by
  intro p l cs x r g k e
  rw [F,hier_succ _ _ ha]
  exact mixed (bills := 7) (by decide) (fun x _ => pay large x) h s large r (cs := []) (by simp [GoodAt]) g
    (fun t m => .inr (k _ m)) (by simp; omega) (by omega)

theorem double (ha : NF a) (le : unit ≤ a) (x : Nat) : 2*x+1 ≤ F a x := by
  rw [← F_one]
  exact F_le .unit ha le (by rw [wt_unit]; omega)

theorem at_three : Controls 2 three := by
  have j : Controls 1 two := advance base (by decide) .unit (double .unit (refl _))
  exact fun {_ _ _ _} => advance j (by decide) two_nf (double two_nf (.inl NF.unit.lt_next))

theorem Cover.length {P : RT → Prop} (h : Cover Tree 3 n P) (r : Run sz Emb p l)
    (k : All P l) (e : p+8 ≤ x) (u : 2*n ≤ x) : p+l.length+1 ≤ F (next three) x := by
  obtain ⟨cs,len,g,c⟩ := h
  have large := double three_nf (.inl (lt_trans NF.unit.lt_next two_nf.lt_next))
  have charge (v) (a : 8 ≤ v) : 64*F three v+63 ≤ iter (F three) 2 v := by
    let y := F three v
    have z : 8 ≤ y := by unfold y; have := F_gt three v; omega
    have t := F_le two_nf three_nf (.inl two_nf.lt_next)
      (x := y) (by have := NF.unit.next_wt; rw [wt_unit] at this; unfold two; omega)
    have b := Nat.mul_le_mul_right (y+1)
      (show 64 ≤ 2^(y+1) from pow2 (i := 6) (by omega))
    rw [← F_two] at b
    change 64*y+63 ≤ F three y
    omega
  rw [F,hier_succ _ _ three_nf]
  exact mixed (bills := 2) (by decide) charge at_three (by decide) large r
    (cs := []) (by simp [GoodAt]) g (fun t m => .inr (c _ (k _ m))) (by simpa) (by omega)

end Phi.Finite

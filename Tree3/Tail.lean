import Tree3.Compete
namespace Tree3.Comb
open Grid

variable {c : Color} {k J v : Nat} {u l : List RT} {a : RT}

theorem late_two_small (best : Dominates c k J) (hk : 2^32 ≤ k)
    (h : Run sz Emb k u) (hu : All (Two c) u) (hv : v = k+u.length)
    (ha : Q c a) (tail : Run sz Emb v (a::l)) (all : All (K c) l)
    (cross : ∀ x ∈ u, ∀ y ∈ l, ¬ Emb x y) (hj : J = v+1+l.length) :
    ∀ t ∈ a::l, Two c t → sz t ≤ v := by
  obtain ⟨r,hr,rv,high,low⟩ := cutoff (v := v) (by omega)
  have not_long (x : Pt) (hx : two c x ∈ l) : ¬ Long v x :=
    fun hl => tail.uncons.2.1 _ hx (fit ha tail.uncons.1 hl)
  have bound : J ≤ 2^(12*v*v) := by
    rw [hj]
    exact Nat.le_trans (tail_count ha tail all not_long) (coarse_scale (by omega))
  have sharp (x : Pt) (hx : two c x ∈ l) : ¬ Long r x := by
    intro hl
    have ge := rectangle_gain best (by omega) h hu (by omega : r ≤ k+u.length)
      (fun t ht => cross t ht _ hx) hl
    have bad := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans ge bound)
    omega
  have fin : J < 2^(2*v-4) := by
    rw [hj]; exact Nat.lt_of_le_of_lt (tail_count ha tail all sharp) low
  intro t ht ht'
  rcases List.mem_cons.mp ht with rfl|ht
  · exact tail.uncons.1
  obtain ⟨y,rfl⟩ := ht'
  exact Nat.le_of_not_gt fun hy => Nat.not_le_of_gt fin
    (shrink_gain best (by omega) h hu hv (fun t ht' => cross t ht' _ ht) hy)

/-- Exact optimum of the entire down-set of monochromatic combs with at
most two forks, allowing arbitrary interleaving of the three layers. -/
theorem K_exact (hk : 2^32 ≤ k) (h : Run sz Emb k l) (hl : All (K c) l)
    (best : Dominates c k (k+l.length)) :
    k+l.length = 2^(tower (k-3)+2) := by
  obtain ⟨s,hs,ks,eq⟩ := K_lower c (show 5 ≤ k by omega)
  have lower := best s hs ks
  rw [eq] at lower
  apply Nat.le_antisymm _ lower
  by_cases tw : All (Two c) l
  · exact Nat.le_trans (two_upper (by omega) h tw) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨u,a,t,rfl,hu,ha⟩ := first_other (P := Two c) (Q := Q c) hl tw
  obtain ⟨run,tail,cross⟩ := h.split
  let v := k+u.length
  have small := late_two_small best hk run hu (v := v) rfl ha tail
    (fun _ hy => hl _ (List.mem_append_right u (List.mem_cons_of_mem a hy)))
    (fun x hx y hy => cross x hx y (List.mem_cons_of_mem a hy))
    (by unfold v; rw [List.length_append,List.length_cons]; omega)
  let A := fun y => Two c y ∧ y ∈ a::t
  have cover (y) (hy : y ∈ a::t) : A y ∨ Q c y :=
    (show Two c y ∨ Q c y from hl _ (List.mem_append_right _ hy)).imp_left (fun h => ⟨h,hy⟩)
  obtain ⟨b,d,e,hb,hd,ob,qd⟩ := tail.partition cover (fun y hy h => small y hy h.1)
  have b1 := two_upper (show 5 ≤ k by omega)
    (run.append hb (fun x hx y hy => cross x hx y (ob _ hy).2))
    (c := c) (fun x hx => (List.mem_append.mp hx).elim (hu x) (fun hy => (ob _ hy).1))
  rw [List.length_append] at b1
  have b2 := Q_upper (by omega) hd qd
  rw [List.length_append,← e,show k+(u.length+(b.length+d.length)) =
    k+u.length+b.length+d.length by omega]
  exact Nat.le_trans b2 (exp_mono (by omega))

theorem K_shape (hk : 2^32 ≤ k) (h : Run sz Emb k l) (hl : All (K c) l)
    (best : Dominates c k (k+l.length)) :
    ∃ m, 110 ≤ m ∧ k+l.length = 4*tower m := by
  refine ⟨k-3+1,by omega,?_⟩
  rw [K_exact hk h hl best,tower,Nat.pow_add,Nat.mul_comm]

end Tree3.Comb

import Tree3.Measure
namespace Tree3.Measure
open RT Comb
open Classical
noncomputable section

def tally (P : RT → Prop) (l : List RT) := (l.map (fun x => bit (P x))).sum
theorem tally_le (P : RT → Prop) (l : List RT) : tally P l ≤ l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    unfold tally bit at *
    rw [List.map_cons,List.sum_cons,List.length_cons]; split <;> omega

theorem tally_mono {P : RT → Prop} {l m : List RT}
    (mono : ∀ x y, Emb x y → P x → P y) (e : Matches Emb l m) :
    tally P l ≤ tally P m := by
  obtain ⟨f,h,sub⟩ := e
  exact slot_sum f h (fun j => bit_mono (mono _ _ (sub j)))

def more (r : Nat) (l : List RT) := tally (fun x => r < sz x) l / 100
def incl (r : Nat) (a : RT) (l : List RT) := tally (fun x => r < sz x ∨ x = a) l / 100
def test (r k : Nat) (l : List RT) (a : RT) :=
  if sz a = r then bit (more r l + k < incl r a l) else 0
def bonus (r k : Nat) (l : List RT) (p : List RT) := (p.map (test r k l)).sum
def gain (r k : Nat) (l : List RT) := 12*more r l + bonus r k l (pool 2)

theorem gain_small (r k) {l : List RT} (h : l.length < 100) : gain r k l = 0 := by
  have t (a : RT) : test r k l a = 0 := by
    have := tally_le (fun x => r < sz x ∨ x = a) l
    have z : incl r a l = 0 := Nat.div_eq_of_lt (by omega)
    simp [test,z,bit]
  have b (p) : bonus r k l p = 0 := by
    induction p with
    | nil => rfl
    | cons a p ih => simp [bonus,t] at ih ⊢; exact ih
  have s : more r l = 0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (tally_le _ _) h)
  rw [gain,s,b]

theorem tiny_eq {x y : RT} (e : Emb x y) (eq : sz x = sz y) (h : sz x ≤ 2) :
    x = y := by
  cases e with
  | down hy he => have := child_lt hy; have := he.size_le; omega
  | @root c l m f inj sub =>
    have := length_le_size l; have := length_le_size m
    simp only [sz] at h eq
    match l,m with
    | [],[] => rfl
    | [],a::_ | a::_,[] =>
      have := sz_pos a; simp [forestSize] at eq; omega
    | a::b::t,_ | _,a::b::t => simp only [List.length_cons] at *; omega
    | [a],[b] =>
      have e := sub 0
      rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at e
      change Emb a b at e
      simp [forestSize] at h eq
      cases e with
      | down hy he => have := sz_pos a; have := child_lt hy; have := he.size_le; omega
      | @root d p q _ _ _ =>
        have := length_le_size p; have := length_le_size q
        simp only [sz] at h eq
        rw [List.eq_nil_of_length_eq_zero (by omega : p.length = 0),
          List.eq_nil_of_length_eq_zero (by omega : q.length = 0)]

theorem gain_mono {l m : List RT} {r : Nat} (hr : r ≤ 2)
    (k) (e : Matches Emb l m) : gain r k l ≤ gain r k m := by
  have hi : more r l ≤ more r m := Nat.div_le_div_right
    (tally_mono (fun _ _ h hh => Nat.lt_of_lt_of_le hh h.size_le) e)
  have each (a : RT) : more r l + test r k l a ≤ more r m + test r k m a := by
    unfold test
    split
    next szr =>
      have h : incl r a l ≤ incl r a m := by
        apply Nat.div_le_div_right
        apply tally_mono _ e
        intro x y ex hx
        have := ex.size_le
        rcases hx with h|rfl
        · exact .inl (by omega)
        · by_cases lt : r < sz y
          · exact .inl lt
          · exact .inr (tiny_eq ex (by omega) (by omega)).symm
      unfold bit; split <;> split <;> omega
    · omega
  have aux (p : List RT) :
      p.length*more r l + bonus r k l p ≤ p.length*more r m + bonus r k m p := by
    induction p with
    | nil => simp [bonus]
    | cons a p ih =>
      have := each a
      simp only [bonus,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons] at ih ⊢
      omega
  exact aux (pool 2)

def total (r k : Nat) : RT → Nat
  | node _ l => gain r k l + (l.attach.map (fun t => total r k t.val)).sum
termination_by x => sz x
decreasing_by exact child_lt (y := node _ _) (Subtype.property _)

theorem total_node (r k c l) : total r k (node c l) =
    gain r k l + (l.map (total r k)).sum := by simp [total]

theorem total_mono {r : Nat} {a b : RT} (hr : r ≤ 2) (k) (e : Emb a b) :
    total r k a ≤ total r k b := by
  induction e with
  | @down x y z h e ih =>
    cases z with
    | node c l =>
      rw [total_node]
      exact Nat.le_trans ih (Nat.le_trans (child_sum _ h) (Nat.le_add_left _ _))
  | @root c l m f inj sub ih =>
    rw [total_node,total_node]
    exact Nat.add_le_add (gain_mono hr _ ⟨f,inj,sub⟩) (slot_sum f inj ih)

theorem total_wrap (r k c n t) : total r k (wrap c n t) = total r k t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [wrap,up,total_node,gain_small _ _ (by simp),List.map_singleton,List.sum_singleton,
      Nat.zero_add,ih]

end
end Tree3.Measure

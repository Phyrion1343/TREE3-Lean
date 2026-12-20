import Tree3.WordBound

namespace Tree3.Book
open RT Comb Records Grid

def atCell (w : Word) (i : Nat) := w.getD i (false,0)
def padded : Nat → Word → Word
  | 0,_ => []
  | n+1,[] => (false,0)::padded n []
  | n+1,x::l => x::padded n l

private theorem pad_suffix {n : Nat} {w : Word} (h : w.length ≤ n) :
    ∃ t, padded n w = w++t := by
  induction n generalizing w with
  | zero => rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]; exact ⟨[],rfl⟩
  | succ n ih =>
    cases w with
    | nil => exact ⟨_,rfl⟩
    | cons x l =>
      obtain ⟨t,eq⟩ := ih (by simpa using h)
      exact ⟨t,by rw [padded,eq]; rfl⟩

private theorem pad_cons (n : Nat) (w : Word) :
    padded (n+1) w = atCell w 0 :: padded n w.tail := by cases w <;> rfl

private theorem tail_at (w : Word) (i : Nat) : atCell w.tail i = atCell w (i+1) := by
  cases w <;> rfl

private theorem padded_reads {w v : Word} {n : Nat}
    (h : ∀ j : Fin n, (atCell w j.val).1 = (atCell v j.val).1 ∧
        (atCell w j.val).2 ≤ (atCell v j.val).2) :
    Reads (padded n w) (padded n v) := by
  induction n generalizing w v with
  | zero => trivial
  | succ n ih =>
    rw [pad_cons,pad_cons]
    refine ⟨(h 0).1,(h 0).2,ih ?_⟩
    intro j
    rw [tail_at,tail_at]; exact h j.succ

private theorem total (w : Word) (d : Nat) :
    ((List.finRange d).map (fun i => (atCell w i.val).2)).sum ≤ mass w := by
  induction d generalizing w with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [List.finRange_succ,List.map_cons,List.map_map,List.sum_cons]
    have h := ih w.tail
    simp only [tail_at] at h
    have e : mass w = (atCell w 0).2 + mass w.tail := by
      cases w with
      | nil => rfl
      | cons x w => simp [mass,atCell]
    rw [e]
    exact Nat.add_le_add_left h _

private theorem one_cost (w : Word) (j : Nat) : (atCell w j).2 ≤ mass w := by
  induction w generalizing j with
  | nil => exact Nat.le_refl _
  | cons x w ih =>
    cases j with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact Nat.le_trans (ih j) (Nat.le_add_left _ _)

def code (d : Nat) (f : RT → Word) : Code d :=
  ⟨fun x i => (atCell (f x) i.val).1,fun x i => (atCell (f x) i.val).2⟩

theorem good_code {f : RT → Word} {d : Nat} {P : Class}
    (h : ∀ x, P x → TreeWord x (f x) ∧ (f x).length ≤ d) :
    (code d f).Valid P ∧ (code d f).Budget P := by
  refine ⟨⟨fun t ht j => Nat.le_trans (one_cost _ _) (h _ ht).1.weight,?_⟩,
    fun t ht => Nat.le_trans (total _ _) (h _ ht).1.weight⟩
  intro x hx y hy bit val
  obtain ⟨a,ea⟩ := pad_suffix (h x hx).2
  obtain ⟨b,eb⟩ := pad_suffix (h y hy).2
  have he : Reads (padded d (f x)) (padded d (f y)) :=
    padded_reads fun j => ⟨congrFun bit j,val j⟩
  rw [ea,eb] at he
  exact ((h x hx).1.compare (h y hy).1 he).1

theorem dim_bounds {s : Nat} (hs : 10^16 ≤ s) :
    54 ≤ dim s ∧ dim s ≤ 2^(10000*s*s) := by
  unfold dim
  constructor
  · have a := Nat.pow_le_pow_right (show 0 < 1000*s by omega) (show 1 ≤ 200*s by omega)
    rw [Nat.pow_one] at a; omega
  · have hb : 1000*s ≤ 2^(2*s) := by
      have a := exp_mono (show s+10 ≤ 2*s by omega)
      have : s < 2^s := Nat.lt_two_pow_self
      rw [Nat.pow_add] at a; omega
    apply Nat.le_trans (Nat.pow_le_pow_left hb (200*s))
    rw [← Nat.pow_mul]
    apply exp_mono
    rw [show 2*s*(200*s) = 400*(s*s) by grind,Nat.mul_assoc]
    omega

def bigCount (i : Nat) (w : Word) : Nat := (w.filter (fun a => decide (100*i ≤ a.2))).length

theorem count_add (i : Nat) (a b : Word) : bigCount i (a++b) = bigCount i a + bigCount i b := by
  simp [bigCount,List.filter_append]

private theorem count_aux {w : Word} {i : Nat} (hi : 0 < i)
    {js : List Nat} (dist : js.Nodup) (large : ∀ j ∈ js, 100*i ≤ (atCell w j).2) :
    js.length ≤ bigCount i w := by
  classical
  induction w generalizing js with
  | nil =>
    have e : js = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      have : 100*i ≤ 0 := large _ hj
      omega
    simp [e]
  | cons a w ih =>
    by_cases zero : 0 ∈ js
    · obtain ⟨l,m,rfl⟩ := List.append_of_mem zero
      have g : 100*i ≤ a.2 := large 0 (by simp)
      have d' : (0::(l++m)).Nodup := List.perm_middle.nodup_iff.mp dist
      obtain ⟨no,d⟩ := List.nodup_cons.mp d'
      have prop (j) (hj : j ∈ l++m) : 0 < j ∧ 100*i ≤ (atCell w j.pred).2 := by
        have ne : j ≠ 0 := fun e => no (e ▸ hj)
        have h := large j (List.perm_middle.symm.subset (List.mem_cons_of_mem _ hj))
        cases j with
        | zero => contradiction
        | succ j => exact ⟨Nat.succ_pos _,h⟩
      have h := ih (js := (l++m).map Nat.pred) (by
        rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ d
        intro x y hx hy ne
        have := (prop x hx).1; have := (prop y hy).1
        simp only [Nat.pred_eq_sub_one]; omega) (by
          intro j hj; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj; exact (prop _ hk).2)
      rw [List.length_map,List.length_append] at h
      simp [bigCount,g] at h ⊢; omega
    · have prop (j) (hj : j ∈ js) : 0 < j ∧ 100*i ≤ (atCell w j.pred).2 := by
        have ne : j ≠ 0 := fun e => zero (e ▸ hj)
        cases j with
        | zero => contradiction
        | succ j => exact ⟨Nat.succ_pos _,large _ hj⟩
      have h := ih (js := js.map Nat.pred) (by
        rw [List.Nodup,List.pairwise_map]
        apply List.Pairwise.imp_of_mem _ dist
        intro x y hx hy ne
        have := (prop _ hx).1; have := (prop _ hy).1
        simp only [Nat.pred_eq_sub_one]; omega) (by
          intro j hj; obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj; exact (prop _ hk).2)
      rw [List.length_map] at h
      simp only [bigCount,List.filter_cons] at h ⊢
      split <;> simp <;> omega

theorem count2 {d i : Nat} {f : RT → Word} {t : RT} (hi : 0 < i)
    (h : Many2 (Large (code d f) i t)) : 2 ≤ bigCount i (f t) := by
  obtain ⟨a,b,ha,hb,ne⟩ := h
  have n : a.val ≠ b.val := fun e => ne (Fin.ext e)
  apply count_aux (js := [a.val,b.val]) hi (by simp [n])
  intro k hk; simp at hk
  rcases hk with rfl|rfl
  · exact ha
  · exact hb

theorem count3 {d i : Nat} {f : RT → Word} {t : RT} (hi : 0 < i)
    (h : Many3 (Large (code d f) i t)) : 3 ≤ bigCount i (f t) := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := h
  apply count_aux (js := [a.val,b.val,c.val]) hi (by simp [Fin.val_inj,ab,ac,bc])
  intro k hk; simp at hk
  rcases hk with rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
end Tree3.Book

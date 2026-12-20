import Tree3.WordCode

namespace Tree3.Book
open RT Comb Records Grid

variable {i : Nat} {t : RT} {w : Word} {c d : Color}

theorem small_count (h : mass w < 100*i) : bigCount i w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show mass (a::w) = a.2 + mass w by rfl] at h
    have small : ¬ 100*i ≤ a.2 := by omega
    simp [bigCount,small] at ih ⊢
    exact ih (by omega)

theorem count_cell (b : Bool) (k i : Nat) (w : Word) :
    bigCount i ((b,k)::w) = (if 100*i ≤ k then 1 else 0) + bigCount i w := by
  by_cases h : 100*i ≤ k <;> simp [bigCount,h,Nat.add_comm]

theorem world_color {l : List RT} (h : World c (node d l)) : c = d := by
  obtain ⟨_,fig⟩ := h
  cases fig <;> rfl

theorem world_leaf (h : World c t) : Emb (leaf c) t := by
  cases t with
  | node d l => rw [world_color h]; exact leaf_node _ _

private theorem binary_branch {l m : List RT} (h : World c (node c l))
    (ne : l.length ≠ 1) (mem : t ∈ l) (big : 3 ≤ sz t)
    (pm : l.Perm (m++[t])) : Emb (fork c t) (node c l) := by
  have _ := pm.length_eq
  obtain ⟨_,fig⟩ := h
  cases fig with
  | tip => contradiction
  | stem => exact False.elim (ne rfl)
  | left ht =>
    simp at mem
    rcases mem with rfl|rfl
    · exact False.elim (by contradiction)
    · exact .refl _
  | right ht =>
    simp at mem
    rcases mem with rfl|rfl
    · exact swap_emb _ _ _
    · exact False.elim (by contradiction)

def full (c : Color) (i : Nat) : Nat → RT
  | 0 => line c i
  | k+1 => wrap c i (fork c (full c i k))

theorem rich_aux {i : Nat} {t : RT} {w : Word} {c : Color} (hi : 10^16 ≤ i) (tw : TreeWord t w) (hw : World c t)
    (j : Nat) (hj : j < bigCount i w) :
    Emb (full c i j) t ∧ (¬ Unary c t → Emb (fork c (full c i j)) t) := by
  cases tw with
  | @run d k y s stop child =>
    have eq := world_color (l := [wrap d k y]) hw
    subst d
    have sub := sub_wrap c (k+1) y
    have wh := world_down hw sub
    have cm : bigCount i (markColor c) = 0 :=
      small_count (by change 0 < 100*i; omega)
    rw [count_cell,count_add,cm,Nat.zero_add] at hj
    refine ⟨?_,fun bad => False.elim (bad ⟨_,rfl⟩)⟩
    split at hj
    · cases j with
      | zero => exact Comb.wrap_mono (by omega : i ≤ k+1) (world_leaf wh)
      | succ j =>
        have hit := (rich_aux hi child wh j (by omega)).2 stop
        exact Comb.wrap_mono (by omega : i ≤ k+1) hit
    · exact (rich_aux hi child wh j (by omega)).1.trans sub
  | @node d l small big a b ne perm groups heavy tail =>
    have eq := world_color hw
    subst d
    have len : l.length ≤ 2 := by
      obtain ⟨_,fig⟩ := hw
      cases fig <;> simp
    have plen := perm.length_eq
    rw [List.length_append] at plen
    have cm : bigCount i (markColor c) = 0 :=
      small_count (by change 0 < 100*i; omega)
    have ca : bigCount i a = 0 := small_count (by rw [groups.weight]; omega)
    rw [count_cell,count_add,count_add,cm,ca,if_neg (by omega)] at hj
    simp only [Nat.zero_add] at hj
    cases tail with
    | nil => rw [small_count (by change 0 < 100*i; omega)] at hj; omega
    | @cons y r u v first rest =>
      have er : r = [] := by
        apply Classical.byContradiction
        intro no
        have pos := List.length_pos_iff.mpr no
        rw [List.length_cons] at plen
        have es := List.eq_nil_of_length_eq_zero (by omega : small.length = 0)
        rw [es,List.nil_append] at perm
        have lf : leaf c ∈ l := by
          obtain ⟨_,fig⟩ := hw
          have ll : l.length = 2 := by omega
          cases fig <;> simp at ll ⊢
        have := heavy _ (perm.subset lf)
        contradiction
      subst r
      cases rest
      rw [count_cell,count_add,small_count (w := [(false,0)]) (by change 0 < 100*i; omega),
        if_neg (by omega),Nat.zero_add,Nat.add_zero] at hj
      have mem := perm.symm.subset (List.mem_append_right small (by simp : y ∈ [y]))
      have hit := (rich_aux hi first (world_down hw (.down mem (.refl _))) j hj).1
      have e := (fork_mono hit).trans (binary_branch hw ne mem (heavy y (by simp)) perm)
      exact ⟨(sub_fork _ _).trans e,fun _ => e⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_append,List.length_cons]; omega

theorem inside (hi : 10^16 ≤ i) (tw : TreeWord t w) (hw : World c t)
    (h : 3 ≤ bigCount i w) : ∀ z, K c z → sz z ≤ i → Emb z t := by
  intro z hz le
  obtain ⟨a,e,va⟩ := K_extend hz
  have hit : Emb (two c (fun _ => i)) t := (rich_aux hi tw hw 2 h).1
  apply e.trans
  refine (two_iff.mpr ?_).trans hit
  intro j
  unfold vol at va
  rcases axes j with rfl|rfl|rfl <;> dsimp <;> omega

end Tree3.Book

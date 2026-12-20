import Tree3.Tree

namespace Tree3

private theorem fin_sum {α : Type} (w : α → Nat) (l : List α) :
    ((List.finRange l.length).map (fun i => w (l.get i))).sum = (l.map w).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show List.finRange (a::l).length = 0 :: (List.finRange l.length).map Fin.succ
          from List.finRange_succ,List.map_cons,List.map_map,
      List.map_cons,List.sum_cons,List.sum_cons]
    exact congrArg (w a + ·) ih

private theorem injection_sum {α β : Type} {w : β → Nat} {g : α → Nat}
    {l : List β} {t : List α} (f : Fin l.length → α)
    (inj : Function.Injective f) (mem : ∀ i, f i ∈ t)
    (le : ∀ i, w (l.get i) ≤ g (f i)) :
    (l.map w).sum ≤ (t.map g).sum := by
  induction l generalizing t with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := List.append_of_mem (mem 0)
    have hm (i : Fin l.length) : f i.succ ∈ a++b := by
      have ne : f i.succ ≠ f 0 := fun h => Fin.succ_ne_zero i (inj h)
      simpa [ne] using mem i.succ
    have tail := ih (fun i => f i.succ) (fun _ _ h => Fin.succ_inj.mp (inj h)) hm
      (fun i => le i.succ)
    have first : w x ≤ g (f 0) := le 0
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem slot_sum {α β : Type} {w : α → Nat} {v : β → Nat} {l : List α} {t : List β}
    (f : Fin l.length → Fin t.length) (inj : Function.Injective f)
    (le : ∀ i, w (l.get i) ≤ v (t.get (f i))) :
    (l.map w).sum ≤ (t.map v).sum := by
  rw [← fin_sum v t]
  exact injection_sum f inj (fun i => List.mem_finRange _) le

theorem slot_length {α β : Type} {l : List α} {t : List β}
    (f : Fin l.length → Fin t.length) (inj : Function.Injective f) :
    l.length ≤ t.length := by
  have h := slot_sum (l := l) (t := t) (w := fun _ => 1) (v := fun _ => 1)
    f inj (fun _ => Nat.le_refl _)
  have e {γ : Type} (l : List γ) : (l.map (fun _ => 1)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih,Nat.add_comm]
  rw [e,e] at h; exact h

theorem forest_sum (l : List RT) : forestSize l = (l.map sz).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [forestSize,ih,List.map_cons,List.sum_cons]

theorem Emb.size_le {a b : RT} (h : Emb a b) : sz a ≤ sz b := by
  induction h with
  | down hy _ ih => exact Nat.le_trans ih (Nat.le_of_lt (child_lt hy))
  | @root c l m f inj _ ih =>
    rw [sz,sz,forest_sum,forest_sum]
    exact Nat.succ_le_succ (slot_sum f inj ih)

theorem root_emb {c : Color} {l m : List RT} (h : Matches Emb l m) :
    Emb (.node c l) (.node c m) := Emb.node_iff.mpr (.inr ⟨rfl,h⟩)

theorem swap_emb (c : Color) (x y : RT) : Emb (.node c [x,y]) (.node c [y,x]) := by
  let rev : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0
  have inj : Function.Injective rev :=
    by intro i j; exact (show ∀ i j : Fin 2, rev i = rev j → i = j by unfold rev; decide) i j
  refine .root rev inj ?_
  intro i
  have hi : i = 0 ∨ i = 1 := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
  rcases hi with rfl|rfl
  · exact Emb.refl x
  · exact Emb.refl y
end Tree3

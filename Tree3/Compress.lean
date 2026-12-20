import Tree3.Reduction
namespace Tree3

open RT Binary Comb

/-- Every observation with at most s vertices in x is also present in y. -/
def Fits (s : Nat) (x y : RT) := ∀ z, sz z ≤ s → Emb z x → Emb z y

namespace Fits
variable {s n m : Nat} {a b x y z : RT} {c : Color}

theorem of_emb (e : Emb x y) : Fits s x y := fun _ _ h => h.trans e

theorem trans (h : Fits s x y) (k : Fits s y z) : Fits s x z :=
  fun w hw e => k w hw (h w hw e)

theorem root {l t : List RT} (h : Matches (Fits s) l t) :
    Fits s (node c l) (node c t) := by
  obtain ⟨g,hg,sub⟩ := h
  intro w hw e
  cases w with
  | node d m =>
    rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
    · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
      exact .down (List.get_mem _ (g i)) (sub i _ hw he)
    · refine .root (fun i => g (f i)) (fun _ _ h => hf (hg h)) ?_
      intro i
      have lt := child_lt (y := node d m) (List.get_mem _ i)
      exact sub _ _ (by omega) (le i)

theorem pair_mono (h : Fits s x y) (k : Fits s a b) : Fits s (pair c x a) (pair c y b) :=
  root (Matches.cons h (Matches.cons k (Matches.nil _)))

theorem wrap_mono (h : Fits s x y) (n : Nat) : Fits s (wrap c n x) (wrap c n y) := by
  induction n with
  | zero => exact h
  | succ n ih => exact root (Matches.cons ih (Matches.nil _))

theorem wrap_cut (s n : Nat) (c : Color) (x : RT) : Fits s (wrap c n x) (wrap c s x) := by
  induction s generalizing n with
  | zero =>
    intro z hz; have := sz_pos z; omega
  | succ s ih =>
    induction n with
    | zero => exact of_emb (sub_wrap _ _ _)
    | succ n inner =>
      intro z hz e
      cases z with
      | node d l =>
        rcases Emb.node_iff.mp (show Emb (node d l) (up c (wrap c n x)) from e) with
          ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
        · simp at hy; subst y; exact inner _ hz he
        · have len := slot_length f hf
          match l with
          | [] => exact leaf_node _ _
          | [a] =>
            have he := le 0
            rw [show f 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at he
            have hl := child_lt (y := node d [a]) (x := a) (by simp [kids])
            exact up_iff.mpr (ih n a (by omega) he)
          | _::_::_ => simp at len

private theorem redirect {k : Nat} (h : k ≤ s) (t : List RT) (x : RT)
    (f : Fin k → Fin (List.replicate n x ++ t).length) (hf : Function.Injective f) :
    ∃ g : Fin k → Fin (List.replicate s x ++ t).length, Function.Injective g ∧
      ∀ i, (List.replicate n x ++ t).get (f i) = (List.replicate s x ++ t).get (g i) := by
  let g (i : Fin k) : Fin (List.replicate s x ++ t).length :=
    ⟨if (f i).val < n then i.val else s+((f i).val-n), by
      have lt := (f i).isLt
      simp only [List.length_append,List.length_replicate] at lt ⊢
      split <;> omega⟩
  refine ⟨g,?_,?_⟩
  · intro i j eq
    have ev := congrArg Fin.val eq
    simp only [g] at ev
    split at ev <;> split at ev
    · exact Fin.ext ev
    · omega
    · omega
    · exact hf (Fin.ext (by omega))
  · intro i
    rw [List.get_eq_getElem,List.get_eq_getElem]
    by_cases lt : (f i).val < n
    · have small : (g i).val < s := by simp [g,lt]; omega
      rw [List.getElem_append_left (by simpa using lt),List.getElem_replicate,
        List.getElem_append_left (by simpa using small),List.getElem_replicate]
    · have big : s ≤ (g i).val := by simp [g,lt]
      rw [List.getElem_append_right (by simp; omega),List.getElem_append_right (by simpa using big)]
      simp [g,lt]

theorem repeat_cut (s n : Nat) (c : Color) (x : RT) (t : List RT) :
    Fits s (node c (List.replicate n x ++ t)) (node c (List.replicate s x ++ t)) := by
  intro z hz e
  have pos := sz_pos z
  cases z with
  | node d m =>
    rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,f,hf,le⟩
    · apply Emb.down _ he
      change y ∈ _ ++ t
      rcases List.mem_append.mp hy with hy|hy
      · exact List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,(List.mem_replicate.mp hy).2⟩)
      · exact List.mem_append_right _ hy
    · have bound := length_le_size m
      rw [sz] at hz
      obtain ⟨g,hg,eq⟩ := redirect (s := s) (by omega) t x f hf
      exact .root g hg (fun i => (eq i) ▸ le i)

theorem repeat_middle (s n : Nat) (c : Color) (x : RT) (l t : List RT) :
    Fits s (node c (l++List.replicate n x++t)) (node c (l++List.replicate s x++t)) := by
  have h (k) : (l++List.replicate k x++t).Perm (List.replicate k x++(l++t)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right t
  exact (of_emb (perm_emb _ (h n))).trans
    ((repeat_cut s n c x (l++t)).trans (of_emb (perm_emb _ (h s).symm)))
end Fits
end Tree3

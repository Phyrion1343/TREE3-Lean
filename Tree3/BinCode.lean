import Tree3.Spine
namespace Tree3.Binary
open Comb RT
variable {r : Nat} {c : Color} {E : Codec c r} {x y a b : RT}

theorem Spine.rank (h : Spine E x a) : Rank (4*r+4) a := by
  induction h with
  | last hl => exact link_rank (E.light hl) (rank_perfect _ _)
  | more _ hl _ ih => exact link_rank (E.light hl) ih

theorem Spine.pure (h : Spine E x a) : Pure c a := by
  induction h with
  | last hl => exact link_pure (E.all_pure hl) (pure_perfect _ _)
  | more _ hl _ ih => exact link_pure (E.all_pure hl) ih

theorem Spine.big (h : Spine E x a) : sz (perfect c (4*r+4)) < sz a := by
  have := Nat.two_pow_pos (4*r+4)
  induction h with
  | last _ => rw [link_size]; omega
  | more _ _ _ ih => rw [link_size]; omega

theorem Spine.reflect (hx : Spine E x a) (hy : Spine E y b) (he : Emb a b) : Emb x y := by
  have := Nat.two_pow_pos (4*r+4)
  induction hy generalizing x a with
  | @last d l hl =>
    cases hx with
    | last hs =>
      rcases link_compare (E.light hs) (E.light hl) (rank_perfect _ _) he with e|⟨rfl,m,_⟩
      · exact False.elim (Nat.not_le_of_gt (Spine.big (E := E) (Spine.last hs)) e.size_le)
      · exact root_emb (E.recover hs hl m)
    | more hp hs tail =>
      rcases link_compare (E.light hs) (E.light hl) tail.rank he with e|⟨_,_,e⟩
      · have := e.size_le; rw [link_size] at this; have := tail.big; omega
      · exact False.elim (Nat.not_le_of_gt tail.big e.size_le)
  | @more d l t w z hp ht rest ih =>
    have mem : w ∈ l := hp.mem_iff.mpr (by simp)
    cases hx with
    | last hs =>
      rcases link_compare (E.light hs) (E.light ht) (rank_perfect _ _) he with e|⟨rfl,m,_⟩
      · exact .down mem (ih (.last hs) e)
      · exact (root_emb ((E.recover hs ht m).skip _)).trans (perm_emb _ hp.symm)
    | more hq hs tail =>
      rcases link_compare (E.light hs) (E.light ht) tail.rank he with e|⟨rfl,m,ee⟩
      · exact .down mem (ih (.more hq hs tail) e)
      · exact (perm_emb _ hq).trans ((root_emb
          ((E.recover hs ht m).cons (ih tail ee))).trans (perm_emb _ hp.symm))

private theorem factor_eq (r : Nat) : factor (r+1) = 16*factor r := by
  unfold factor
  rw [Nat.mul_add,Nat.pow_add]; omega

theorem Spine.size (h : Spine E x a) : sz a ≤ factor (r+1)*sz x := by
  have hf := factor_eq r
  have hp := Nat.two_pow_pos (4*r)
  have step : 2^(4*r+4) = 2^(4*r)*16 := Nat.pow_add _ _ _
  have low : 1 ≤ factor r := by unfold factor; omega
  induction h with
  | @last d l hl =>
    rw [link_size,List.length_map,sz,Nat.mul_add,Nat.mul_one,hf,Nat.mul_assoc 16]
    have b := E.all_size hl
    have u := length_le_size l
    have v := Nat.mul_le_mul_right (forestSize l) low
    rw [Nat.one_mul] at v
    have e := size_perfect c (4*r+4)
    rw [Nat.pow_succ] at e
    have fe : factor r = 100*2^(4*r) := rfl
    omega
  | @more d l t w z hp' ht _ ih =>
    rw [link_size,List.length_map,perm_size _ hp',sz,forestSize,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have b := E.all_size ht
    have u := length_le_size t
    have v := Nat.mul_le_mul_right (forestSize t) low
    rw [Nat.one_mul] at v
    have hh : factor (r+1)*forestSize t = 16*(factor r*forestSize t) := by
      rw [hf,Nat.mul_assoc]
    have fe : factor r = 100*2^(4*r) := rfl
    omega

theorem codec_exists (c : Color) (r : Nat) : Nonempty (Codec c r) := by
  induction r with
  | zero =>
    have no {x : RT} (h : ¬ Tall 0 x) : False := h (.zero _)
    exact ⟨⟨id,fun _ h => (no h).elim,fun _ h => (no h).elim,
      fun _ h => (no h).elim,fun _ _ h => (no h).elim⟩⟩
  | succ r ih =>
    obtain ⟨E⟩ := ih
    have ex (x : RT) : ∃ z, ¬ Tall (r+1) x → Spine E x z := by
      by_cases hx : Tall (r+1) x
      · exact ⟨x,fun no => False.elim (no hx)⟩
      obtain ⟨z,hz⟩ := spine_exists E x hx
      exact ⟨z,fun _ => hz⟩
    obtain ⟨f,hf⟩ := Classical.skolem.mp ex
    refine ⟨⟨f,fun _ h => (hf _ h).pure,?_,fun _ h => (hf _ h).size,
      fun _ _ h k => (hf _ h).reflect (hf _ k)⟩⟩
    intro x h
    rw [Nat.mul_add]; exact (hf _ h).rank

def Codec.copy (E : Codec c r) (x : RT) (j : Nat) :=
  pair c (mark c (4*r) (factor r) j) (E.f x)

theorem Codec.copy_pure (E : Codec c r) (h : ¬ Tall r x) (i : Nat) :
    Pure c (E.copy x i) := pure_pair (pure_mark ..) (E.pure _ h)

theorem Codec.copy_size (E : Codec c r) (h : ¬ Tall r x) {i : Nat} (hi : i ≤ factor r) :
    sz (E.copy x i) ≤ factor r * sz x + 4*factor r := by
  rw [copy,size_pair]
  have b := E.size _ h
  have e := mark_size c (4*r) hi
  rw [Nat.pow_add] at e
  have f : factor r = 100*2^(4*r) := rfl
  omega

theorem Codec.copy_reflect (E : Codec c r) (hx : ¬ Tall r x) (hy : ¬ Tall r y)
    {i j : Nat} (hi : i ≤ factor r) (hj : j ≤ factor r)
    (e : Emb (E.copy x i) (E.copy y j)) : i = j ∧ Emb x y := by
  have no : ¬ Emb (mark c (4*r) (factor r) i) (E.f y) :=
    fun h => (E.rank _ hy).2 ((mark_rank _ _ _ _).1.mono h)
  rcases pair_cases e with e|e|⟨a,b⟩|⟨a,_⟩
  · have := e.size_le; rw [size_pair] at this
    have := mark_size c (4*r) hi; have := mark_size c (4*r) hj; omega
  · exact False.elim (no ((pair_l _ _ _).trans e))
  · exact ⟨mark_inj hi hj a,E.reflect _ _ hx hy b⟩
  · exact False.elim (no a)
end Tree3.Binary

import Tree3.Segment
import Tree3.Tree

namespace Tree3
variable {α β : Type} {w : α → Nat} {r : α → α → Prop} {p : Nat} {l : List α}
    {P Q : α → Prop}

/-- Recover a coordinate sequence by choosing a representation for each item. -/
theorem Run.pull {s : β → β → Prop} {v : β → Nat} (h : Run w r p l)
    (f : β → α) (repr : ∀ a ∈ l, ∃ z, a = f z)
    (hv : ∀ z, v z ≤ w (f z)) (hs : ∀ y z, s y z → r (f y) (f z)) :
    ∃ t, Run v s p t ∧ t.map f = l := by
  induction h with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons p a l hc hb _ ih =>
    obtain ⟨x,rfl⟩ := repr a (by simp)
    obtain ⟨t,ht,rfl⟩ := ih (fun _ h => repr _ (List.mem_cons_of_mem _ h))
    exact ⟨x::t,.cons (Nat.le_trans (hv x) hc)
      (fun y hy h => hb _ (List.mem_map.mpr ⟨y,hy,rfl⟩) (hs _ _ h)) ht,rfl⟩

theorem first_other (cover : ∀ a ∈ l, P a ∨ Q a) (has : ¬ ∀ a ∈ l, P a) :
    ∃ u x t, l = u++x::t ∧ (∀ a ∈ u, P a) ∧ Q x := by
  induction l with
  | nil => simp at has
  | cons a l ih =>
    by_cases pa : P a
    · obtain ⟨u,x,t,e,hp,hq⟩ := ih (fun _ ha => cover _ (List.mem_cons_of_mem _ ha))
        (by intro h; exact has (by simpa [pa] using h))
      exact ⟨a::u,x,t,by rw [e]; rfl,by simpa [pa] using hp,hq⟩
    · exact ⟨[],a,l,rfl,by simp,(cover a (by simp)).resolve_left pa⟩

/-- Stable partition at a fixed budget. Early items fit even at p.
Every late item can only move to the right. -/
theorem Run.partition (h : Run w r p l) (cover : ∀ a ∈ l, P a ∨ Q a)
    (small : ∀ a ∈ l, P a → w a ≤ p) :
    ∃ u t : List α, u.length + t.length = l.length ∧ Run w r p u ∧
      Run w r (p+u.length) t ∧ (∀ a ∈ u, P a) ∧ (∀ a ∈ t, Q a) := by
  suffices aux : ∀ j, Run w r j l →
      ∃ u t : List α, u.length + t.length = l.length ∧ u.Pairwise (fun a b => ¬r a b) ∧
        Run w r (j+u.length) t ∧ (∀ a ∈ u, P a ∧ w a ≤ p) ∧
        (∀ a ∈ t, Q a) ∧ (∀ a ∈ u, a ∈ l) ∧ (∀ a ∈ t, a ∈ l) by
    obtain ⟨u,t,eq,hu,ht,up,tq,_⟩ := aux p h
    exact ⟨u,t,eq,Run.iff_indices.mpr ⟨fun i _ =>
      Nat.le_trans (up _ (List.getElem_mem _)).2 (by omega),hu⟩,ht,fun _ ha => (up _ ha).1,tq⟩
  clear h
  induction l with
  | nil => exact fun j _ => ⟨[],[],rfl,.nil,.nil,by simp⟩
  | cons x l ih =>
    intro j hj
    obtain ⟨cx,bx,k⟩ := hj.uncons
    obtain ⟨u,t,eq,hu,ht,up,tq,us,ts⟩ := ih
      (fun y hy => cover y (List.mem_cons_of_mem _ hy))
      (fun y hy => small y (List.mem_cons_of_mem _ hy)) _ k
    rcases cover x (by simp) with px|qx
    · refine ⟨x::u,t,by simp only [List.length_cons]; omega,
        .cons (fun y hy => bx _ (us _ hy)) hu,?_,?_,tq,?_,?_⟩
      · rw [List.length_cons,show j+(u.length+1) = j+1+u.length by omega]; exact ht
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨px,small _ (by simp) px⟩
        · exact up _ hy
      · exact fun _ hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (us _))
      · exact fun _ hy => List.mem_cons_of_mem _ (ts _ hy)
    · refine ⟨u,x::t,by simp only [List.length_cons]; omega,hu,
        .cons (by omega) (fun _ hy => bx _ (ts _ hy)) ?_,up,?_,?_,?_⟩
      · rw [show j+u.length+1 = j+1+u.length by omega]; exact ht
      · simpa [qx] using tq
      · exact fun _ hy => List.mem_cons_of_mem _ (us _ hy)
      · exact fun _ hy => List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (ts _))

/-- A chain ordered by size. -/
def Chain (S : RT → Prop) := ∀ a, S a → ∀ b, S b → sz a ≤ sz b → Emb a b

private theorem chain_len {S : RT → Prop} {l : List RT} {b : Nat}
    (hc : Chain S) (h : l.Pairwise (fun a b => ¬ Emb a b))
    (hs : ∀ a ∈ l, S a ∧ sz a < b) : l.length < b ∨ b = 0 := by
  induction l generalizing b with
  | nil => simp; omega
  | cons x l ih =>
    obtain ⟨f,t⟩ := List.pairwise_cons.mp h
    obtain ⟨px,lt⟩ := hs x (by simp)
    have u := ih (b := sz x) t (by
      intro a ha
      have pa := (hs _ (List.mem_cons_of_mem _ ha)).1
      exact ⟨pa,Nat.lt_of_not_ge (fun le => f a ha (hc _ px _ pa le))⟩)
    have := sz_pos x
    rw [List.length_cons]; omega

theorem chains_bound {l : List RT} (h : Run sz Emb p l) (cs : List (RT → Prop))
    (hc : ∀ S ∈ cs, Chain S) (es : List RT)
    (covered : ∀ a ∈ l, a ∈ es ∨ ∃ S ∈ cs, S a) :
    p+l.length ≤ 2^cs.length*(p+es.length) := by
  classical
  induction h generalizing cs es with
  | @nil p =>
    have := Nat.mul_le_mul_right (p+es.length) (show 1 ≤ 2^cs.length from Nat.two_pow_pos _)
    rw [Nat.one_mul] at this
    rw [List.length_nil]; omega
  | @cons p x l cx bx k ih =>
    rw [List.length_cons,show p+(l.length+1) = p+1+l.length by omega]
    rcases covered x (by simp) with he|⟨S,hs,px⟩
    · obtain ⟨a,b,rfl⟩ := List.append_of_mem he
      have e : p+(a++x::b).length = p+1+(a++b).length := by simp; omega
      rw [e]
      apply ih cs hc (a++b)
      intro y hy
      have ne : y ≠ x := by rintro rfl; exact bx _ hy (.refl _)
      simpa [ne] using covered y (List.mem_cons_of_mem x hy)
    · have chain := hc S hs
      obtain ⟨a,b,rfl⟩ := List.append_of_mem hs
      let sub := l.filter (fun y => decide (S y))
      have sub_mem (y) : y ∈ sub ↔ y ∈ l ∧ S y := by simp [sub]
      have small : sub.length < p := by
        have hh := chain_len (l := sub) (b := sz x) chain (k.pairwise.filter _) (by
          intro y hy
          obtain ⟨hy,py⟩ := (sub_mem y).mp hy
          exact ⟨py,Nat.lt_of_not_ge (fun le => bx _ hy (chain _ px _ py le))⟩)
        have := sz_pos x; omega
      have cover (y) (hy : y ∈ l) : y ∈ es++sub ∨ ∃ T ∈ a++b, T y := by
        rcases covered _ (List.mem_cons_of_mem x hy) with ey|⟨T,hT,py⟩
        · exact .inl (List.mem_append_left _ ey)
        · simp only [List.mem_append,List.mem_cons] at hT
          rcases hT with ha|rfl|hb
          · exact .inr ⟨_,List.mem_append_left _ ha,py⟩
          · exact .inl (List.mem_append_right _ ((sub_mem _).mpr ⟨hy,py⟩))
          · exact .inr ⟨_,List.mem_append_right _ hb,py⟩
      have valid : ∀ T ∈ a++b, Chain T := by
        intro T ht
        apply hc
        rcases List.mem_append.mp ht with ha|hb
        · exact List.mem_append_left _ ha
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      apply Nat.le_trans (ih _ valid _ cover)
      rw [show (a++S::b).length = (a++b).length+1 by simp [Nat.add_assoc],Nat.pow_succ,
        Nat.mul_assoc,show (es++sub).length = es.length+sub.length from List.length_append]
      exact Nat.mul_le_mul_left _ (by omega)

end Tree3

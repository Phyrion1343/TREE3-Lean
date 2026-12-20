import Tree3.Start

namespace Tree3
open RT Binary Comb

def Seen (P : Color → RT → Prop) (v : List RT) := ∀ c, ∃ y ∈ v, P c y

structure Visit (P : Color → RT → Prop) (seq : List RT) where
  c : Color
  u : List RT
  x : RT
  l : List RT
  eq : seq = u++x::l
  free : ∀ y ∈ u, ¬ P c y
  first : P c x
  seen : Seen P (u++[x])
  earliest : ∀ v w, seq = v++w → Seen P v → 1+u.length ≤ v.length

variable {P : Color → RT → Prop} {seq : List RT} {N : Nat}

theorem visit_exists (all : Seen P seq) : Nonempty (Visit P seq) := by
  let ok := fun n => ∃ v w, seq = v++w ∧ Seen P v ∧ v.length = n
  obtain ⟨n,⟨v,l,e,hs,rfl⟩,mn⟩ := least_witness ok ⟨_,seq,[],by simp,all,rfl⟩
  rcases List.eq_nil_or_concat v with rfl|⟨u,x,eq⟩
  · obtain ⟨_,hm,_⟩ := hs 0; simp at hm
  rw [List.concat_eq_append] at eq
  subst v
  rw [List.append_assoc] at e
  have first (v w) (h : seq = v++w) (s : Seen P v) : 1+u.length ≤ v.length := by
    have b := mn _ ⟨v,w,h,s,rfl⟩
    simp only [List.length_append,List.length_singleton] at b; omega
  have no : ¬ Seen P u := fun h => by have := first _ _ e h; omega
  obtain ⟨c,hc⟩ := Classical.not_forall.mp no
  obtain ⟨y,hy,py⟩ := hs c
  rcases List.mem_append.mp hy with hy|hy
  · exact False.elim (hc ⟨_,hy,py⟩)
  rw [List.mem_singleton] at hy; subst y
  exact ⟨⟨c,u,x,l,e,fun _ hm hp => hc ⟨_,hm,hp⟩,py,hs,first⟩⟩

namespace Visit
variable (v : Visit P seq)
def pos := 1+v.u.length

theorem whole : seq = (v.u++[v.x])++v.l := by rw [List.append_assoc]; exact v.eq

theorem prefix_run (h : Run sz Emb 1 seq) : Run sz Emb 1 v.u := by
  rw [v.eq] at h; exact h.split.1

theorem suffix_run (h : Run sz Emb 1 seq) : Run sz Emb (v.pos+1) v.l := by
  rw [v.eq] at h; exact h.split.2.1.uncons.2.2

theorem len (v : Visit P seq) : seq.length = v.pos+v.l.length := by
  rw [congrArg List.length v.eq,List.length_append,List.length_cons]; unfold pos; omega

theorem bans (h : Run sz Emb 1 seq) (c : Color) :
    ∃ y, P c y ∧ sz y ≤ v.pos ∧ ∀ z ∈ v.l, ¬ Emb y z := by
  rw [v.whole] at h
  obtain ⟨y,hy,py⟩ := v.seen c
  refine ⟨_,py,?_,h.split.2.2 _ hy⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  have := (Run.iff_indices.mp h.split.1).1 j hj
  rw [List.length_append,List.length_singleton] at hj; unfold pos; omega

theorem suffix_subset (v : Visit P seq) {Q} (w : Visit Q seq) (le : v.pos ≤ w.pos) :
    w.l ⊆ v.l := by
  have sub : v.l <:+ seq := ⟨_,v.whole.symm⟩
  have sub' : w.l <:+ seq := ⟨_,w.whole.symm⟩
  have eq : w.l = v.l.drop (w.pos-v.pos) := by
    have a := List.suffix_iff_eq_drop.mp sub
    have b := List.suffix_iff_eq_drop.mp sub'
    rw [a,List.drop_drop,show seq.length-v.l.length+(w.pos-v.pos) =
      seq.length-w.l.length by have := v.len; have := w.len; omega,← b]
  rw [eq]; exact List.drop_subset _ _
end Visit

namespace Binary
variable (v : Visit Pure seq)

theorem after_rank (h : Run sz Emb 1 seq) : Light (3*v.pos) v.l := by
  intro y hy
  apply rank_bound
  intro c
  obtain ⟨x,hx,hb,no⟩ := v.bans h c
  exact ⟨x,hx,hb,no y hy⟩

theorem early_impossible (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N)
    (v : Visit Pure seq) : 10^16 ≤ v.pos := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨w,run,free,big⟩ := start v.c
  have sp := small_factor _ (show 1 ≤ v.pos by unfold Visit.pos; omega) small
  exact copy_contradiction hn (v.suffix_run h) (after_rank v h) (eq.symm.trans v.len)
    run free (Nat.le_trans sp big)

theorem barred (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N)
    (v : Visit Pure seq) {y : RT} (hy : y ∈ v.l) :
    ¬ TripleAt v.pos (fun t => ¬ Pure v.c t) y := by
  intro ex
  have big := early_impossible hn h eq v
  have safe : ∀ z ∈ v.u, ¬ Emb z y := by
    rw [v.eq] at h
    exact fun _ hz => h.split.2.2 _ hz _ (List.mem_cons_of_mem _ hy)
  obtain ⟨l,run,free,len⟩ := ex.grow big (v.prefix_run h) rfl safe
  have out : ∀ z ∈ v.u++l, ¬ Pure v.c z := by
    intro z hz; exact (List.mem_append.mp hz).elim (v.free _) (free _)
  have le : factor (3*v.pos)*(v.pos+5) ≤ 1+(v.u++l).length := by
    rw [List.length_append,← Nat.add_assoc]
    exact Nat.le_trans (large_factor _ big) len
  exact copy_contradiction hn (v.suffix_run h) (after_rank v h) (eq.symm.trans v.len)
    run out le
end Binary

theorem TripleAt.weaken {p q : Nat} {D : RT → Prop} {x : RT}
    (h : TripleAt q D x) (le : p ≤ q) : TripleAt p D x := by
  obtain ⟨f,g,a,b,c⟩ := h
  exact ⟨f,g,⟨a.outside,a.size,a.desc,fun _ _ hs => a.back _ _ (Nat.le_trans hs le)⟩,
    ⟨b.outside,b.size,b.desc,fun _ _ hs => b.back _ _ (Nat.le_trans hs le)⟩,c⟩

theorem visits_ordered (v : Visit Pure seq) (w : Visit World seq) : v.pos ≤ w.pos := by
  have s : Seen Pure (w.u++[w.x]) := by
    intro c
    obtain ⟨x,hx,h⟩ := w.seen c
    exact ⟨_,hx,of_world h⟩
  have le := v.earliest _ _ w.whole s
  rw [List.length_append,List.length_singleton] at le
  unfold Visit.pos; omega

theorem visits_exist (hn : IsTREE3 N) (h : Run sz Emb 1 seq) (eq : seq.length = N) :
    Nonempty (Visit Pure seq) ∧ Nonempty (Visit World seq) :=
  ⟨visit_exists (fun c => ⟨_,hn.has_leaf h eq c,pure_leaf c⟩),
   visit_exists (fun c => ⟨_,hn.has_leaf h eq c,0,.tip⟩)⟩

end Tree3

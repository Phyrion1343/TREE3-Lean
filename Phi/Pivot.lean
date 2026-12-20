import Phi.Launch
namespace Phi
open Tree3 RT Binary Position Classical

variable {c : Color} {M x y t s : RT} {k m : List RT} {a b : T} {i j u v z n : Nat}
  {L A D : RT → Prop} {R : List RT → Prop} {l : List RT}

def Extra (M : RT) (R : List RT → Prop) (k : List RT) :=
  k = [] ∨ ∃ l, k = M::l ∧ R l
def Single (P : RT → Prop) (l : List RT) := ∃ t, l = [t] ∧ P t
def Either (D : RT → Prop) (l : List RT) := l = [] ∨ Single D l

theorem trivial_rank {X : Space} {P : X.α → Prop}
    (h : ∀ x, P x → ∀ y, P y → X.rel x y) (j) : Rated X P (S j) 1 :=
  ⟨_,point h,op_high (by simp [Z_lt (Atom.high _)])⟩

theorem nil_rate (n) : Rated Forest (· = []) (S n) 1 :=
  trivial_rank (by rintro _ rfl _ rfl; exact Matches.nil _) _

theorem Rated.single (h : Rated Tree D (S n) u) :
    Rated Forest (Single D) (S n) u := by
  refine h.pull (fun l t => l = [t]) ?_ ?_
  · rintro l ⟨t,rfl,p⟩
    exact ⟨t,p,rfl,Nat.le_refl _⟩
  · rintro _ _ _ _ rfl rfl e
    exact Matches.cons e (Matches.nil _)

theorem Rated.extra (h : Rated Forest R (S n) u) (M) :
    Rated Forest (Extra M R) (S n) (1+1+u) := by
  unfold Extra
  apply (nil_rate _).sum
  refine h.pull (fun l t => l = M::t) ?_ ?_
  · rintro l ⟨t,rfl,p⟩
    exact ⟨t,p,rfl,Nat.le_add_left _ _⟩
  · rintro _ _ _ _ rfl rfl e
    exact Matches.cons (Emb.refl _) e

theorem Rated.either (h : Rated Tree D (S n) u) :
    Rated Forest (Either D) (S n) (1+1+u) := (nil_rate _).sum h.single

theorem Rated.rows (h : Rated Tree A (S n) u) (g : Rated Forest R (S n) v) (c) :
    Rated Tree (Rows c A R) (S n) (1+u+v) := by
  obtain ⟨_,p,f⟩ := h
  obtain ⟨_,q,g⟩ := g
  exact ⟨_,p.rows q c,((Small.add ⟨p.nf,f⟩ ⟨q.nf,g⟩).pow).lt⟩

theorem end_rows (h : Rated Tree L B u) (g : Rated Forest R V v)
    (hA : Rate Tree A B 11) (r : Run sz Emb i l) (ok : All (Mixed c L A R) l)
    (p : 1 ≤ i) (e : i ≤ 10) (cap : u+v ≤ 10000*scale) : Done i l := by
  intro z hz
  obtain ⟨_,q,b⟩ := h
  obtain ⟨_,k,t⟩ := g
  exact mixed_end q b k t hA r ok p (by
    have := first_le; have := scale_big; have := scale_pos; omega)

theorem ordinary (x : RT) (m : A x) : Rows c A (Extra M R) x :=
  ⟨x,[],m,.inl rfl,.inl ⟨rfl,rfl⟩⟩

def Full (c : Color) (M : RT) (L A D : RT → Prop) :=
  Mixed c L A (Extra M (Either D))

theorem pivot_rate (p : Extra M (Either D) k) (hD : Rate Tree D V 2)
    (s : forestSize k ≤ j) (le : j ≤ z) (big : 256 ≤ z) :
    ∃ P, Rated Tree P V (overhead (2*(z+1)^2)) ∧
      ∀ t, D t → ¬ Matches Emb k [M,t] → P t := by
  have w : z+1 ≤ (z+1)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
  have trivial' : Rated Tree (fun _ => False) V (overhead (2*(z+1)^2)) :=
    ⟨_,(empty Tree).weaken (overhead_pos _),Z_lt (.high _)⟩
  rcases p with rfl|⟨l,rfl,(rfl|⟨x,rfl,hx⟩)⟩
  · exact ⟨_,trivial',fun _ _ g => g (Matches.nil _)⟩
  · exact ⟨_,trivial',fun _ _ g => g (Matches.cons (.refl _) (.nil _))⟩
  · obtain ⟨b,v,t,q,g⟩ := hD.cut hx
    have u : 2+Tree.cost x ≤ 2*(z+1)^2 := by
      change 2+sz _ ≤ _
      simp only [forestSize] at s
      omega
    exact ⟨_,⟨_,g.weaken (Nat.le_trans q (overhead_mono u)),t⟩,
      fun _ p bad => ⟨p,fun e => bad (.cons (.refl _) (.cons e (.nil _)))⟩⟩

theorem pivot (h : Rated Tree L E u) (hA : Rate Tree A B 11)
    (hD : Rate Tree D V 2) (e : Rows c A (Extra M (Either D)) t) (cost : sz t ≤ j)
    (hj : 1 ≤ j) (le : j ≤ z) (big : 256 ≤ z) (start : u ≤ z) :
    ∃ L' R' u' v', Rated Tree L' B u' ∧ Rated Forest R' V v' ∧
      16*(u'+v'+32+(j+1)+1) ≤ 2^(2^(2^(z+1))) ∧
      ∀ s, Full c M L A D s → ¬ Emb t s → Mixed c L' A R' s := by
  obtain ⟨x,k,px,pk,q⟩ := e
  obtain ⟨d,w,lt,cap,r⟩ := hA.cut px
  have size := q.size
  obtain ⟨P,b,m⟩ := pivot_rate pk hD (by omega) le big
  have low : Rated Tree (Tree.cut A x) B w := ⟨_,r,lt⟩
  have pure : Rated Tree D B 2 := ⟨_,hD,high_lt (by decide)⟩
  have left := (h.up (lt_trans E_small (high_lt (show 1 < 3 by decide)))).sum
    (low.rows (pure.either.extra M) c)
  refine ⟨_,_,_,_,left,b.either.extra M,?_,?_⟩
  · have v2 : z+1 ≤ (z+1)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.le_trans cap (overhead_mono
      (show 11+Tree.cost x ≤ 2*(z+1)^2 by change 11+sz x ≤ _; omega))
    have := overhead_pos (2*(z+1)^2)
    simpa only [Nat.one_mul] using split_budget (M := 1) (m := 1)
      (v := 1+u+(1+w+(1+1+(1+1+2)))+(1+1+(1+1+overhead (2*(z+1)^2)))+32)
      big hj le (by decide) (by omega) (by omega) (by omega)
  · rintro s (p|⟨x',k',hx,hk,f⟩) bad
    · exact .inl (.inl p)
    by_cases a : Emb x x'
    · refine .inr ⟨_,_,hx,?_,f⟩
      rcases hk with rfl|⟨l,rfl,(rfl|⟨y,rfl,hy⟩)⟩
      · exact .inl rfl
      · exact .inr ⟨[],rfl,.inl rfl⟩
      · exact .inr ⟨_,rfl,.inr ⟨y,rfl,m y hy (fun p => bad (q.link f a p))⟩⟩
    · exact .inl (.inr ⟨_,_,⟨hx,a⟩,hk,f⟩)

theorem end_full (h : Rated Tree L E u) (hA : Rate Tree A B 11)
    (hD : Rate Tree D V 2) (r : Run sz Emb i l) (ok : All (Full c M L A D) l)
    (p : 1 ≤ i) (e : i ≤ 10) (cap : u ≤ 10000*scale) : Done i l := by
  have big := first_huge
  have bud := scale_big
  have next : first < secondArg := F_gt E _
  have pre {m} (q : Run sz Emb i m) (v : All L m) : i+m.length ≤ secondArg := by
    obtain ⟨a,g,b⟩ := h
    have t := g.length (x := first) q v p (by omega)
    have j := four_limit g.nf E_nf E_lim (pow_close (xs := [unit,Phi.next V]) (by decide) b)
    exact Nat.le_trans t (F_le g.nf.idx E_nf (.inl j)
      (by have := wt_idx g.nf; have := g.wt; omega))
  intro z hz
  rcases first_out L l with v|⟨k,t,m,rfl,g,bad⟩
  · exact Nat.le_trans (pre r v) (Nat.le_trans second_le (Nat.le_trans hz
      (Nat.le_of_lt (G_gt _ _))))
  have le := pre r.split.1 g
  obtain ⟨cost,avoid,tail⟩ := r.split.2.1.uncons
  have tag := (ok t (List.mem_append_right _ List.mem_cons_self)).resolve_left bad
  obtain ⟨L',R',u',v',r',s',step,cover⟩ := pivot h hA hD tag cost (by omega)
    le (by omega) (by omega)
  have after := Nat.le_trans step (Nat.le_trans (F_three (by omega))
    (Nat.le_trans (F_le three_nf E_nf (.inl three_E) (by have := three_cost; omega))
      (Nat.le_trans launch hz)))
  have ok' : All (Mixed c L' A R') m := fun x mx =>
    cover _ (ok _ (List.mem_append_right _ (List.mem_cons_of_mem _ mx))) (avoid _ mx)
  obtain ⟨_,q,d⟩ := r'
  obtain ⟨_,v,b⟩ := s'
  rw [List.length_append,List.length_cons,show i+(k.length+(m.length+1)) =
    i+k.length+1+m.length by omega]
  exact mixed_end q d v b hA tail ok' (by omega) after

end Phi

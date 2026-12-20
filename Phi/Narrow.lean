import Phi.ShortForest
import Phi.Descent

/-! A monochromatic forbidden tree bounds the arities of its residual.
For a triple of forbidden trees, the least expensive member suffices
for the last ordinal block. -/
namespace Phi
open Tree3 RT Position Classical
open Tree3.Comb hiding All
open Tree3.Binary hiding mark
variable {c : Color} {l m : List RT} {x y z : RT} {a : T} {j n w : Nat}

theorem mf_diag (p : 2 ≤ j) (t : a < diag j) : mf a < diag j := by
  refine Below.root ?_ (.inr ⟨rfl,.inl ?_⟩)
  · change ∀ b ∈ [unit,a], b < diag j
    simp [diag_gt,t]
  · simp only [mf,op,T.args,diag,List.length_cons,List.length_nil,List.length_replicate]
    omega

theorem vr_diag {L} (len : n+1 < j) (h : ∀ s ∈ L, s.rank < diag j) :
    vr n L < diag j := by
  refine Below.root ?_ (.inr ⟨rfl,.inl ?_⟩)
  · exact vr_bdd (diagNF _) (diag_atom _) (diag_gt _) h
  · simp only [vr,op,T.args,diag,List.length_cons,cols_len,List.length_replicate]
    omega

theorem charge_sum (l) :
    charges (fun a => 5*sz a-3) l + l.length = 5*forestSize l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := sz_pos x
    rw [charges,List.length_cons,forestSize]; omega

/-- Both the width of the ordinal and the control parameter
for this initial residual are linear in the size of the forbidden tree. -/
theorem mono_narrow (h : Mono c x) (big : 2 ≤ j) (e : sz x ≤ j+1) :
    Reduced Tree (Tree.cut (Mono c) x) (diag j) (5*sz x-3) := by
  induction x using (measure sz).wf.induction with
  | h x recs =>
    obtain ⟨l,rfl,p⟩ := h.tip_form
    rw [sz] at e ⊢
    have sub (a) (m : a ∈ l) :
        Reduced Tree (Tree.cut (Mono c) a) (diag j) (5*sz a-3) := by
      have lt := child_lt (x := a) (y := node c l) m
      rw [sz] at lt
      exact recs a (by change sz a < sz _; rwa [sz]) (p _ m) (by omega)
    obtain ⟨R,s,k,f⟩ := fails_under (cap := diag j) (fun a => 5*sz a-3) (fun {_} _ t => mf_diag big t)
      c (P := Tree.cut (Mono c) (node c l)) (fun _ m => m.1) sub 0
    have b : Builds (Tree.cut (Mono c) (node c l)) R := by
      rintro ⟨d,ys⟩ ht
      have eq : d = c := Mono.head ht.1
      subst d
      exact f ys (((mono_closed c).res c).cut ys ht) (fun q => ht.2 (root_emb q))
        [] rfl (by simp [All]) ys (.refl _)
    have a := length_le_size l
    refine ⟨_,_,vr_diag (n := l.length-2) (by omega) (fun _ m => (k _ m).2),?_,
      scheme (n := l.length-2) (fun _ m => by have := (k _ m).1; omega) b⟩
    have := charge_sum l
    unfold vw; omega

theorem add_miss (px : Mono c x)
    (nf : NF a) (h : Choices a (Miss c l) n w) :
    Choices (V ⊞ a) (Miss c (x::l)) (1+n)
      (1+(5*sz x+1)+(w+n*(1+2))) := by
  obtain ⟨b,v,t,z,g⟩ := mono_narrow px (j := sz x+2) (by omega) (by omega)
  have vs : v ≤ 5*sz x := by omega
  have low := lt_trans (mf_diag (by omega) t) (diag_hi _ 0)
  have left := Choices.one (Product.last (g.weaken vs).bag)
    (lt_le low (le_add (.high 0) nf))
  have right := h.prepend (mono_rate c) nf
  refine (left.join right).sub ?_
  rintro ys ⟨ok,bad⟩
  by_cases f : ∃ y ∈ ys, Emb x y
  · obtain ⟨y,m,e⟩ := f
    obtain ⟨ts,perm⟩ := pop m
    obtain ⟨hy,ht⟩ := all_cons (all_perm perm ok)
    exact .inr ⟨y,ts,perm,hy,ht,
      fun q => bad ((Matches.cons e q).whole (perm_matches perm.symm))⟩
  · exact .inl (fun y m => ⟨ok _ m,fun e => f ⟨_,m,e⟩⟩)

theorem narrow_three (p : All (Mono c) [x,y,z])
    (small : sz z ≤ arityCap+1) :
    Rated Forest (Miss c [x,y,z]) (pow D) (10*forestSize [x,y,z]+28) := by
  obtain ⟨px,pl⟩ := all_cons p
  obtain ⟨py,pl⟩ := all_cons pl
  simp only [forestSize]
  obtain ⟨b,v,t,h,g⟩ := mono_narrow (all_cons pl).1 cap_big small
  have vs : v ≤ 5*sz z := by omega
  have base : Choices (diag arityCap) (Miss c [z]) 1 (5*sz z+1) := by
    refine (Choices.one (Product.last (g.weaken vs).bag) (mf_diag cap_big t)).sub ?_
    rintro ys ⟨ok,bad⟩ q m
    obtain ⟨_,e⟩ := pop m
    exact ⟨ok _ m,fun f => bad ((Matches.cons f (.nil _)).whole (perm_matches e.symm))⟩
  have q := add_miss px ((NF.high 0).add (diagNF _))
    (add_miss py (diagNF _) base)
  have eq : D = V ⊞ (V ⊞ diag arityCap) := by
    unfold D
    rw [blocks,blocks,blocks,(NF.high 0).addZ,assoc (.high 0) (.high 0) (diagNF _)]
  rw [← eq] at q
  obtain ⟨d,r,lt⟩ := q.collect D_nf (fun _ j => j.rate)
  exact ⟨_,r.weaken (by omega),lt⟩

theorem narrow_miss (p : All (Mono c) l) (cost : forestSize l ≤ reserve-5)
    (le : l.length ≤ 3) :
    Rated Forest (Miss c l) (pow D) (10*reserve) := by
  have aux {a b d : RT} (h : All (Mono c) [a,b,d]) (sm : sz d ≤ arityCap+1)
      (size : forestSize [a,b,d] ≤ reserve-3) (m : Matches Emb l [a,b,d]) :
      Rated Forest (Miss c l) (pow D) (10*reserve) := by
    refine ((narrow_three h sm).relax (by have := reserve_big; omega : 10*forestSize [a,b,d]+28 ≤ 10*reserve)).sub ?_
    rintro ys ⟨ok,bad⟩
    exact ⟨ok,fun q => bad (m.whole q)⟩
  have tip : Mono c (leaf c) := by
    intro t e
    rw [emb_leaf e]; rfl
  have z : sz (leaf c) ≤ arityCap+1 := by change 1 ≤ _; omega
  by_cases h : l.length ≤ 2
  · match l with
    | [] =>
      refine aux (a := leaf c) (b := leaf c) (by simp [All,tip]) z ?_ (.nil _)
      change 3 ≤ reserve-3; have := reserve_big; omega
    | [a] =>
      refine aux (a := a) (b := leaf c) ?_ z ?_ (.cons (.refl _) (.nil _))
      · simp [All,(all_cons p).1,tip]
      · simp only [forestSize,show sz (leaf c) = 1 by rfl] at cost ⊢
        have := reserve_big; omega
    | [a,b] =>
      refine aux (a := a) (b := b) ?_ z ?_ (.cons (.refl _) (.cons (.refl _) (.nil _)))
      · simp [All,(all_cons p).1,(all_cons (all_cons p).2).1,tip]
      · simp only [forestSize,show sz (leaf c) = 1 by rfl] at cost ⊢
        have := reserve_big; omega
    | _::_::_::_ => simp at h
  have e : ∃ x y z, l.Perm [x,y,z] ∧ sz z ≤ arityCap+1 := by
    match l with
    | [] | [_] | [_,_] => simp at h
    | _::_::_::_::_ => simp at le
    | [x,y,z] =>
      simp only [forestSize] at cost
      by_cases a : sz z ≤ arityCap+1
      · exact ⟨x,y,z,.refl _,a⟩
      by_cases b : sz y ≤ arityCap+1
      · exact ⟨x,z,y,.cons _ (.swap _ _ _),b⟩
      exact ⟨y,z,x,(List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)),
        by unfold arityCap at *; omega⟩
  obtain ⟨x,y,z,pr,k⟩ := e
  rw [perm_cost pr] at cost
  exact aux (all_perm pr p) k (by omega) (perm_matches pr)

end Phi

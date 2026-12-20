import Phi.Poly
namespace Phi
open Tree3 Position Classical
variable {n d w : Nat} {L M : List Slot} {P : RT → Prop} {x y : RT} {l : List RT} {s : Slot}

theorem vw_low (n L) : n+2 ≤ vw n L ∧ load L+1 ≤ vw n L :=
  by unfold vw; omega

theorem slot_pay {u v j z : Nat} (a : n ≤ d) (b : u+v ≤ d) (e : j ≤ d)
    (k : w ≤ overhead d) (r : z ≤ j*(2+u+overhead d)) :
    (n+2)*(1+w+(z+v)+1) ≤ overhead (d+1) := by
  have big := overhead_big d
  have q := Nat.mul_le_mul (show j ≤ d+2 by omega)
    (show 2+u+overhead d ≤ 4*(1+overhead d) by omega)
  have q' := Nat.le_mul_of_pos_left (1+overhead d) (show 0 < d+2 by omega)
  rw [Nat.mul_left_comm] at q
  have p : 1+w+(z+v)+1 ≤ 10*((d+2)*(1+overhead d)) := by omega
  apply poly_pay
  apply Nat.le_trans (Nat.mul_le_mul (show n+2 ≤ d+2 by omega) p)
  rw [Nat.mul_left_comm,← Nat.mul_assoc (d+2),← Nat.mul_assoc,← Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem hidden (hs : s.rank < vr n L) (len : 0 < s.k)
    (sub : ∀ t ∈ l, Reduced Tree (Tree.cut P t) (vr n L) w) (start : Nat) :
    ∃ R, load R ≤ l.length*(2+s.w+w) ∧
      (∀ t ∈ R, t.k < s.k ∧ t.rank < vr n L) ∧
      ∀ j t m, Hole j l t m → ∃ r v, ∃ h : Rate Tree (Tree.cut P t) r v,
        s.hide (start+j) h ∈ R := by
  induction l generalizing start with
  | nil =>
    refine ⟨[],by simp [load],by simp,?_⟩
    intro j t m h; cases h
  | cons x l ih =>
    obtain ⟨r,v,p,e,h⟩ := sub x List.mem_cons_self
    obtain ⟨R,k,g,u⟩ := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m)) (start+1)
    refine ⟨s.hide start h::R,?_,?_,?_⟩
    · rw [load,List.length_cons,Nat.succ_mul]
      change 1+(1+s.w+v)+_ ≤ _
      omega
    · intro t m
      rcases List.mem_cons.mp m with rfl|m
      · refine ⟨Nat.sub_lt len (by decide),?_⟩
        exact pow_close (xs := next (col (n+1) L)::cols n L) (by rw [List.length_cons,cols_len]; omega)
          (add_lt s.good.nf h.nf (vr_nf n L) hs p (.op _))
      exact g _ m
    · intro j t m hole
      cases hole with
      | here => exact ⟨_,_,h,List.mem_cons_self⟩
      | @later i _ _ _ _ q =>
        obtain ⟨a,b,h',m'⟩ := u _ _ _ q
        rw [show start+(i+1) = start+1+i by omega]
        exact ⟨a,b,h',List.mem_cons_of_mem _ m'⟩

theorem hidden_all (hs : s.rank < vr n L) (len : l.length = s.k)
    (sub : ∀ t ∈ l, Reduced Tree (Tree.cut P t) (vr n L) w) :
    ∃ R, load R ≤ l.length*(2+s.w+w) ∧
      (∀ t ∈ R, t.k < s.k ∧ t.rank < vr n L) ∧
      ∀ j t m, Hole j l t m → ∃ r v, ∃ h : Rate Tree (Tree.cut P t) r v,
        s.hide j h ∈ R := by
  cases l with
  | nil =>
    refine ⟨[],by simp [load],by simp,?_⟩
    intro j t m h; cases h
  | cons x l =>
    simpa only [Nat.zero_add] using hidden hs (by rw [← len]; simp) sub 0

theorem scheme_residual (cap : MaxK (n+1) L) (b : Builds P L) (px : P x)
    (rec : ∀ t, P t → sz t < sz x →
      Reduced Tree (Tree.cut P t) (vr n L) (overhead (vw n L+sz t))) :
    ∃ R, MaxK (n+1) R ∧ Builds (Tree.cut P x) R ∧ vr n R < vr n L ∧
      vw n R ≤ overhead (vw n L+sz x) := by
  obtain ⟨s,m,d,l,sd,pl,ex⟩ := b _ px
  obtain ⟨M,p⟩ : ∃ M, L.Perm (s::M) := by
    obtain ⟨aa,bb,rfl⟩ := List.append_of_mem m
    exact ⟨aa++bb,List.perm_middle⟩
  have h := s.cost ex
  have len := s.arity ex
  have K := cap _ m
  let D := vw n L + sz x - 1
  have big := vw_low n L
  rw [load_perm p,load] at big
  have u : D+1 = vw n L+sz x := by unfold D; omega
  obtain ⟨a,w,lt,c,g⟩ := s.good.cut sd
  have le := Nat.le_trans c (overhead_mono (show s.w+s.X.cost d ≤ D by omega))
  have sub (t) (e : t ∈ l) : Reduced Tree (Tree.cut P t) (vr n L) (overhead D) := by
    have less := child_size s ex e
    obtain ⟨r,v,t',q,y⟩ := rec _ (pl _ e) less
    exact ⟨_,_,t',Nat.le_trans q (overhead_mono (by omega)),y⟩
  obtain ⟨R,cost,lo,cover⟩ := hidden_all (rank_lt cap m) len sub
  refine ⟨s.restrict g :: (R++M),?_,?_,vr_lt cap p rfl lt lo,?_⟩
  · intro t e
    rcases List.mem_cons.mp e with rfl|e
    · exact K
    rcases List.mem_append.mp e with e|e
    · exact Nat.le_trans (Nat.le_of_lt (lo _ e).1) K
    exact cap _ (p.symm.subset (List.mem_cons_of_mem _ e))
  · rintro y ⟨py,bad⟩
    obtain ⟨f,mf,data,ys,good,ok,z⟩ := b _ py
    have ok' : All (Tree.cut P x) ys :=
      fun t mt => ⟨ok _ mt,fun e => bad (Emb.trans e (f.down z _ mt))⟩
    rcases List.mem_cons.mp (p.subset mf) with rfl|m'
    · by_cases e : f.X.rel d data
      · obtain ⟨j,t,y',a',r',q,q',miss⟩ := gap (len.trans (f.arity z).symm)
          (fun u => bad (f.root ex z e u))
        obtain ⟨_,_,h',v⟩ := cover _ _ _ q
        refine ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ v),(data,y'),r',?_,?_,?_⟩
        · exact ⟨good,ok _ q'.info.1,miss⟩
        · exact fun _ m => ok' _ (q'.info.2.2.2 _ m)
        · exact ⟨_,z,q'⟩
      · exact ⟨_,List.mem_cons_self,data,ys,⟨good,e⟩,ok',z⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ m'),_,_,good,ok',z⟩
  · apply Nat.le_trans (vw_bound _ _)
    rw [← u,load,load_add]
    exact slot_pay (by omega) (by omega) (by omega) le cost

theorem scheme (cap : MaxK (n+1) L) (b : Builds P L) : Rate Tree P (vr n L) (vw n L) := by
  suffices ∀ r, r = vr n L → Rate Tree P r (vw n L) from this _ rfl
  intro r
  induction r using wf.induction generalizing L P with
  | h r ih =>
    rintro rfl
    refine rate_iff.mpr ⟨vr_ok _ _,?_⟩
    intro t
    induction t using (measure sz).wf.induction with
    | h t recs =>
      intro pt
      obtain ⟨R,h,k,l,w⟩ := scheme_residual cap b pt (fun x q p => recs x p q)
      exact ⟨_,_,l,w,ih _ l h k rfl⟩

end Phi

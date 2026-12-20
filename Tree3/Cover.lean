import Tree3.Geometry

namespace Tree3.Grid

/-- Bill a n l p witnesses a cover for the points of l above threshold a.
The potential p accounts for those points only. Overlaps are allowed. -/
inductive Bill (a : Pt) (n : Nat) (l : List Pt) : Nat → Prop where
  | coarse (rs : List Ray) (es : List Pt)
      (hc : ∀ y ∈ l, Dom a y → onRay rs y ∨ y ∈ es) :
      Bill a n l (rough rs.length n es.length)
  | precise (f : Axis) (b : Pt) (es : List Pt) (ab : Dom a b)
      (hb : b f = a f) (hm : vol b - vol a < n)
      (hc : ∀ y ∈ l, Dom a y → face f b y ∨ y ∈ es) :
      Bill a n l (fine (vol b - vol a) n es.length)

variable {a x : Pt} {l : List Pt} {n P : Nat}

theorem Bill.pack (h : Bill a n l P) (hn : 0 < n) :
    ∃ (rs : List Ray) (es : List Pt), Lower rs.length n es.length P ∧
      ∀ y ∈ l, Dom a y → onRay rs y ∨ y ∈ es := by
  cases h with
  | coarse rs es hc => exact ⟨rs,es,rough_lower hn,hc⟩
  | precise f b es ab _ hm hc =>
    refine ⟨faceRays a b f,es,?_,fun y hy ha => (hc y hy ha).imp_left (face_hits ha)⟩
    rw [faceRays,List.length_map,cut_length ab]
    exact fine_lower hm

private theorem erase_one {α : Type} {l : List α} {x : α} (h : x ∈ l) :
    ∃ l' : List α, l.length = l'.length+1 ∧ ∀ y ∈ l, y = x ∨ y ∈ l' := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h
  refine ⟨s++t,by simp [Nat.add_assoc],?_⟩
  intro y hy
  simp only [List.mem_append,List.mem_cons] at *
  exact hy.elim (fun h => .inr (.inl h)) (fun h => h.imp_right Or.inr)

private theorem spend {x : Pt} {l es : List Pt} {B : Pt → Prop}
    (hc : ∀ y ∈ x::l, Dom a y → B y ∨ y ∈ es)
    (hf : ∀ y ∈ l, ¬ Dom x y) (he : x ∈ es) :
    ∃ es' : List Pt, es.length = es'.length+1 ∧ ∀ y ∈ l, Dom a y → B y ∨ y ∈ es' := by
  obtain ⟨t,ht,sub⟩ := erase_one he
  refine ⟨t,ht,?_⟩
  intro y hy ha
  apply (hc y (List.mem_cons_of_mem x hy) ha).imp_right
  intro e
  rcases sub y e with rfl|mem
  · exact False.elim (hf y hy (.refl y))
  · exact mem

theorem Bill.outside (h : Bill a n (x::l) P) (ha : Dom a x) (hx : vol x ≤ vol a+n)
    (hf : ∀ y ∈ l, ¬ Dom x y) : ∃ P', Bill a (n+1) l P' ∧ P' ≤ P := by
  cases h with
  | coarse rs es hc =>
    rcases hc x (by simp) ha with ⟨r,hr,hitx⟩|he
    · obtain ⟨rs',len,sub⟩ := erase_one hr
      refine ⟨_,.coarse rs' (es++(List.range n).map (fill a r)) ?_,?_⟩
      · intro y hy hb
        rcases hc y (List.mem_cons_of_mem x hy) hb with ⟨s,hs,hity⟩|ey
        · rcases sub s hs with rfl|hs'
          · exact .inr (List.mem_append_right _ (ray_remainder ha hx hitx hb hity (hf y hy)))
          · exact .inl ⟨_,hs',hity⟩
        · exact .inr (List.mem_append_left _ ey)
      · rw [rough,rough,List.length_append,List.length_map,List.length_range,len,
          Nat.pow_succ,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (by omega)
    · obtain ⟨t,ht,sub⟩ := spend hc hf he
      exact ⟨_,.coarse rs t sub,by unfold rough; rw [ht,show n+1+t.length = n+(t.length+1) by omega]; exact Nat.le_refl _⟩
  | precise f b es ab hb hm hc =>
    rcases hc x (by simp) ha with hfx|he
    · let b' := meet b x
      let q := vol b - vol b'
      have he := meet_lt hfx.2
      have ab' : Dom a b' := dom_meet ab ha
      have hb' : b' f = a f := by simp [b',meet,hfx.1,hb]
      have hvol := ab.vol_le
      have hvol' := ab'.vol_le
      change vol b' < vol b at he
      refine ⟨_,.precise f b' (es ++ (newRays b x).map (fun r => fill b r 0))
        ab' hb' (by omega) ?_,?_⟩
      · intro y hy hay
        rcases hc y (List.mem_cons_of_mem x hy) hay with hfy|ey
        · by_cases hby : Dom b' y
          · exact .inr (List.mem_append_right _ (face_remainder hfx hfy hby (hf y hy)))
          · exact .inl ⟨hfy.1.trans (hb.trans hb'.symm),hby⟩
        · exact .inr (List.mem_append_left _ ey)
      · apply fine_step (q := q) (by unfold q; omega) hm (by unfold q; omega)
        rw [List.length_append,List.length_map,newRays_length]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by unfold q b'; omega)) _
    · obtain ⟨t,ht,sub⟩ := spend hc hf he
      refine ⟨_,.precise f b t ab hb (by omega) sub,?_⟩
      unfold fine
      rw [ht,show n+1-(vol b-vol a)+t.length = n-(vol b-vol a)+(t.length+1) by omega]
      exact Nat.le_refl _

theorem Bill.inside (h : Bill a n (x::l) P) (hn : 0 < n) (ha : ¬ Dom a x)
    (hx : vol x ≤ vol a+n) (hf : ∀ y ∈ l, ¬ Dom x y) :
    let q := vol a - vol (meet a x)
    ∃ P', Bill (meet a x) (n+q+1) l P' ∧ P' ≤ iter q P := by
  let q := vol a - vol (meet a x)
  have hlt := meet_lt ha
  have hq : 0 < q := by unfold q; omega
  obtain ⟨rs,es,lo,hc⟩ := h.pack hn
  by_cases small : q = 1 ∧ rs.length = 0
  · obtain ⟨hq1,hr⟩ := small
    obtain ⟨f,hf',face'⟩ := single_face (a := a) (x := x) hq1
    have hv : vol x - vol (meet a x) ≤ n+1 := by unfold q at hq1; omega
    refine ⟨_,.precise f x es (meet_right _ _) hf' (by omega) ?_,?_⟩
    · intro y hy hy'
      by_cases old : Dom a y
      · rcases hc y (List.mem_cons_of_mem x hy) old with ⟨r,hr',_⟩|ey
        · rw [List.eq_nil_of_length_eq_zero hr] at hr'; simp at hr'
        · exact .inr ey
      · exact .inl (face' y old hy' (hf y hy))
    · change fine _ (n+q+1) _ ≤ iter q P
      rw [hq1]
      exact single_fine hv lo.2.1
  · refine ⟨_,.coarse (rs++newRays a x) es ?_,?_⟩
    · intro y hy hy'
      by_cases old : Dom a y
      · rcases hc y (List.mem_cons_of_mem x hy) old with ⟨r,hr,hit'⟩|ey
        · exact .inl ⟨_,List.mem_append_left _ hr,hit'⟩
        · exact .inr ey
      · obtain ⟨_,hr,hit'⟩ := crossing_ray old hy' (hf y hy)
        exact .inl ⟨_,List.mem_append_right _ hr,hit'⟩
    · have len : (rs++newRays a x).length ≤ rs.length+q*(n+q) := by
        rw [List.length_append,newRays_length]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left q (by unfold q; omega)) _
      apply Nat.le_trans (Nat.mul_le_mul_right _ (exp_mono len))
      change rough (rs.length+q*(n+q)) (n+q+1) es.length ≤ iter q P
      by_cases one : q = 1
      · have hr : 0 < rs.length := by omega
        rw [one]
        exact single_rough lo hn hr
      · exact multi_rough lo (by omega)

/-- The potential bounds the final time of any finite run. -/
theorem finish {G j : Nat} (run : Run (cost G) Dom j l) (h : Bill a n l P)
    (hn : 0 < n) (hj : j = G + vol a + n) :
    j+l.length+3 ≤ G+iter (vol a) P := by
  induction l generalizing a n P j with
  | nil =>
    obtain ⟨rs,es,lo,_⟩ := h.pack hn
    have := lo.2.1
    have := iter_lower (vol a) P
    simp only [List.length_nil]; omega
  | cons x l ih =>
    obtain ⟨hx,hf,k⟩ := run.uncons
    unfold cost at hx
    rw [List.length_cons]
    by_cases ha : Dom a x
    · obtain ⟨P',h',le⟩ := h.outside ha (by omega) hf
      have b := ih k h' (by omega) (by omega)
      have := iter_mono (vol a) le
      omega
    · obtain ⟨P',h',le⟩ := h.inside hn ha (by omega) hf
      have := meet_lt ha
      have b := ih k h' (by omega) (by omega)
      have z := iter_mono (vol (meet a x)) le
      rw [← iter_add,Nat.add_sub_of_le (Nat.le_of_lt this)] at z
      omega

end Tree3.Grid

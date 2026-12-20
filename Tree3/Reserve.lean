import Tree3.Combine
namespace Tree3.Measure
open Book RT Binary Comb

/-- The moving copies can be shortened in place, regardless of the other children. -/
def Room (i : Nat) (l f s : List RT) :=
  ∀ (c : Color) (p q y z : List RT), Matches (Fits i) y z →
    Fits i (node c (p++l++(q++f++y))) (node c (p++q++s++z))

variable {p l f a b : List RT} {v : Vec} {i : Nat}

theorem Matches.fitted (h : Tree3.Matches Emb a b) : Tree3.Matches (Fits i) a b := by
  obtain ⟨g,hg,e⟩ := h; exact ⟨g,hg,fun j => .of_emb (e j)⟩

theorem room_empty (e : Tree3.Matches Emb f l) : Room i [] f l := by
  intro c p q y z he
  simp only [List.append_nil,List.append_assoc]
  have r (w) : Tree3.Matches (Fits i) w w := .refl (fun _ => .of_emb (.refl _)) _
  exact Fits.root ((r p).append ((r q).append ((Matches.fitted e).append he)))

def Dim.put (t : RT) (d : Dim) : Dim :=
  if sz t = 2 then ⟨d.x+1,d.y,d.z⟩ else ⟨d.x,d.y+1,d.z⟩

theorem Dim.put_n (t : RT) (d) : (Dim.put t d).n = d.n + 1 := by
  unfold Dim.put; split <;> simp [Dim.n] <;> omega

theorem Vec.unput {t : RT} {d : Dim} (h : v.dim = d.put t) :
    ∃ j w, v = Vec.put t j w ∧ w.dim = d := by
  cases v with
  | mk x y z =>
    by_cases eq : sz t = 2
    · cases x with
      | nil => simp [Vec.dim,Dim.put,eq] at h
      | cons j x =>
        refine ⟨j,⟨x,y,z⟩,by simp [Vec.put,eq],?_⟩
        cases d; simp [Vec.dim,Dim.put,eq] at h ⊢; exact h
    · cases y with
      | nil => simp [Vec.dim,Dim.put,eq] at h
      | cons j y =>
        refine ⟨j,⟨x,y,z⟩,by simp [Vec.put,eq],?_⟩
        cases d; simp [Vec.dim,Dim.put,eq] at h ⊢; exact h

theorem room_add {t : RT} {k j : Nat} (h : Room i l b p)
    (e : Tree3.Matches Emb a (List.replicate k t)) (le : i+a.length ≤ k) :
    Room i (List.replicate j t ++ l) (a++b) (List.replicate k t ++ p) := by
  intro c u q y z he
  have first : Tree3.Matches Emb (List.replicate i t ++ a) (List.replicate k t) := by
    have all (x) (hx : x ∈ List.replicate i t ++ a) : Emb x t := by
      rcases List.mem_append.mp hx with hx|hx
      · rw [(List.mem_replicate.mp hx).2]; exact .refl _
      · obtain ⟨m,rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨g,_,sub⟩ := e
        have k := sub m
        rw [List.get_eq_getElem (l := List.replicate _ _),List.getElem_replicate] at k
        exact k
    have len : (List.replicate i t ++ a).length ≤ (List.replicate k t).length := by simpa using le
    refine ⟨fun j => j.castLE len,fun _ _ eq => Fin.ext (by simpa using congrArg Fin.val eq),?_⟩
    intro j
    rw [List.get_eq_getElem (l := List.replicate _ _),List.getElem_replicate]
    exact all _ (List.get_mem _ _)
  have step := Fits.repeat_middle i j c t u (l++(q++(a++b)++y))
  have mid := h c (u++List.replicate i t) (q++a) y z he
  have fin : Tree3.Matches Emb (u++List.replicate i t++(q++a)++p++z)
      (u++q++(List.replicate k t++p)++z) := by
    have pm := (List.perm_append_comm (l₁ := List.replicate i t) (l₂ := q)).append_right a
    rw [List.append_assoc,List.append_assoc] at pm
    have start := (perm_matches pm).whole ((Tree3.Matches.refl Emb.refl q).append first)
    have end' := ((Tree3.Matches.refl Emb.refl u).append start).append
      (Tree3.Matches.refl Emb.refl (p++z))
    simp only [List.append_assoc] at end' ⊢; exact end'
  simp only [List.append_assoc] at step mid fin ⊢
  exact step.trans (mid.trans (Fits.of_emb (root_emb fin)))

theorem fits_perm {l m f g : List RT} (h : Room i l f m) (pm : f.Perm g) :
    Room i l g m := by
  intro c p q y z e
  exact (Fits.of_emb (perm_emb _ ((((pm.symm.append_left q).append_right y)).append_left _))).trans
    (h c p q y z e)

theorem group_plan {w : Word} (h : Groups p l w) (sub : p ⊆ pool 2)
    (hi : 10^16 ≤ i) {n : Nat} (cnt : n ≤ bigCount i w)
    (req : Tree3.Matches Emb f l) (small : f.length < 100) :
    ∃ d : Dim, d.n = n ∧ ∀ v : Vec, v.dim = d →
      ∃ m, Moving p v m ∧ Room i m f l ∧ (n = 0 ∧ m = [] ∨ 100 ≤ m.length) := by
  induction h generalizing f n with
  | nil =>
    have en : n = 0 := Nat.eq_zero_of_le_zero cnt
    refine ⟨0,en.symm,?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨[],.nil,room_empty req,.inl ⟨en,rfl⟩⟩
  | @cons t p k l w h ih =>
    obtain ⟨a,b,pm,ea,eb⟩ := req.divide
    have len := pm.length_eq
    rw [List.length_append] at len
    have hs : p ⊆ pool 2 := fun _ hx => sub (List.mem_cons_of_mem _ hx)
    rw [count_cell] at cnt
    by_cases short : n ≤ bigCount i w
    · obtain ⟨d,ed,make⟩ := ih hs short eb (by omega)
      refine ⟨d,ed,?_⟩
      intro v ev
      obtain ⟨m,mov,room,alt⟩ := make v ev
      have free : Room i m (a++b) (List.replicate k t ++ l) := by
        intro c u q y z e
        have mid := room c u (q++a) y z e
        have fin := ((Tree3.Matches.refl Emb.refl (u++q)).append ea).append
          (Tree3.Matches.refl Emb.refl (l++z))
        simp only [List.append_assoc] at mid fin ⊢
        exact mid.trans (Fits.of_emb (root_emb fin))
      exact ⟨_,.skip mov,fits_perm free pm.symm,alt⟩
    · have big : 100*i ≤ k := by split at cnt <;> omega
      obtain ⟨d,ed,make⟩ := ih hs (n := n-1) (by split at cnt <;> omega) eb (by omega)
      refine ⟨d.put t,by rw [Dim.put_n]; omega,?_⟩
      intro v ev
      obtain ⟨j,v,rfl,ew⟩ := Vec.unput ev
      obtain ⟨m,mov,room,_⟩ := make v ew
      exact ⟨_,.use j (pool_small _ (sub List.mem_cons_self)) mov,
        fits_perm (room_add room ea (by omega)) pm.symm,.inr
          (by rw [List.length_append,List.length_replicate]; omega)⟩

end Tree3.Measure

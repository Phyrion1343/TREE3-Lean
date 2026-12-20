import Tree3.Values
namespace Tree3
open Binary Comb RT Book

variable {l m f g a b : List RT} {r : RT → RT → Prop}

theorem Matches.len (e : Matches r a b) : a.length ≤ b.length := by
  obtain ⟨f,inj,_⟩ := e; exact slot_length f inj

theorem Matches.append (h : Matches r l m) (k : Matches r a b) : Matches r (l++a) (m++b) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := k
  let w (i : Fin (l++a).length) : Fin (m++b).length :=
    if hi : i.val < l.length then ⟨(u ⟨i.val,hi⟩).val,by simp; omega⟩
    else ⟨m.length + (v ⟨i.val-l.length,by have := i.isLt; simp at this; omega⟩).val,by simp⟩
  refine ⟨w,?_,?_⟩
  · intro i j eq
    have he := congrArg Fin.val eq
    simp only [w] at he
    split at he <;> split at he <;> dsimp only at he
    · have h1 := congrArg Fin.val (hu (Fin.ext he)); exact Fin.ext h1
    · omega
    · omega
    · have hv' := congrArg Fin.val (hv (Fin.ext (Nat.add_left_cancel he)))
      simp at hv'; exact Fin.ext (by omega)
  · intro i
    simp only [w,List.get_eq_getElem]
    split <;> dsimp only
    next hi =>
      rw [List.getElem_append_left hi,List.getElem_append_left (by omega)]
      exact eu _
    next hi =>
      have lt := i.isLt; simp at lt
      rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
      simpa using ev ⟨i.val-l.length,by omega⟩

private def Chooses (f l : List RT) (p : Fin l.length → Prop) :=
  ∃ g : Fin f.length → Fin l.length, Function.Injective g ∧
    ∀ i, p (g i) ∧ Emb (f.get i) (l.get (g i))

private theorem choose_cons {p : Fin l.length → Prop} {x : RT}
    (j : Fin l.length) (hj : p j) (e : Emb x (l.get j))
    (h : Chooses f l (fun i => p i ∧ i ≠ j)) : Chooses (x::f) l p := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨Fin.cases j g,?_,?_⟩
  · intro i k
    induction i using Fin.cases with
    | zero =>
      induction k using Fin.cases with
      | zero => exact fun _ => rfl
      | succ k => exact fun he => False.elim ((h k).1.2 he.symm)
    | succ i =>
      induction k using Fin.cases with
      | zero => exact fun he => False.elim ((h i).1.2 he)
      | succ k => exact fun he => congrArg Fin.succ (hg he)
  · intro i
    induction i using Fin.cases with
    | zero => exact ⟨hj,e⟩
    | succ i => exact ⟨(h i).1.1,(h i).2⟩

private theorem partition_slots {p q : Fin l.length → Prop}
    (h : Chooses f l (fun i => p i ∨ q i)) :
    ∃ a b, f.Perm (a++b) ∧ Chooses a l p ∧ Chooses b l q := by
  induction f generalizing p q with
  | nil =>
    have empty (s) : Chooses [] l s := ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    exact ⟨[],[],.refl _,empty _,empty _⟩
  | cons x f ih =>
    obtain ⟨g,hg,h⟩ := h
    have ne (i : Fin f.length) : g i.succ ≠ g 0 := fun e => Fin.succ_ne_zero i (hg e)
    rcases (h 0).1 with hp|hq
    · obtain ⟨a,b,pm,ca,cb⟩ := ih (p := fun i => p i ∧ i ≠ g 0) (q := q)
        ⟨fun i => g i.succ,fun _ _ e => Fin.succ_inj.mp (hg e),
         fun i => ⟨((h i.succ).1).imp_left (fun h => ⟨h,ne i⟩),(h i.succ).2⟩⟩
      exact ⟨x::a,b,pm.cons _,choose_cons _ hp (h 0).2 ca,cb⟩
    · obtain ⟨a,b,pm,ca,cb⟩ := ih (p := p) (q := fun i => q i ∧ i ≠ g 0)
        ⟨fun i => g i.succ,fun _ _ e => Fin.succ_inj.mp (hg e),
         fun i => ⟨((h i.succ).1).imp_right (fun h => ⟨h,ne i⟩),(h i.succ).2⟩⟩
      exact ⟨a,x::b,(pm.cons _).trans List.perm_middle.symm,ca,choose_cons _ hq (h 0).2 cb⟩

theorem Matches.divide (e : Matches Emb f (l++m)) :
    ∃ a b, f.Perm (a++b) ∧ Matches Emb a l ∧ Matches Emb b m := by
  obtain ⟨g,hg,h⟩ := e
  obtain ⟨a,b,pm,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := partition_slots (f := f) (l := l++m)
    (p := fun i => i.val < l.length) (q := fun i => l.length ≤ i.val)
    ⟨g,hg,fun i => ⟨Nat.lt_or_ge _ _,h i⟩⟩
  have bnd (i) := (eu i).1
  have low (j) : l.length ≤ (v j).val := (ev j).1
  have high (j) : (v j).val-l.length < m.length := by
    have := (v j).isLt; simp at this; have := low j; omega
  refine ⟨a,b,pm,⟨fun i => ⟨_,bnd i⟩,fun _ _ he => by have h1 := congrArg Fin.val he; exact hu (Fin.ext h1),?_⟩,
    ⟨fun j => ⟨_,high j⟩,?_,?_⟩⟩
  · intro i
    have := (eu i).2
    rw [List.get_eq_getElem (l := l++m),List.getElem_append_left (bnd i)] at this
    exact this
  · intro i j eq
    have := congrArg Fin.val eq
    simp at this; have := low i; have := low j
    exact hv (Fin.ext (by omega))
  · intro j
    have := (ev j).2
    rw [List.get_eq_getElem (l := l++m),List.getElem_append_right (low j)] at this
    exact this

theorem perm_forest (p : f.Perm (a++b)) : forestSize f = forestSize a + forestSize b := by
  have e := perm_size 0 p
  rw [sz,sz,forest_add] at e; omega

theorem Matches.whole (h : Matches Emb f g) (k : Matches Emb g m) : Matches Emb f m :=
  Matches.trans (r := Emb) (fun _ _ _ => Emb.trans) h k

theorem Matches.single {x : RT} (h : Matches Emb f [x]) :
    f = [] ∨ ∃ y, f = [y] ∧ Emb y x := by
  have le := h.len
  match f with
  | [] => exact .inl rfl
  | [y] =>
    obtain ⟨p,_,ep⟩ := h
    have e := ep 0
    rw [show p 0 = 0 from (show ∀ i : Fin 1, i = 0 by decide) _] at e
    exact .inr ⟨_,rfl,e⟩
  | _::_::_ => simp at le

end Tree3

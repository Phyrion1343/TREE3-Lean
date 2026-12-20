import Tree3.Words
namespace Tree3.Book

open RT Binary Comb Brush
variable {s : Nat} {x y : RT} {c : Color}

theorem Forks.lift {n : Nat} (h : Forks n x) (e : Emb x y) : Forks n y := by
  cases h with
  | stop => exact .stop _
  | step he rest => exact .step (he.trans e) rest

theorem Changes.lift {n : Nat} (h : Changes c n x) (e : Emb x y) : Changes c n y := by
  cases h with
  | stop he => exact .stop (he.trans e)
  | step ne he rest => exact .step ne (he.trans e) rest

private theorem direction {l : List RT} (h : l.length ≠ 1) (mem : x ∈ l) (c : Color) :
    ∃ d, Emb (branch c d x) (node c l) := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
  have i' : ∃ i : Fin l.length, i ≠ j := by
    by_cases z : j.val = 0
    · exact ⟨⟨1,by omega⟩,fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0,by omega⟩,fun e => z (congrArg Fin.val e.symm)⟩
  obtain ⟨i,ne⟩ := i'
  let f : Fin 2 → Fin l.length := fun k => if k = 0 then i else j
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  refine ⟨color (l.get i),.root f ?_ ?_⟩
  · intro a b
    rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> simp [f,ne,Ne.symm ne]
  · intro k
    rcases two k with rfl|rfl
    · change Emb (leaf (color (l.get i))) (l.get i)
      cases l.get i; exact leaf_node _ _
    · exact .refl _

private theorem strip (c : Color) (x : RT) : ∃ n t, x = wrap c n t ∧ ¬ Unary c t := by
  by_cases h : Unary c x
  · obtain ⟨t,rfl⟩ := h
    obtain ⟨k,y,eq,stop⟩ := strip c t
    exact ⟨k+1,y,congrArg (up c) eq,stop⟩
  · exact ⟨0,x,rfl,h⟩
termination_by sz x
decreasing_by subst_vars; simp [up,sz,forestSize]

private theorem forest_words {l : List RT} {n : Nat}
    (h : ∀ t ∈ l, ∃ w, TreeWord t w ∧ w.length ≤ n) :
    ∃ w, ForestWord l w ∧ w.length ≤ 1+l.length*(1+n) := by
  induction l with
  | nil => exact ⟨_,.nil,by simp⟩
  | cons x l ih =>
    obtain ⟨a,ha,ea⟩ := h x (by simp)
    obtain ⟨b,hb,eb⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    refine ⟨_,.cons ha hb,?_⟩
    rw [List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]; omega

def Available (s h : Nat) (x : RT) :=
  FewLarge s x ∧ (∀ c n, Changes c n x → n ≤ 2) ∧
  ∃ f z : Nat, (∀ n, Forks n x → n ≤ f) ∧ (∀ n, Changes (color x) n x → n ≤ z) ∧
    4*f+z ≤ h ∧ (∀ c, Unary c x → 4*f+z+1 ≤ h)

private theorem inherit (e : Emb y x) (bd : FewLarge s x)
    (ch : ∀ c n, Changes c n x → n ≤ 2) :
    FewLarge s y ∧ (∀ c n, Changes c n y → n ≤ 2) :=
  ⟨fun _ _ h => bd _ _ (h.trans e),fun c n h => ch c n (Changes.lift h e)⟩

private theorem strip_bound {k h : Nat} (av : Available s h (wrap c (k+1) x))
    (stop : ¬ Unary c x) : ∃ j, j < h ∧ Available s j x := by
  obtain ⟨bd,ch,f,z,hf,hz,_,extra⟩ := av
  have high := extra c ⟨wrap c k x,rfl⟩
  have sub := sub_wrap c (k+1) x
  obtain ⟨b,d⟩ := inherit sub bd ch
  have ff : ∀ n, Forks n x → n ≤ f := fun n hn => hf _ (Forks.lift hn sub)
  change ∀ n, Changes c n (wrap c (k+1) x) → n ≤ z at hz
  refine ⟨h-1,by omega,b,d,?_⟩
  by_cases same : c = color x
  · refine ⟨f,z,ff,fun n hn => hz n (by have e := Changes.lift hn sub; rw [← same] at e; exact e),by omega,?_⟩
    rintro d ⟨y,ey⟩
    have dc : color x = d := by rw [ey]; rfl
    rw [← dc,← same] at ey
    exact False.elim (stop ⟨_,ey⟩)
  · have e : Emb (up c x) (wrap c (k+1) x) := up_iff.mpr (sub_wrap _ _ _)
    have next (n) (hn : Changes (color x) n x) : n+1 ≤ z := hz _ (.step same e hn)
    have zero : Changes (color x) 0 x := by
      cases x; exact .stop (leaf_node _ _)
    have := next 0 zero
    exact ⟨f,z-1,ff,fun n h => by have := next n h; omega,by omega,fun _ _ => by omega⟩

private theorem child_bound {l : List RT} {h : Nat}
    (av : Available s h (node c l)) (many : l.length ≠ 1) (hy : y ∈ l) :
    ∃ j, j < h ∧ Available s j y := by
  obtain ⟨bd,ch,f,z,hf,_,le,_⟩ := av
  obtain ⟨d,e⟩ := direction many hy c
  obtain ⟨a,b⟩ := inherit ((pair_r _ _ _).trans e) bd ch
  have lift (n) (hn : Forks n y) : n+1 ≤ f := hf _ (.step e hn)
  have := lift _ (.stop _)
  exact ⟨h-1,by omega,a,b,f-1,2,fun n hn => by have := lift n hn; omega,
    b _,by omega,fun _ _ => by omega⟩

private theorem length_step (s h m : Nat) (hs : 1 ≤ s) (hm : m ≤ 471*s) :
    16 + m*(1+(1000*s)^h) ≤ (1000*s)^(h+1) := by
  let a := (1000*s)^h
  have pos : 1 ≤ a := Nat.pow_pos (by omega)
  have h1 := Nat.mul_le_mul (show m ≤ 471*s from hm) (show 1+a ≤ 2*a by omega)
  rw [show 471*s*(2*a) = 942*(s*a) by grind] at h1
  have h2 := Nat.mul_le_mul hs pos
  rw [Nat.pow_succ',Nat.mul_assoc 1000]
  change 16 + m*(1+a) ≤ 1000*(s*a)
  omega

theorem word_exists (s h : Nat) (hs : 1 ≤ s) (x : RT) (av : Available s h x) :
    ∃ w, TreeWord x w ∧ w.length ≤ (1000*s)^(h+1) := by
  induction h using Nat.strongRecOn generalizing x with
  | ind h ih =>
    cases x with
    | node c l =>
      by_cases unary : l.length = 1
      · obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp unary
        obtain ⟨k,y,rfl,stop⟩ := strip c t
        obtain ⟨j,hj,sub⟩ := strip_bound (c := c) (k := k) av stop
        obtain ⟨w,hw,ew⟩ := ih j hj y sub
        have bound := Nat.le_trans ew (Nat.pow_le_pow_right (show 0 < 1000*s by omega) hj)
        have b := length_step s h 1 hs (by omega)
        exact ⟨_,.run stop hw,by simp only [List.length_cons,List.length_append,
          show (markColor c).length = 2 from rfl]; omega⟩
      · let big := Arms.largeChildren l
        let small := l.filter (fun t => !(decide (3 ≤ sz t)))
        have eq : l.Perm (small++big) :=
          (List.filter_append_perm _ _).symm.trans List.perm_append_comm
        have heavy : ∀ t ∈ big, 3 ≤ sz t := by
          intro t ht; exact of_decide_eq_true (List.mem_filter.mp ht).2
        have smallsub : small ⊆ pool 2 := by
          intro t ht
          have := (List.mem_filter.mp ht).2
          simp at this; exact mem_pool (by omega)
        obtain ⟨m,a,pm,ga⟩ := groups_exist smallsub
        obtain ⟨w,hw,ew⟩ := forest_words (l := big) (n := (1000*s)^h) (by
          intro t ht
          have mem : t ∈ l := (List.mem_filter.mp ht).1
          obtain ⟨j,hj,sub⟩ := child_bound av unary mem
          obtain ⟨v,hv,ev⟩ := ih _ hj t sub
          exact ⟨_,hv,Nat.le_trans ev (Nat.pow_le_pow_right (by omega) hj)⟩)
        have lim : big.length ≤ 471*s := av.1 c l (.refl _)
        have b := length_step _ h _ hs lim
        refine ⟨_,.node unary (eq.trans (pm.append_right _)) ga heavy hw,?_⟩
        simp only [List.length_cons,List.length_append,ga.len,show (pool 2).length = 12 by decide,
          show (markColor c).length = 2 from rfl]
        omega

def dim (s : Nat) := (1000*s)^(200*s)

theorem word_bounded (hs : 10^16 ≤ s) (h : Bounded s x) :
    ∃ w, TreeWord x w ∧ w.length ≤ dim s := by
  obtain ⟨w,hw,le⟩ := word_exists s (200*s-1) (by omega) x
    ⟨h.degree,h.changes,27*s+18,2,h.forks,h.changes _,by omega,fun _ _ => by omega⟩
  rw [show 200*s-1+1 = 200*s by omega] at le
  exact ⟨_,hw,le⟩
end Tree3.Book

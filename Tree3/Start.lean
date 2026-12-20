import Tree3.Copy

namespace Tree3.Binary
open RT Comb

variable {a b c : Color} {x y : RT}

def Absent (c : Color) (t : RT) := ¬ Emb (leaf c) t

theorem absent_node {l : List RT} (ne : a ≠ b) (hl : All (Absent a) l) :
    Absent a (node b l) := by
  intro h
  rcases Emb.node_iff.mp h with ⟨t,ht,e⟩|⟨e,_⟩
  · exact hl t ht e
  · exact ne e

theorem absent_leaf (ne : a ≠ b) : Absent a (leaf b) := absent_node ne (by simp [All])

theorem absent_up (ne : a ≠ b) (h : Absent a x) : Absent a (up b x) :=
  absent_node ne (by simpa [All] using h)

theorem absent_pair (ne : a ≠ b) (h : Absent a x) (k : Absent a y) :
    Absent a (pair b x y) := absent_node ne (by simp [All,h,k])

theorem Pure.absent (hy : Pure b y) (ne : a ≠ b) : Absent a y := by
  obtain ⟨n,e⟩ := hy
  have h : Absent a (perfect b n) := by
    clear e
    induction n with
    | zero => exact absent_leaf ne
    | succ n ih => exact absent_pair ne ih ih
  exact fun he => h (he.trans e)

def star (b : Color) (n : Nat) := node b (List.replicate n (leaf b))

theorem star_size (b : Color) (n : Nat) : sz (star b n) = n+1 := by
  rw [star,sz]
  have aux : forestSize (List.replicate n (leaf b)) = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,forestSize,ih,show sz (leaf b) = 1 by rfl,Nat.add_comm]
  rw [aux]

theorem star_absent (ne : a ≠ b) (n : Nat) : Absent a (star b n) := by
  apply absent_node ne
  intro t ht
  have eq := (List.mem_replicate.mp ht).2
  rw [eq]; exact absent_leaf ne

theorem star_not_K {n : Nat} (hn : 3 ≤ n) (h : K b y) : ¬ Emb (star b n) y := by
  intro e
  have bound : ∀ {d l}, Fig b d (node b l) → l.length ≤ 2 := by
    intro d l fig; cases fig <;> simp
  have := bound ((K_fig h).down e)
  rw [List.length_replicate] at this; omega

private theorem size_no (h : sz y < sz x) : ¬ Emb x y := fun e => Nat.not_le_of_gt h e.size_le

private theorem cb_up (u : Color) (t : RT)
    (h : ¬ Emb (up c (leaf b)) t) (huc : u ≠ c) :
    ¬ Emb (up c (leaf b)) (up u t) := by
  intro e
  rcases Emb.node_iff.mp e with ⟨x,hx,ex⟩|⟨ec,_⟩
  · simp at hx; subst x; exact h ex
  · exact huc ec.symm

private theorem fork_up_no {tColor : Color} :
    ¬ Emb (pair b (leaf c) (leaf c)) (up b (up tColor (leaf c))) := by
  intro e
  rcases Emb.node_iff.mp e with ⟨u,hu,he⟩|⟨_,f,inj,_⟩
  · simp at hu; subst u
    exact size_no (x := pair b (leaf c) (leaf c)) (y := up tColor (leaf c)) (show 2 < 3 by decide) he
  · have := slot_length f inj; simp at this

def opening (a b c : Color) :=
  [leaf a, up c (leaf b), pair b (leaf c) (leaf c), up b (up c (leaf c)),up b (up b (leaf c))]

theorem opening_run (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Run sz Emb 1 (opening a b c) := by
  have ll : ¬ Emb (up c (leaf b)) (leaf c) := size_no (show 1 < 2 by decide)
  have cc : Absent b (up c (leaf c)) := absent_up bc (absent_leaf bc)
  have cbcc : ¬ Emb (up c (leaf b)) (up c (leaf c)) := fun h => cc ((sub_up _ _).trans h)
  have first : ∀ z ∈ [up c (leaf b),pair b (leaf c) (leaf c),up b (up c (leaf c)),up b (up b (leaf c))],
      ¬ Emb (leaf a) z := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact absent_up ac (absent_leaf ab)
    · exact absent_pair ab (absent_leaf ac) (absent_leaf ac)
    · exact absent_up ab (absent_up ac (absent_leaf ac))
    · exact absent_up ab (absent_up ab (absent_leaf ac))
  refine .cons (Nat.le_refl 1) first (.cons (Nat.le_refl 2) ?_
    (.cons (Nat.le_refl 3) ?_ (.cons (show 3 ≤ 4 by decide) ?_ (.cons
      (show 3 ≤ 5 by decide) (by simp) .nil))))
  · intro z hz; simp at hz
    rcases hz with rfl|rfl|rfl
    · intro e
      rcases Emb.node_iff.mp e with ⟨t,ht,he⟩|⟨eq,_⟩
      · simp at ht; subst t; exact ll he
      · exact bc eq.symm
    · exact cb_up b _ cbcc bc
    · exact cb_up b _ (cb_up b _ ll bc) bc
  · intro z hz; simp at hz
    rcases hz with rfl|rfl <;> exact fork_up_no
  · intro z hz; simp at hz; subst z
    intro e
    have e' : Emb (up c (leaf c)) (up b (leaf c)) := up_iff.mp e
    exact cb_up (b := c) b (leaf c) (size_no (show 1 < 2 by decide)) bc e'

private theorem opening_free (ac : a ≠ c) (bc : b ≠ c) :
    ∀ z ∈ opening a b c, ¬ Pure c z := by
  intro z hz hp
  simp [opening] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact hp.absent ac (.refl _)
  · exact hp.absent bc (sub_up _ _)
  · exact hp.absent bc (leaf_node _ _)
  · exact hp.absent bc (leaf_node _ _)
  · exact hp.absent bc (leaf_node _ _)

theorem start (c : Color) :
    ∃ v, Run sz Emb 1 v ∧ (∀ t ∈ v, ¬ Pure c t) ∧ tower 6 ≤ 1+v.length := by
  obtain ⟨a,b,ab,ac,bc⟩ := (show ∀ c : Color, ∃ a b : Color, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) c
  let stars := [star b 5,star b 4,star b 3]
  have sr : Run sz Emb 6 stars := by
    refine .cons (by rw [star_size]; decide) ?_ (.cons (by rw [star_size]; decide) ?_
      (.cons (by rw [star_size]; decide) (by simp) .nil))
    · intro y hy; simp at hy
      rcases hy with rfl|rfl <;> exact size_no (by rw [star_size,star_size]; decide)
    · intro y hy; simp at hy; subst y
      exact size_no (by rw [star_size,star_size]; decide)
  obtain ⟨l,hl,kt,eq⟩ := two_lower b (show 5 ≤ 9 by decide)
  have late : Run sz Emb 6 (stars++l) := by
    apply sr.append hl
    intro x hx y hy
    simp [stars] at hx
    rcases hx with rfl|rfl|rfl <;> exact star_not_K (by decide) (.inl (kt _ hy))
  have any (t : RT) (ht : t ∈ stars++l) :
      Absent a t ∧ Absent c t ∧ Emb (leaf b) t := by
    rcases List.mem_append.mp ht with ht|ht
    · simp [stars] at ht
      rcases ht with rfl|rfl|rfl <;> exact
        ⟨star_absent ab _,star_absent (Ne.symm bc) _,leaf_node _ _⟩
    · have hp := of_world (K_world (c := b) (.inl (kt _ ht)))
      obtain ⟨p,rfl⟩ := kt _ ht
      exact ⟨hp.absent ab,hp.absent (Ne.symm bc),
        (leaf_node _ _).trans (sub_wrap b (p 0) (fork b (one b (p 1,p 2))))⟩
  have join := (opening_run ab ac bc).append (t := stars++l) late (by
    intro x hx y hy e
    obtain ⟨na,nc,_⟩ := any _ hy
    simp [opening] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact na e
    · exact nc ((leaf_node _ _).trans e)
    · exact nc ((pair_l _ _ _).trans e)
    · exact nc ((sub_up _ _).trans ((sub_up _ _).trans e))
    · exact nc ((sub_up _ _).trans ((sub_up _ _).trans e)))
  refine ⟨_,join,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact opening_free ac bc _ hz
    · exact fun hp => hp.absent bc (any _ hz).2.2
  · rw [List.length_append,List.length_append,show (opening a b c).length = 5 by rfl,
        show stars.length = 3 by rfl]
    rw [show 9-3 = 6 by decide] at eq
    omega
end Tree3.Binary

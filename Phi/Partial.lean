import Phi.Growth
namespace Phi
open T Classical Tree3

variable {a b c p : T} {xs ys : List T}

noncomputable def sums (p : T) : List T → List T
  | [] => []
  | x::l => (p ⊞ x) :: sums (p ⊞ x) l

noncomputable def slots (xs : List T) := Z :: Z :: sums Z xs

theorem sums_len (p xs) : (sums p xs).length = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x l ih => simp [sums,ih]

theorem slots_len (xs) : (slots xs).length = xs.length+2 := by
  simp [slots,sums_len]

theorem sums_good (hp : NF p) (g : Normal xs)
    (hb : NF b) (pa : Atom b) (lt : p < b) (k : Bdd xs b) :
    Normal (sums p xs) ∧ Bdd (sums p xs) b ∧
    ∀ t ∈ sums p xs, p ≤ t ∧ wt t ≤ wt p + xs.length + wts xs := by
  induction xs generalizing p with
  | nil => simp [sums,Normal,Bdd]
  | cons x l ih =>
    obtain ⟨hx,gl⟩ := normCONS.mp g
    have h := hp.add hx
    have le := le_add hp hx
    have lt' := add_lt hp hx hb lt (k _ List.mem_cons_self) pa
    obtain ⟨u,v,w⟩ := ih h gl lt' (fun _ m => k _ (List.mem_cons_of_mem _ m))
    rw [sums]
    refine ⟨normCONS.mpr ⟨h,u⟩,by simp [Bdd,lt']; exact v,?_⟩
    intro t m
    rw [List.length_cons,wts]
    have := wt_add hp hx
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨le,by omega⟩
    · exact ⟨trans le (w _ m).1,by have := (w _ m).2; omega⟩

theorem slot_good (r : Regular xs) (g : Normal xs) (m : a ∈ slots xs) :
    NF a ∧ a < op xs ∧ wt a < wt (op xs) := by
  have n := List.length_pos_iff.mpr (reg_ne r)
  have s := wts_len xs
  have z : Z < op xs := Z_lt (.op _)
  rw [wt_op]
  simp only [slots,List.mem_cons] at m
  rcases m with rfl|rfl|m
  · exact ⟨.zero,z,by rw [wt_Z]; omega⟩
  · exact ⟨.zero,z,by rw [wt_Z]; omega⟩
  cases xs with
  | nil => exact False.elim r
  | cons x l =>
    obtain ⟨hx,gl⟩ := normCONS.mp g
    rw [sums,hx.Zadd] at m
    obtain ⟨u,v,w⟩ := sums_good hx gl (.term r g) (.op _)
      (op_lt List.mem_cons_self) (fun _ k => op_lt (List.mem_cons_of_mem _ k))
    rw [List.length_cons,wts]
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨hx,op_lt List.mem_cons_self,by omega⟩
    · exact ⟨u _ m,v _ m,by have := (w _ m).2; omega⟩

theorem sums_cofinal (hp : NF p) (g : Normal xs) (m : a ∈ xs) :
    ∃ t ∈ sums p xs, a ≤ t := by
  induction xs generalizing p with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨hx,gl⟩ := normCONS.mp g
    rw [sums]
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,le_add' hp hx⟩
    obtain ⟨t,ht,v⟩ := ih (hp.add hx) gl m
    exact ⟨_,List.mem_cons_of_mem _ ht,v⟩

noncomputable def above (b a : T) : Nat := if b < a then 1 else 0
noncomputable def count (b : T) (xs : List T) := (xs.map (above b)).sum

theorem count_cons (b x xs) : count b (x :: xs) = above b x + count b xs := rfl
theorem count_le (b xs) : count b xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [count_cons,above,List.length_cons]; split <;> omega

theorem count_eq (hp : NF p) (g : Normal xs) (h : b < p) :
    count b (sums p xs) = xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,gl⟩ := normCONS.mp g
    have u := lt_le h (le_add hp hx)
    rw [sums,count_cons,above,if_pos u,ih (hp.add hx) gl u,List.length_cons,Nat.add_comm]

theorem count_lex (hp : NF p) (g : Normal xs) (k : Normal ys)
    (len : xs.length = ys.length) (l : List.Lex Below xs ys) :
    ∃ b, count b (sums p xs) < count b (sums p ys) := by
  induction l generalizing p with
  | nil => simp at len
  | @rel x xs y ys lt =>
    obtain ⟨hx,_⟩ := normCONS.mp g
    obtain ⟨hy,gy⟩ := normCONS.mp k
    have e := add_left_lt hp hx hy lt
    refine ⟨p ⊞ x,?_⟩
    rw [sums,sums,count_cons,count_cons,count_eq (hp.add hy) gy e,above,if_neg (irrefl _),above,if_pos e]
    have u := count_le (p ⊞ x) (sums (p ⊞ x) xs)
    rw [sums_len] at u
    simp only [List.length_cons] at len
    omega
  | @cons x xs ys _ ih =>
    obtain ⟨hx,gx⟩ := normCONS.mp g
    obtain ⟨b,u⟩ := ih (hp.add hx) gx (normCONS.mp k).2 (by simpa using len)
    exact ⟨b,by rw [sums,sums,count_cons,count_cons]; exact Nat.add_lt_add_left u _⟩

theorem pick_le (h : Matches (· ≤ ·) xs ys) (m : a ∈ xs) :
    ∃ y ∈ ys, a ≤ y := by
  obtain ⟨f,_,r⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨_,List.get_mem _ _,r i⟩

theorem slots_le (gx : Normal xs) (ry : Regular ys) (gy : Normal ys)
    (m : Matches (· ≤ ·) (slots xs) (slots ys)) : op xs ≤ op ys := by
  have d : Bdd xs (op ys) := by
    intro t ht
    obtain ⟨v,hv,l⟩ := sums_cofinal NF.zero gx ht
    obtain ⟨w,hw,k⟩ := pick_le m (List.mem_cons_of_mem Z (List.mem_cons_of_mem Z hv))
    exact le_lt (trans l k) (slot_good ry gy hw).2.1
  obtain ⟨f,hf,e⟩ := m
  have u := slot_length f hf
  rw [slots_len,slots_len] at u
  rcases Nat.lt_or_eq_of_le (show xs.length ≤ ys.length by omega) with lt|len
  · exact .inl (Below.root d (.inr ⟨rfl,.inl lt⟩))
  rcases lex_tri xs ys (fun a _ b _ => tri a b) with l|rfl|l
  · exact .inl (op_less ⟨len,l⟩ d)
  · exact refl _
  obtain ⟨b,lt⟩ := count_lex .zero gy gx len.symm l
  have k : count b (slots xs) ≤ count b (slots ys) := by
    refine slot_sum f hf ?_
    intro i
    unfold above
    split
    next h => rw [if_pos (lt_le h (e i))]; exact Nat.le_refl _
    exact Nat.zero_le _
  simp only [slots,count_cons] at k
  omega

end Phi

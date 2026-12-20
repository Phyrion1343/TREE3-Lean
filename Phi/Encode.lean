import Phi.Partial
import FGHBlocks
import FGHSeed
namespace Phi
open T Classical Tree3 RT Comb Binary Position

variable {a b c : T} {xs ys : List T} {i j : Nat}

def terminal : Nat → RT
  | 0 => leaf 1
  | j+1 => up 1 (line 0 j)

theorem terminal_size (i) : sz (terminal i) = i+1 := by
  cases i with
  | zero => rfl
  | succ i => simp [terminal,up,sz,forestSize,size_line]; omega

inductive Branch : T → List T → Prop where
  | sum {a b : T} (h : NF (plus a b)) (left : NF a) (pa : Atom a) (right : NF b) :
      Branch (plus a b) [a,b]
  | large {xs : List T} (r : Regular xs) (g : Normal xs) : Branch (op xs) (slots xs)

theorem shapes (h : NF a) : a = Z ∨ (∃ i, a = S i) ∨ ∃ xs, Branch a xs := by
  cases h with
  | zero => exact .inl rfl
  | high i => exact .inr (.inl ⟨i,rfl⟩)
  | term r g => exact .inr (.inr ⟨_,.large r g⟩)
  | sum ha p hb ne lo => exact .inr (.inr ⟨_,.sum (.sum ha p hb ne lo) ha p hb⟩)

theorem Branch.good (h : Branch a xs) (m : b ∈ xs) : NF b ∧ b < a ∧ wt b < wt a := by
  cases h with
  | large r g => exact slot_good r g m
  | sum h ha p hb =>
    simp at m
    rw [wt_plus]
    rcases m with rfl|rfl
    · exact ⟨ha,plusL _ _,by omega⟩
    · exact ⟨hb,plusR _ _,by omega⟩

theorem slot_long (r : Regular xs) : 3 ≤ (slots xs).length := by
  rw [slots_len]; have := List.length_pos_iff.mpr (reg_ne r); omega

theorem Branch.len (h : Branch a xs) : 2 ≤ xs.length ∧ xs.length ≤ wt a+2 := by
  cases h with
  | large r g =>
    have := slot_long r
    rw [wt_op,slots_len]; rw [slots_len] at this; omega
  | sum => simp

noncomputable def kidsOf : T → List T
  | .mk 1 [x,y] => [x,y]
  | .mk 2 l => slots l
  | _ => []

noncomputable def encStep (a : T) (recall : ∀ b, Below b a → RT) : RT :=
  if 3 ≤ a.tag then terminal (a.tag-3)
  else node 0 ((kidsOf a).map (fun t => if h : t < a then recall t h else leaf 0))

noncomputable def C : T → RT := wf.fix (C := fun _ => RT) encStep
theorem C_Z : C Z = leaf 0 := by rw [C,WellFounded.fix_eq]; rfl
theorem C_S (i) : C (S i) = terminal i := by
  rw [C,WellFounded.fix_eq,encStep,if_pos (show 3 ≤ (S i).tag by change 3 ≤ 3+i; omega)]
  simp [S,tag]

theorem Branch.enc (h : Branch a xs) : C a = node 0 (xs.map C) := by
  have t : ¬ 3 ≤ a.tag := by cases h <;> simp [plus,op,tag]
  have e : kidsOf a = xs := by cases h <;> rfl
  rw [C,WellFounded.fix_eq,encStep,if_neg t,e]
  apply congrArg (node 0)
  apply List.map_congr_left
  intro b m
  rw [dif_pos (h.good m).2.1]

theorem paired {d : T} (m : Matches (· ≤ ·) [a,b] [c,d]) :
    (a ≤ c ∧ b ≤ d) ∨ (a ≤ d ∧ b ≤ c) := by
  obtain ⟨f,hf,t⟩ := m
  have a := t 0
  have b := t 1
  have z : f 0 ≠ f 1 := fun e => (by decide : (0:Fin 2) ≠ 1) (hf e)
  have l (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  rcases l (f 0) with e|e <;> rcases l (f 1) with d|d <;> rw [e] at a <;> rw [d] at b
  · exact (z (e.trans d.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a,b⟩
  · exact (z (e.trans d.symm)).elim


theorem Branch.compare (h : Branch a xs) (k : Branch b ys)
    (m : Matches (· ≤ ·) xs ys) : a ≤ b := by
  cases h with
  | @sum x y e hx px hy =>
    rw [← sum_eq e px]
    cases k with
    | sum f hp pp hq =>
      rw [← sum_eq f pp]
      rcases paired m with ⟨u,v⟩|⟨u,v⟩
      · exact add_le hx hy hp hq u v
      · rw [comm x]; exact add_le hy hx hp hq v u
    | large r g =>
      obtain ⟨_,u,p⟩ := pick_le (a := x) m (by simp)
      obtain ⟨_,v,q⟩ := pick_le (a := y) m (by simp)
      exact .inl (add_lt hx hy (.term r g) (le_lt p (slot_good r g u).2.1)
        (le_lt q (slot_good r g v).2.1) (.op _))
  | large r g =>
    cases k with
    | sum =>
      obtain ⟨f,hf,_⟩ := m
      exact False.elim ((by decide : ¬ 3 ≤ 2) (Nat.le_trans (slot_long r) (slot_length f hf)))
    | large s j => exact slots_le g s j m

theorem map_back {α β : Type} {f : α → β} {r : β → β → Prop} {s : α → α → Prop}
    {u v : List α} (m : Matches r (u.map f) (v.map f))
    (h : ∀ x ∈ u, ∀ y ∈ v, r (f x) (f y) → s x y) : Matches s u v := by
  obtain ⟨i,j,e⟩ := m
  let k (a : Fin u.length) : Fin (u.map f).length := a.cast (Eq.symm (List.length_map f))
  refine ⟨fun a => (i (k a)).cast (List.length_map f),?_,?_⟩
  · intro a b eq
    have u := congrArg Fin.val eq
    have w : k a = k b := j (Fin.ext u)
    have z := congrArg Fin.val w
    exact Fin.ext z
  · intro a
    apply h _ (List.get_mem _ _) _ (List.get_mem _ _)
    simpa [k] using e (k a)

theorem S_small (l : S i < B) : i < 3 :=
  Nat.lt_of_not_ge (fun e => nlt (high_mono e) l)

theorem branch_big (h : Branch a xs) : 3 ≤ sz (C a) := by
  rw [h.enc,sz]
  have e := length_le_size (xs.map C)
  rw [List.length_map] at e
  have := h.len.1
  omega

theorem reflect (ha : NF a) (hb : NF b) (la : a < B) (lb : b < B) (e : Emb (C a) (C b)) :
    a ≤ b := by
  induction b using wf.induction generalizing a with
  | h b ih =>
    rcases shapes ha with rfl|⟨i,rfl⟩|⟨xs,h⟩
    · exact hb.zle
    · rcases shapes hb with rfl|⟨j,rfl⟩|⟨ys,k⟩
      · rw [C_S,C_Z] at e
        cases i <;> simp [terminal,up,leaf,Emb.node_iff] at e
      · have le := e.size_le
        rw [C_S,C_S,terminal_size,terminal_size] at le
        exact high_mono (by omega)
      · rw [k.enc] at e
        have down : ∃ t ∈ ys.map C, Emb (C (S i)) t := by
          rw [C_S] at e ⊢
          cases i <;> exact (Emb.node_iff.mp e).resolve_right (fun p => (by decide : (1:Color) ≠ 0) p.1)
        obtain ⟨t,ht,p⟩ := down
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp ht
        obtain ⟨hn,l,_⟩ := k.good m
        exact trans (ih y l ha hn la (lt_trans l lb) p) (.inl l)
    · rcases shapes hb with rfl|⟨j,rfl⟩|⟨ys,k⟩
      · rw [C_Z] at e
        exact ((by decide : ¬ 3 ≤ 1) (Nat.le_trans (branch_big h) e.size_le)).elim
      · have p := S_small lb
        rw [C_S,h.enc] at e
        cases j with
        | zero => simp [terminal,leaf,Emb.node_iff] at e
        | succ j =>
          rcases Emb.node_iff.mp e with ⟨t,m,k⟩|⟨z,_⟩
          · have eq : t = line 0 j := by simpa using m
            rw [eq,← h.enc] at k
            have v := k.size_le
            rw [size_line] at v
            have := branch_big h
            omega
          · exact ((by decide : (0:Color) ≠ 1) z).elim
      · rw [h.enc,k.enc] at e
        rcases Emb.node_iff.mp e with ⟨t,mt,p⟩|⟨_,u⟩
        · obtain ⟨y,m,rfl⟩ := List.mem_map.mp mt
          obtain ⟨hn,l,_⟩ := k.good m
          rw [← h.enc] at p
          exact trans (ih y l ha hn la (lt_trans l lb) p) (.inl l)
        · apply h.compare k (map_back u ?_)
          intro x mx y my q
          obtain ⟨nx,lx,_⟩ := h.good mx
          obtain ⟨ny,ly,_⟩ := k.good my
          exact ih y ly nx ny (lt_trans lx la) (lt_trans ly lb) q

theorem safe (h : NF a) (l : a < B) :
    (a < V → Absent 1 (C a)) ∧ Absent 2 (C a) ∧ ¬ Emb mark (C a) := by
  induction a using wf.induction with
  | h a ih =>
    rcases shapes h with rfl|⟨i,rfl⟩|⟨xs,k⟩
    · rw [C_Z]
      exact ⟨fun _ => absent_leaf (by decide),absent_leaf (by decide),
        safe_of_plain (absent_leaf (by decide))⟩
    · rw [C_S]
      refine ⟨fun p => (nlt (high_mono (Nat.zero_le _)) p).elim,?_,fun p => ?_⟩
      · have u := S_small l
        match i with
        | 0 => exact absent_leaf (by decide)
        | 1 => exact absent_up (by decide) (absent_leaf (by decide))
        | 2 => exact absent_up (by decide) (absent_up (by decide) (absent_leaf (by decide)))
        | _+3 => omega
      · have e : 4 ≤ sz (terminal i) := p.size_le
        rw [terminal_size] at e
        have := S_small l
        omega
    · rw [k.enc]
      have v (t) (m : t ∈ xs) :=
        ih t (k.good m).2.1 (k.good m).1 (lt_trans (k.good m).2.1 l)
      refine ⟨fun p => absent_node (by decide) ?_,absent_node (by decide) ?_,safe_node ?_⟩
      · intro x hx
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
        exact (v y m).1 (lt_trans (k.good m).2.1 p)
      · intro x hx
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
        exact (v y m).2.1
      · intro x hx
        obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
        exact (v y m).2.2

theorem forest_bound {l : List RT} {n : Nat} (h : ∀ t ∈ l, sz t ≤ n) :
    forestSize l ≤ l.length * n := by
  induction l with
  | nil => simp [forestSize]
  | cons a l ih =>
    rw [forestSize,List.length_cons,Nat.succ_mul]
    have := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have := h _ List.mem_cons_self
    omega

def space (n : Nat) := 2^(4*n^2)

theorem space_mono (h : i ≤ j) : space i ≤ space j :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem space_step (n) : (n+3)*space n+1 ≤ space (n+1) := by
  have v : n+2 < 2^(n+2) := Nat.lt_two_pow_self
  have h : 1 ≤ space n := Nat.two_pow_pos _
  calc
    _ ≤ (n+4)*space n := by rw [Nat.succ_mul (n+3)]; omega
    _ ≤ 2^(n+3)*space n := by apply Nat.mul_le_mul_right; rw [Nat.pow_succ]; omega
    _ ≤ _ := by
      unfold space
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
      omega

theorem size_bound (h : NF a) (l : a < B) : sz (C a) ≤ space (wt a) := by
  induction a using wf.induction with
  | h a ih =>
    rcases shapes h with rfl|⟨i,rfl⟩|⟨xs,k⟩
    · rw [C_Z]; decide
    · rw [C_S,terminal_size,wt_S]
      have := S_small l
      exact Nat.le_trans (show i+1 ≤ 3 by omega) (by decide)
    · rw [k.enc,sz]
      have p := wt_pos a
      apply Nat.le_trans _ (show (wt a-1+3)*space (wt a-1)+1 ≤ space (wt a) by
        simpa only [Nat.sub_add_cancel p] using space_step (wt a-1))
      apply Nat.succ_le_succ
      apply Nat.le_trans (forest_bound (n := space (wt a-1)) ?_)
      · apply Nat.mul_le_mul_right
        rw [List.length_map]
        have := k.len.2; omega
      intro t m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      obtain ⟨g,e,r⟩ := k.good hx
      exact Nat.le_trans (ih x e g (lt_trans e l)) (space_mono (by omega))
end Phi

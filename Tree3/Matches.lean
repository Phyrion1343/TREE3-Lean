import Tree3.Wqo

namespace Tree3
variable {α : Type} {r : α → α → Prop}

/-- Inject child slots without ordering them. Distinct equal entries still
have distinct slots. -/
def Matches (r : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ f : Fin xs.length → Fin ys.length, Function.Injective f ∧
    ∀ i, r (xs.get i) (ys.get (f i))

theorem Matches.refl (hr : ∀ a, r a a) (xs : List α) : Matches r xs xs :=
  ⟨id,fun _ _ h => h,fun _ => hr _⟩

theorem Matches.trans (hr : ∀ a b c, r a b → r b c → r a c)
    {xs ys zs : List α} (h : Matches r xs ys) (k : Matches r ys zs) :
    Matches r xs zs := by
  obtain ⟨f,hf,rf⟩ := h
  obtain ⟨g,hg,rg⟩ := k
  exact ⟨fun i => g (f i),fun _ _ e => hf (hg e),fun i => hr _ _ _ (rf i) (rg _)⟩

theorem Matches.nil (ys : List α) : Matches r [] ys :=
  ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem Matches.skip {xs ys : List α} (b : α) (h : Matches r xs ys) :
    Matches r xs (b::ys) := by
  obtain ⟨f,hf,rf⟩ := h
  exact ⟨fun i => (f i).succ,fun _ _ e => hf (Fin.succ_inj.mp e),rf⟩

theorem Matches.cons {xs ys : List α} {a b : α} (hab : r a b)
    (h : Matches r xs ys) : Matches r (a::xs) (b::ys) := by
  obtain ⟨f,hf,rf⟩ := h
  let g : Fin (xs.length+1) → Fin (ys.length+1) := Fin.cases 0 (fun i => (f i).succ)
  refine ⟨g,?_,?_⟩
  · intro i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · intro; rfl
    · exact fun e => absurd e.symm (Fin.succ_ne_zero _)
    · exact fun e => absurd e (Fin.succ_ne_zero _)
    · exact fun e => congrArg Fin.succ (hf (Fin.succ_inj.mp e))
  · intro i
    induction i using Fin.cases with
    | zero => exact hab
    | succ i => exact rf i

theorem list_wqo {D : α → Prop} (hr : Wqo D r)
    (tr : ∀ a b c, r a b → r b c → r a c) :
    Wqo (fun xs : List α => ∀ x ∈ xs, D x) (Matches r) := by
  intro seq h
  let valid (xs : List α) := ∀ x ∈ xs, D x
  obtain ⟨x,hx,mn⟩ := minimal_bad (D := valid) (r := Matches r) List.length ⟨seq,h⟩
  let part (as bs : List α) := ∃ b, bs = b::as
  have hp : Wqo (fun xs => ∃ i, part xs (x i)) (Matches r) := by
    apply parts_wqo hx mn part
    rintro as _ hv ⟨b,rfl⟩
    exact ⟨fun a ha => hv a (List.mem_cons_of_mem b ha),by simp,fun _ => Matches.skip b⟩
  have splitseq (i) : ∃ z : α × List α, x i = z.1::z.2 := by
    cases e : x i with
    | nil =>
      have no := hx.2 i (i+1) (Nat.lt_succ_self _)
      rw [e] at no
      exact False.elim (no (Matches.nil _))
    | cons a as => exact ⟨(a,as),rfl⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp splitseq
  obtain ⟨g,hg⟩ := subsequence hr tr (fun i => (f i).1)
    (fun i => hx.1 i _ (by rw [hf i]; simp))
  apply hp (fun i => (f (g i)).2)
  refine ⟨fun i => ⟨g i,_,hf _⟩,?_⟩
  intro i j hij htail
  have no := hx.2 _ _ (hg i j hij).1
  rw [hf, hf (g j)] at no
  exact no (Matches.cons (hg i j hij).2 htail)

theorem uniform_bound (l : List α) (P : α → Nat → Prop)
    (hb : ∀ x ∈ l, ∃ b, ∀ n, P x n → n ≤ b) :
    ∃ b, ∀ x ∈ l, ∀ n, P x n → n ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb'⟩ := hb x (by simp)
    obtain ⟨c,hc⟩ := ih fun y hy => hb y (List.mem_cons_of_mem x hy)
    refine ⟨max b c,?_⟩
    intro y hy n hn
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_trans (hb' n hn) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hc y hy n hn) (Nat.le_max_right _ _)

theorem finite_wqo (l : List α) (ht : ∀ x, x ∈ l) : Wqo (fun _ => True) (@Eq α) := by
  intro f hf
  have bound (x : α) (_ : x ∈ l) : ∃ b, ∀ n, f n = x → n ≤ b := by
    by_cases e : ∃ n, f n = x
    · obtain ⟨n,rfl⟩ := e
      exact ⟨n,fun j hj => Nat.le_of_not_gt fun h => hf.2 _ _ h hj.symm⟩
    · exact ⟨0,fun j hj => False.elim (e ⟨j,hj⟩)⟩
  obtain ⟨b,hb⟩ := uniform_bound l (fun x n => f n = x) bound
  exact Nat.not_succ_le_self _ (hb _ (ht _) (b+1) rfl)
end Tree3

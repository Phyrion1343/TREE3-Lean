import Phi.Norm
namespace Phi
open T Classical

variable {a b c : T} {n m : Nat}

theorem high_mono (h : n ≤ m) : S n ≤ S m := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact refl _
  · exact Or.inl (high_lt l)

theorem bounded (a : T) : ∃ i, a < S i := by
  induction a using wf.induction with
  | h a ih =>
    have aux : ∀ l : List T, (∀ x ∈ l, ∃ i, x < S i) → ∃ n, ∀ x ∈ l, x < S n := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨0,by simp⟩
      | cons x xs e =>
        intro p
        obtain ⟨i,l⟩ := p x List.mem_cons_self
        obtain ⟨j,r⟩ := e (fun _ u => p _ (List.mem_cons_of_mem _ u))
        refine ⟨max i j,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact lt_le l (high_mono (Nat.le_max_left _ _))
        · exact lt_le (r _ hy) (high_mono (Nat.le_max_right _ _))
    obtain ⟨i,hi⟩ := aux a.args (fun x m => ih _ (.edge m))
    refine ⟨i+a.tag,Below.root ?_ (.inl (show a.tag < 3+(i+a.tag) by omega))⟩
    exact fun x h => lt_le (hi x h) (high_mono (by omega))

def enum (k : Nat) : Nat → List T
  | 0 => []
  | n+1 => (List.range (3+k)).flatMap fun i =>
      (Tree3.words (enum k n) (n+1)).map (T.mk i)

theorem enum_ok (k : Nat) (h : a < S k) (w : wt a ≤ n) : a ∈ enum k n := by
  induction n generalizing a with
  | zero => have := wt_pos a; omega
  | succ n ih =>
    have low : a.tag < 3+k := by
      rcases split_lt h with ⟨u,m,_⟩|⟨_,lt⟩
      · simp [S,args] at m
      · simp only [Heads,S,tag,args,List.length_nil] at lt
        rcases lt with t|⟨_,t|⟨_,e⟩⟩
        · exact t
        · omega
        · cases a with | mk _ l => change List.Lex Below l [] at e; cases e
    cases a with
    | mk i l =>
      rw [enum]
      refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr low,List.mem_map.mpr ⟨l,Tree3.mem_words ?_ ?_,rfl⟩⟩
      · have := wts_len l
        rw [wt] at w; split at w <;> omega
      · intro x hx
        have e := wt_child (b := mk i l) hx
        exact ih (lt_trans (Below.edge (y := mk i l) hx) h) (by omega)

private theorem finite_max (l : List T) (P : T → Prop) :
    (∀ x ∈ l, ¬ P x) ∨ (∃ x, P x ∧ ∀ y ∈ l, P y → y ≤ x) := by
  induction l with
  | nil => exact .inl (by simp)
  | cons a l ih =>
    rcases ih with ih|⟨x,hx,mx⟩
    · by_cases p : P a
      · right
        refine ⟨a,p,?_⟩
        intro y m hy
        rcases List.mem_cons.mp m with rfl|m
        · exact refl _
        · exact (ih _ m hy).elim
      · exact .inl (by simp [p]; exact ih)
    · right
      by_cases k : P a ∧ x < a
      · refine ⟨a,k.1,?_⟩
        intro y m hy
        rcases List.mem_cons.mp m with rfl|m
        · exact refl _
        · exact Or.inl (le_lt (mx y m hy) k.2)
      · refine ⟨x,hx,?_⟩
        intro y m hy
        rcases List.mem_cons.mp m with rfl|m
        · exact le_nlt fun e => k ⟨hy,e⟩
        · exact mx y m hy

def Candidate (a : T) (n : Nat) (b : T) := NF b ∧ b < a ∧ wt b ≤ wt a + 3*(n+1)

theorem max_exists (ha : NF a) (h : Lim a) (n) :
    ∃ v, Candidate a n v ∧ ∀ t, Candidate a n t → t ≤ v := by
  obtain ⟨k,hk⟩ := bounded a
  have incl (v) (cv : Candidate a n v) := enum_ok k (lt_trans cv.2.1 hk) cv.2.2
  rcases finite_max (enum k (wt a+3*(n+1))) (Candidate a n) with p|⟨x,q,r⟩
  · have z : Candidate a n Z := ⟨.zero,ha.pos h.1,by rw [wt_Z]; omega⟩
    exact (p Z (incl Z z) z).elim
  · exact ⟨x,q,fun t ht => r t (incl t ht) ht⟩

/-- On the upper block the last limit uses the usual finite-arity diagonal.
All other limits use the maximal bounded normal form. -/
noncomputable def fs (upper : Bool) (a : T) (n : Nat) :=
  if upper = true ∧ a = S 0 then diag n
  else if h : NF a ∧ Lim a then (max_exists h.1 h.2 n).choose else Z

theorem fs_spec (s : Bool) (ha : NF a) (h : Lim a) (n) :
    Candidate a n (fs s a n) := by
  rw [fs]
  split
  · rename_i e
    exact ⟨diagNF _,e.2.symm ▸ (diag_hi n 0),by rw [e.2,wt_diag,wt_S]; omega⟩
  · rw [dif_pos (And.intro ha h)]
    exact (max_exists ha h n).choose_spec.1

theorem fs_max {s : Bool} (ha : NF a) (h : Lim a)
    (ns : ¬ (s = true ∧ a = S 0)) (c : Candidate a n b) : b ≤ fs s a n := by
  rw [fs,if_neg ns,dif_pos (And.intro ha h)]
  exact (max_exists ha h n).choose_spec.2 b c

theorem fs_covers (s : Bool) (ha : NF a) (h : Lim a) (hb : NF b)
    (lt : b < a) (e : wt b ≤ n) : b ≤ fs s a n := by
  by_cases k : s = true ∧ a = S 0
  · rw [fs,if_pos k]
    rw [k.2] at lt
    exact Or.inl (below_diag hb lt e)
  · exact fs_max ha h k ⟨hb,lt,by omega⟩

theorem fs_strict (s : Bool) (ha : NF a) (h : Lim a) (n) :
    fs s a n < fs s a (n+1) := by
  by_cases k : s = true ∧ a = S 0
  · simp only [fs,if_pos k]
    exact diag_inc (Nat.lt_succ_self _)
  obtain ⟨hn,lt,w⟩ := fs_spec s ha h n
  have ww := hn.next_wt
  exact lt_le hn.lt_next (fs_max ha h k ⟨hn.next,h.closed ha hn lt,by omega⟩)

theorem fs_cofinal (s : Bool) (ha : NF a) (h : Lim a) (hb : NF b)
    (lt : b < a) : ∃ n, b < fs s a n :=
  ⟨wt b + 1, le_lt (fs_covers s ha h hb lt (Nat.le_refl _)) (fs_strict s ha h _)⟩

end Phi

import Tree3.Reserve
namespace Tree3.Measure
open RT Comb Book Binary

def weight (n : Nat) (f : List RT) (q : Bool := false) :=
  12*n + 3*forestSize f + if q then 8 else 0

def Guard (q : Bool) (t : RT) (h : Option Color) :=
  q = true → ∀ c, ¬ Unary c t → h ≠ some c

def Plan (i : Nat) (t : RT) (n : Nat) (f : List RT) (q : Bool) :=
  ∃ (d : Dim) (b u : Nat) (h : Option Color),
    d.n = n ∧ b+1 ≤ max 2 (weight n f q) ∧ Guard q t h ∧
    ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Matches Emb f [x] ∧ Fits i x t

def Front (b : Nat) (h : Option Color) (l : List RT) :=
  ∀ x, l = [x] → ∀ k c n, n+b < 100 ∨ h ≠ some c →
    lines k c n x = lines k 0 0 x + (if h = some c then 0 else pay k n)

def Bundle (i : Nat) (l : List RT) (n : Nat) (f : List RT) :=
  ∃ (d : Dim) (b u r : Nat) (h : Option Color),
    d.n = n ∧ b+r ≤ weight n f ∧ (n > 0 → r > 0) ∧
    ∀ v : Vec, v.dim = d →
    ∃ s, s.length = r ∧ Scores v b u s ∧ Front b h s ∧ Matches Emb f s ∧ Matches (Fits i) s l

variable {v : Vec} {b u i n : Nat} {h : Option Color} {l f g : List RT}
  {x t : RT} {c : Color} {q : Bool}

theorem Front.single (e : Score v b u h x) (sm : b < 100) : Front b h [x] := by
  intro y hy k c n hn
  simp at hy; subst y
  rw [e.blank sm]; exact e.unary _ _ _ hn

theorem Front.score (e : Scores v b u [x]) (g : Front b h [x]) : Score v b u h x := by
  obtain ⟨s,hi,lo,p⟩ := e
  simp only [forestSize,Nat.add_zero,List.map_singleton,List.sum_singleton] at s hi lo p
  exact ⟨s,hi,lo,fun k c n hn => by rw [g x rfl k c n hn,p]⟩

theorem Front.add {s : List RT} {a : Nat} {j : Option Color}
    (y : Front a j l) (z : Front b h s) :
    Front (a+b) (if l.length = 0 then h else j) (l++s) := by
  intro x e k c n hn
  cases l with
  | nil =>
    simp only [List.nil_append] at e
    simp only [List.length_nil,if_true] at hn ⊢
    exact z _ e _ _ _ (hn.imp_left (by omega))
  | cons t l =>
    simp at e; obtain ⟨rfl,rfl,rfl⟩ := e
    simp only [List.length_cons,Nat.succ_ne_zero,if_false] at hn ⊢
    exact y _ rfl _ _ _ (hn.imp_left (by omega))

theorem nothing (i : Nat) (x : RT) (q) : Plan i x 0 [] q := by
  cases x with
  | node c l =>
    refine ⟨0,1,0,none,rfl,by omega,by simp [Guard],?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨_,Score.leaf c,.nil _,Fits.of_emb (leaf_node _ _)⟩

theorem empty_bundle (i) (l) : Bundle i l 0 [] := by
  refine ⟨0,0,0,0,none,rfl,by omega,by omega,?_⟩
  intro v ev; rw [Vec.zero ev]
  exact ⟨[],rfl,.nil,by simp [Front],.nil _,.nil _⟩

theorem sub_match {t x : RT} (e : Matches Emb f [x]) (a : Emb x t) : Matches Emb f [t] :=
  e.whole (.cons a (.nil _))

theorem single_match (e : Emb x t) : Matches Emb [x] [t] := .cons e (.nil _)

theorem list_congr {a b s : List RT} (pm : f.Perm (a++b))
    (e : Matches Emb a l) (k : Matches Emb b s) : Matches Emb f (l++s) :=
  (perm_matches pm).whole (e.append k)

theorem bundle_cons {a b : List RT} {m : Nat}
    (pm : f.Perm (a++b)) (e : Plan i t n a false) (g : Bundle i l m b)
    (pos : 0 < weight n a) (sm : weight n a ≤ 90) :
    Bundle i (t::l) (n+m) f := by
  obtain ⟨d,B,u,h,ed,bd,_,make⟩ := e
  obtain ⟨D,C,w,r,j,eD,bc,ne,build⟩ := g
  have big : 2 ≤ weight n a := by unfold weight at *; simp at *; omega
  refine ⟨d+D,B+C,u+w,1+r,h,by rw [Dim.add_n,ed,eD],?_,by omega,?_⟩
  · rw [Nat.max_eq_right big] at bd
    unfold weight at *
    rw [perm_forest pm]
    simp only [Bool.false_eq_true,if_false] at bd bc ⊢; omega
  intro v ev
  obtain ⟨v,z,rfl,hv,hz⟩ := Vec.split ev
  obtain ⟨x,sx,ex,fx⟩ := make v hv
  obtain ⟨s,es,ss,fr,gs,ls⟩ := build z hz
  have small : B < 100 := by omega
  exact ⟨x::s,by rw [List.length_cons,es,Nat.add_comm],(sx.singleton small).add ss,
    (Front.single sx small).add fr,list_congr pm ex gs,.cons fx ls⟩

theorem pull_up (c : Color) (x : RT) (k : Nat)
    (req : Matches Emb f [wrap c k x]) :
    ∃ (j : Nat) (g : List RT), j ≤ k ∧ forestSize g + j ≤ forestSize f ∧
      Matches Emb g [x] ∧ ∀ y, Matches Emb g [y] → Matches Emb f [wrap c j y] := by
  induction k generalizing f with
  | zero => exact ⟨0,f,by omega,by omega,req,fun _ h => h⟩
  | succ k ih =>
    rcases req.single with rfl|⟨a,rfl,e⟩
    · exact ⟨0,[],by omega,by omega,.nil _,fun _ _ => .nil _⟩
    cases a with
    | node d l =>
      rcases Emb.node_iff.mp e with ⟨y,hy,he⟩|⟨rfl,mat⟩
      · rw [List.mem_singleton] at hy; subst y
        obtain ⟨j,g,hj,hs,hg,h⟩ := ih (single_match he)
        exact ⟨j,g,by omega,hs,hg,h⟩
      · obtain ⟨j,g,hj,hs,hg,h⟩ := ih mat
        refine ⟨j+1,g,by omega,by simp [forestSize,sz]; omega,hg,?_⟩
        exact fun y ey => single_match (root_emb (h y ey))

theorem guard_run (q : Bool) (c : Color) (k : Nat) (t : RT) :
    Guard q (wrap c (k+1) t) (some c) := by
  intro _ d no eq
  have := Option.some.inj eq; subst d; exact no ⟨_,rfl⟩

theorem plan_run {k : Nat} {w : Word} (hi : 10^16 ≤ i) (stop : ¬ Unary c t)
    (req : Matches Emb f [wrap c (k+1) t]) (sm : weight n f q ≤ 90)
    (cnt : n ≤ (if 100*i ≤ k+1 then 1 else 0) + bigCount i w)
    (ih : ∀ (m : Nat) (g : List RT) (e : Bool), Matches Emb g [t] →
      weight m g e ≤ 90 → m ≤ bigCount i w → Plan i t m g e) :
    Plan i (wrap c (k+1) t) n f q := by
  obtain ⟨j,g,le,szg,mg,restore⟩ := pull_up _ _ _ req
  by_cases enough : n ≤ bigCount i w
  · obtain ⟨d,b,u,h,ed,bd,_,make⟩ := ih n g false mg
      (by unfold weight at *; split at sm <;> simp <;> omega) enough
    by_cases drop : j = 0 ∧ q = false
    · obtain ⟨rfl,rfl⟩ := drop
      refine ⟨d,b,u,h,ed,by unfold weight at *; simp at bd ⊢; omega,by simp [Guard],?_⟩
      intro v ev
      obtain ⟨x,sx,ex,fx⟩ := make v ev
      exact ⟨_,sx,restore x ex,fx.trans (Fits.of_emb (sub_wrap _ _ _))⟩
    · let a := max j 1
      have ba : b+a+1 ≤ max 2 (weight n f q) := by
        unfold weight at bd ⊢
        unfold a
        cases q <;> simp at drop bd ⊢ <;> omega
      refine ⟨d,b+a,u+(if h = some c then 0 else 1),some c,ed,ba,guard_run _ _ _ _,?_⟩
      intro v ev
      obtain ⟨x,sx,ex,fx⟩ := make v ev
      exact ⟨_,sx.fixed c (by unfold a; omega : 0 < a) (by omega),
        sub_match (restore x ex) (Comb.wrap_mono (Nat.le_max_left j 1) (.refl _)),
        (fx.wrap_mono a).trans (Fits.of_emb (Comb.wrap_mono (by unfold a; omega) (.refl _)))⟩
  · have long : 100*i ≤ k+1 := by split at cnt <;> omega
    obtain ⟨⟨a,b,r⟩,B,u,h,ed,bd,guard,make⟩ := ih (n-1) g true mg
      (by unfold weight at *; simp; split at sm <;> omega) (by split at cnt <;> omega)
    refine ⟨⟨a,b,r+1⟩,B,u+1,some c,?_,?_,guard_run _ _ _ _,?_⟩
    · simp [Dim.n] at ed ⊢; omega
    · unfold weight at bd ⊢; simp at bd; split <;> omega
    rintro ⟨x,y,z⟩ ev
    cases z with
    | nil => simp [Vec.dim] at ev
    | cons m z =>
      simp [Vec.dim] at ev
      obtain ⟨t',st,et,ft⟩ := make ⟨x,y,z⟩ (by simpa [Vec.dim] using ev)
      have hj : j ≤ 100*(m+1) := by unfold weight at sm; split at sm <;> omega
      exact ⟨_,st.active c m (guard rfl c stop),
        sub_match (restore _ et) (Comb.wrap_mono hj (.refl _)),
        (ft.wrap_mono _).trans ((Fits.wrap_cut i _ c t).trans
          (Fits.of_emb (Comb.wrap_mono (by omega) (.refl _))))⟩

end Tree3.Measure

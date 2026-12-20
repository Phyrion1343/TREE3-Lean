import Tree3.Harvest

namespace Tree3.Measure
open RT Comb Book Grid

def Vec.flat (v : Vec) := v.x ++ (v.y ++ v.z)
def assign (d : Dim) (l : Nums) : Vec :=
  ⟨l.take d.x,(l.drop d.x).take d.y,(l.drop d.x).drop d.y⟩

theorem flat_assign (d : Dim) (l : Nums) : (assign d l).flat = l := by simp only [Vec.flat,assign,List.take_append_drop]

theorem dim_assign {d : Dim} {l : Nums} (h : l.length = d.n) :
    (assign d l).dim = d := by
  simp only [assign,Vec.dim,List.length_take,List.length_drop]
  cases d; simp only [Dim.n] at h
  simp only [Dim.mk.injEq]; omega

theorem flat_cost (v : Vec) : v.cost ≤ 200*units v.flat := by
  simp [Vec.cost,Vec.flat]; omega

/-- At the first drop all the following source coordinates are above the
chosen threshold. Thus a block whose histogram is dominated must end
before the first drop, and must equal the corresponding target block. -/
def Drop (l m : Nums) := ∃ p a b s t, l = p++a::s ∧ m = p++b::t ∧
  b < a ∧ ∀ y ∈ s, a ≤ y

private theorem all_hit (l : Nums) (k : Nat) (h : ∀ a ∈ l, k ≤ a) : hits l k = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h _ (List.mem_cons_self)
    rw [hits_cons,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    simp [bit,ha,Nat.add_comm]

private theorem hits_le (l : Nums) (k : Nat) : hits l k ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [hits_cons,List.length_cons]; unfold bit; split <;> omega

theorem Drop.block {l m u v : Nums} (h : Drop (l++u) (m++v)) (eq : l.length = m.length)
    (hi : ∀ k, hits l k ≤ hits m k) : l = m ∧ Drop u v := by
  induction l generalizing m with
  | nil =>
    have em : m = [] := List.eq_nil_of_length_eq_zero eq.symm
    subst m
    exact ⟨rfl,h⟩
  | cons a l ih =>
    cases m with
    | nil => simp at eq
    | cons b m =>
      obtain ⟨p,x,y,s,t,e,f,lt,all⟩ := h
      simp only [List.length_cons,Nat.succ.injEq] at eq
      cases p with
      | nil =>
        simp at e f
        obtain ⟨rfl,rfl⟩ := e; obtain ⟨rfl,rfl⟩ := f
        have z := hi a
        rw [hits_cons,hits_cons,all_hit l a (fun w hw => all w (List.mem_append_left _ hw))] at z
        have := hits_le m a
        simp [bit,Nat.not_le_of_gt lt] at z; omega
      | cons c p =>
        simp at e f
        obtain ⟨rfl,e⟩ := e
        obtain ⟨rfl,f⟩ := f
        obtain ⟨rfl,d⟩ := ih ⟨p,x,y,s,t,e,f,lt,all⟩ eq
          (fun k => by simpa using hi k)
        exact ⟨rfl,d⟩

theorem score_order {a b : RT} {x y : Vec} {B u : Nat} {h : Option Color}
    (sx : Score x B u h a) (sy : Score y B u h b) (sm : B < 100) (eq : x.dim = y.dim)
    (low : Drop x.flat y.flat) : ¬ Emb a b := by
  intro e
  simp only [Vec.dim,Dim.mk.injEq] at eq
  obtain ⟨ex,d⟩ := low.block eq.1 (fun k => by
    have := total_mono (by decide : 2 ≤ 2) k e
    rw [sx.hi,sy.hi] at this; exact this)
  obtain ⟨_,d'⟩ := d.block eq.2.1 (fun k => by
    have := total_mono (by decide : 1 ≤ 2) k e
    rw [sx.lo,sy.lo,Vec.low,Vec.low,ex] at this; omega)
  have last : Drop (x.z++[]) (y.z++[]) := by simpa using d'
  obtain ⟨_,p,_,_,_,bad,_⟩ := (last.block eq.2.2 (fun k => by
    have := lines_mono e k 0 0
    rw [sx.blank sm,sy.blank sm,Vec.path,Vec.path,ex] at this; omega)).2
  have := congrArg List.length bad
  simp at this

/-- Instances of a fixed template, with parameters ordered by type. -/
theorem realize {i n : Nat} (hi : 10^16 ≤ i) {t a : RT} {w : Word}
    (tw : TreeWord t w) (e : Emb a t) (small : sz a ≤ 7)
    (lo : n ≤ 3) (cnt : n ≤ bigCount i w) :
    ∃ f : Nums → RT,
      (∀ p, p.length = n → Emb a (f p) ∧ Fits i (f p) t ∧ sz (f p) ≤ 100+200*units p) ∧
      ∀ p q, p.length = n → q.length = n → Drop p q → ¬ Emb (f p) (f q) := by
  obtain ⟨d,B,u,h,ed,bd,make⟩ := keep hi tw e small lo cnt
  have gen (p : Nums) : ∃ x, p.length = n →
      Score (assign d p) B u h x ∧ Emb a x ∧ Fits i x t := by
    by_cases hp : p.length = n
    · obtain ⟨x,hx⟩ := make (assign d p) (dim_assign (hp.trans ed.symm))
      exact ⟨_,fun _ => hx⟩
    · exact ⟨t,fun he => False.elim (hp he)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp gen
  refine ⟨f,?_,?_⟩
  · intro p hp
    obtain ⟨sp,ep,fp⟩ := hf _ hp
    have cost := flat_cost (assign d p)
    rw [flat_assign] at cost
    have := sp.size
    exact ⟨ep,fp,by omega⟩
  · intro p q hp hq drop
    exact score_order (hf _ hp).1 (hf _ hq).1 bd
      ((dim_assign (hp.trans ed.symm)).trans (dim_assign (hq.trans ed.symm)).symm)
      (by simpa only [flat_assign] using drop)

end Tree3.Measure

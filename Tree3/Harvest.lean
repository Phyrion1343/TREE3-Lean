import Tree3.Daughters
namespace Tree3.Measure
open RT Comb Book Binary

theorem zero_weight {n : Nat} {f : List RT} (e : ¬0 < weight n f) : n = 0 ∧ f = [] := by
  have := length_le_size f
  simp [weight] at e
  exact ⟨by omega,List.eq_nil_of_length_eq_zero (by omega)⟩

mutual
theorem harvest {i : Nat} (hi : 10^16 ≤ i) {x : RT} {w : Word} (tw : TreeWord x w)
    (n : Nat) (f : List RT) (q : Bool) (req : Matches Emb f [x])
    (sm : weight n f q ≤ 90) (cnt : n ≤ bigCount i w) : Plan i x n f q := by
  cases tw with
  | @run c k t s stop child =>
    rw [count_cell,count_add,small_count (w := markColor c) (by change 0 < 100*i; omega),
      Nat.zero_add] at cnt
    exact plan_run hi stop req sm cnt (harvest hi child)
  | @node c l small big a b ne pm gs heavy tail =>
    rw [count_cell,count_add,small_count (w := markColor c) (by change 0 < 100*i; omega),
      count_add,if_neg (by omega),Nat.zero_add,Nat.zero_add] at cnt
    obtain ⟨g,eg,lift,le,pad,budget⟩ := prepare req ne n q
    let k := min n (bigCount i a)
    let m := n-k
    have eq : k+m = n := by unfold m k; omega
    have e := combine (c := c) (k := k) (m := m) pm gs hi (Nat.min_le_right _ _)
      (eg.whole (perm_matches pm)) (by rw [eq]; omega)
      (fun f h s => harvest_forest hi tail m f h s (by unfold m k; omega))
    rw [eq] at e
    exact assemble hi sm e lift le pad budget
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega

theorem harvest_forest {i : Nat} (hi : 10^16 ≤ i) {l : List RT} {w : Word}
    (fw : ForestWord l w) (n : Nat) (f : List RT) (req : Matches Emb f l)
    (sm : weight n f ≤ 90) (cnt : n ≤ bigCount i w) : Bundle i l n f := by
  cases fw with
  | nil =>
    rw [small_count (by change 0 < 100*i; omega)] at cnt
    have := req.len
    rw [List.eq_nil_of_length_eq_zero (by simpa using this : f.length = 0),
        show n = 0 by omega]
    exact empty_bundle _ _
  | @cons t l a b first tail =>
    rw [count_cell,count_add,if_neg (by omega),Nat.zero_add] at cnt
    obtain ⟨p,z,pm,pt,zl⟩ := Matches.divide (l := [t]) req
    let k := min n (bigCount i a)
    let m := n-k
    have eq : k+m = n := by unfold m k; omega
    have decomp : weight k p + weight m z = weight n f := by
      simp [weight,perm_forest pm]; omega
    have rest := harvest_forest hi tail m z zl (by omega) (by unfold m k; omega)
    by_cases pos : 0 < weight k p
    · have one := harvest hi first k p false pt (by omega) (Nat.min_le_right _ _)
      rw [← eq]
      exact bundle_cons pm one rest pos (by omega)
    · obtain ⟨ek,rfl⟩ := zero_weight pos
      rw [List.nil_append] at pm
      obtain ⟨d,B,u,r,h,ed,bd,ne,make⟩ := rest
      refine ⟨d,B,u,r,h,by omega,by omega,by omega,?_⟩
      intro v ev
      obtain ⟨s,es,sc,fr,ex,fx⟩ := make _ ev
      exact ⟨_,es,sc,fr,(perm_matches pm).whole ex,.skip _ fx⟩
termination_by w.length
decreasing_by all_goals subst_vars; simp only [List.length_cons,List.length_append]; omega
end

theorem keep {i : Nat} (hi : 10^16 ≤ i) {t a : RT} {w : Word}
    (tw : TreeWord t w) (e : Emb a t) (small : sz a ≤ 7)
    {n : Nat} (lo : n ≤ 3) (cnt : n ≤ bigCount i w) :
    ∃ (d : Dim) (b u : Nat) (h : Option Color), d.n = n ∧ b < 100 ∧
    ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Emb a x ∧ Fits i x t := by
  have sm : weight n [a] false ≤ 90 := by simp [weight,forestSize]; omega
  obtain ⟨d,b,u,h,ed,bd,_,make⟩ := harvest hi tw n [a] false (single_match e) sm cnt
  refine ⟨d,b,u,h,ed,by omega,?_⟩
  intro v ev
  obtain ⟨x,sx,ex,fx⟩ := make _ ev
  rcases ex.single with bad|⟨y,eq,ey⟩
  · contradiction
  · simp at eq; subst y; exact ⟨_,sx,ey,fx⟩

end Tree3.Measure

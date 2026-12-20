import Tree3.Request
namespace Tree3.Measure
open RT Binary Comb Book

def Daughters (i : Nat) (t : RT) (c : Color) (n : Nat) (g : List RT) :=
  ∃ (d : Dim) (b u r : Nat) (h : Option Color), d.n = n ∧
    b+r ≤ weight n g ∧ (n > 0 → r > 0) ∧ g.length ≤ r ∧
    ∀ v : Vec, v.dim = d → ∃ l, Fits i (node c l) t ∧ Matches Emb g l ∧
      (r ≤ 1 → l.length = r ∧ Scores v b u l ∧ Front b h l) ∧
      (2 ≤ r → Score v (b+1) (u+2) none (node c l))

variable {i n : Nat} {t : RT} {g f l : List RT} {c : Color} {q : Bool}

theorem Vec.nonempty (d : Dim) : ∃ v : Vec, v.dim = d :=
  ⟨⟨List.replicate d.x 0,List.replicate d.y 0,List.replicate d.z 0⟩,by simp [Vec.dim]⟩

theorem Vec.void {v : Vec} (h : v.dim.n = 0) : v = 0 := by
  apply Vec.zero
  change Dim.mk _ _ _ = Dim.mk 0 0 0
  simp only [Dim.n,Vec.dim] at h
  simp only [Dim.mk.injEq]; omega

theorem combine {small big : List RT} {a : Word} {k m : Nat}
    (pm : l.Perm (small++big)) (gs : Groups (pool 2) small a)
    (hi : 10^16 ≤ i) (cnt : k ≤ bigCount i a)
    (req : Matches Emb g (small++big)) (bound : weight (k+m) g ≤ 90)
    (ih : ∀ f, Matches Emb f big → weight m f ≤ 90 → Bundle i big m f) :
    Daughters i (node c l) c (k+m) g := by
  obtain ⟨p,z,perm,ps,zb⟩ := req.divide
  have decomp := perm_forest perm
  have len := perm.length_eq
  rw [List.length_append] at len
  have lp := length_le_size p
  have cost : weight (k+m) g = 12*k+3*forestSize p+weight m z := by
    simp [weight,decomp]; omega
  obtain ⟨d,ed,make⟩ := group_plan gs (List.Subset.refl _) hi cnt ps (by omega)
  obtain ⟨e,b,u,r,h,ee,br,pos,build⟩ := ih _ zb (by omega)
  have rz : z.length ≤ r := by
    obtain ⟨v,ev⟩ := Vec.nonempty e
    obtain ⟨s,es,_,_,zs,_⟩ := build v ev
    exact es ▸ zs.len
  have smallsub : ∀ x ∈ p, sz x ≤ 2 := by
    have sub {p l : List RT} {w} (h : Groups p l w) : l ⊆ p := by
      induction h with
      | nil => exact fun _ hm => hm
      | cons _ ih =>
        intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp h).2)
        · exact List.mem_cons_of_mem _ (ih h)
    intro x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨f,_,sub'⟩ := ps
    exact Nat.le_trans (sub' j).size_le (pool_small _ (sub gs (List.get_mem _ _)))
  obtain ⟨w,pw⟩ := tiny_list smallsub
  obtain ⟨a,pa⟩ := tiny_front smallsub
  let R := (if k = 0 then 0 else 2) + p.length + r
  have rb : forestSize p+b+R ≤ weight (k+m) g := by unfold R; split <;> omega
  refine ⟨d+e,forestSize p+b,w+u,R,if p.length = 0 then h else a,by rw [Dim.add_n,ed,ee],
    rb,by unfold R; split <;> omega,by unfold R; omega,?_⟩
  intro v ev
  obtain ⟨v,y,rfl,dv,dy⟩ := Vec.split ev
  obtain ⟨s,mov,room,alt⟩ := make v dv
  obtain ⟨o,eo,oo,fr,zo,ob⟩ := build y dy
  have ms : Matches Emb g (s++(p++o)) := by
    have start := list_congr perm (Matches.refl Emb.refl p) zo
    simpa using ((Matches.nil (r := Emb) s).append start)
  refine ⟨s++(p++o),?_,ms,?_,?_⟩
  · have h' := room c [] [] o big ob
    simp only [List.nil_append] at h'
    exact h'.trans (Fits.of_emb (perm_emb _ pm.symm))
  · intro le
    have ez : k = 0 := by unfold R at le; split at le <;> omega
    have empty := mov.empty (by rw [dv,ed,ez])
    have vz := Vec.void (by rw [dv,ed,ez] : v.dim.n = 0)
    rw [empty,List.nil_append,vz]
    exact ⟨by simp [R,ez,eo],pw.add oo,pa.add fr⟩
  · intro le
    have short : (p++o).length < 100 := by rw [List.length_append,eo]; omega
    have big' : 2 ≤ (s++(p++o)).length := by
      rw [List.length_append,List.length_append,eo]
      unfold R at le; rcases alt with ⟨ez,_⟩|lng
      · simp [ez] at le; omega
      · omega
    exact mov.branch (pw.prepend oo) short big' _

theorem assemble (hi : 10^16 ≤ i) (sm : weight n f q ≤ 90)
    (e : Daughters i (node c l) c n g) (lift : Lift c f g)
    (le : weight n g ≤ weight n f q) (pad : q = true → l = [] ∨ 2 ≤ g.length)
    (budget : g = f ∨ weight n g + 2 ≤ weight n f q) :
    Plan i (node c l) n f q := by
  obtain ⟨d,b,u,r,h,ed,bd,pos,lg,make⟩ := e
  by_cases br : 2 ≤ r
  · refine ⟨d,b+1,u+2,none,ed,by omega,by simp [Guard],?_⟩
    intro v ev; obtain ⟨a,fit,ga,_,sc⟩ := make v ev
    exact ⟨_,sc br,lift _ ga,fit⟩
  by_cases empty : r = 0
  · have eq : g = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst g
    refine ⟨0,1,0,none,by change 0 = n; omega,by omega,by simp [Guard],?_⟩
    intro v ev; rw [Vec.zero ev]
    exact ⟨_,Score.leaf _,lift [] (.nil _),Fits.of_emb (leaf_node _ _)⟩
  have one : ∀ v : Vec, v.dim = d → ∃ x, Score v b u h x ∧ Matches Emb g [x] ∧
      Fits i (up c x) (node c l) := by
    intro v ev
    obtain ⟨a,fit,ga,sc,_⟩ := make v ev
    obtain ⟨ea,sa,fr⟩ := sc (by omega)
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    exact ⟨x,fr.score sa,ga,fit⟩
  have off : q = false := by
    cases q with
    | false => rfl
    | true =>
      rcases pad rfl with rfl|hh
      · obtain ⟨v,hv⟩ := Vec.nonempty d
        obtain ⟨x,_,_,fit⟩ := one _ hv
        cases x with
        | node a m =>
          have he := fit (up c (leaf a)) (by change 2 ≤ i; omega) (up_iff.mpr (leaf_node _ _))
          have h' : 2 ≤ 1 := he.size_le; omega
      · omega
  subst q
  rcases budget with rfl|diff
  · refine ⟨d,b,u,h,ed,by omega,by simp [Guard],?_⟩
    intro v ev
    obtain ⟨x,sx,ex,fx⟩ := one v ev
    exact ⟨_,sx,ex,(Fits.of_emb (sub_up _ _)).trans fx⟩
  · refine ⟨d,b+1,u+(if h = some c then 0 else 1),some c,ed,by omega,by simp [Guard],?_⟩
    intro v ev
    obtain ⟨x,sx,ex,fx⟩ := one _ ev
    exact ⟨_,sx.fixed c (by decide : 0 < 1) (by omega),lift _ ex,fx⟩

end Tree3.Measure

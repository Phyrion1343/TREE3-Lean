import Tree3.Compress

namespace Tree3
open RT Binary Comb Grid

namespace Arms
structure Arm where
  top : RT
  mid : RT
  bot : RT
  ht : sz top = 3
  hm : sz mid = 2
  hb : sz bot = 1
  em : Emb mid top
  eb : Emb bot mid

theorem arm_of_three {a : RT} (h : sz a = 3) : ∃ A : Arm, A.top = a := by
  obtain ⟨b,be,bs⟩ := drop_one (t := a) (by omega)
  obtain ⟨d,de,ds⟩ := drop_one (t := b) (by omega)
  exact ⟨⟨a,b,d,h,by omega,by omega,be,de⟩,rfl⟩

variable {c : Color} {s : Nat} {t : RT}

def arms (A : Arm) (k : Nat) (p : Pair) :=
  List.replicate k A.top ++ List.replicate p.1 A.mid ++ List.replicate (p.2+5) A.bot
def make (A : Arm) (c : Color) (k : Nat) (p : Pair) := node c (arms A k p)

theorem parts (A : Arm) (k : Nat) (p : Pair) {u : RT} (h : u ∈ arms A k p) :
    Emb u A.top := by
  simp only [arms,List.mem_append,List.mem_replicate] at h
  rcases h with (⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩
  · exact .refl _
  · exact A.em
  · exact A.eb.trans A.em

theorem arms_len (A : Arm) (k : Nat) (p : Pair) : (arms A k p).length = k+p.1+(p.2+5) := by
  simp [arms,Nat.add_assoc]

theorem make_cost (A : Arm) (c : Color) (k : Nat) (p : Pair) :
    sz (make A c k p) = 3*k+2*p.1+p.2+6 := by
  have sum (m : Nat) (x : RT) : ((List.replicate m x).map sz).sum = m*sz x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ,List.map_cons,List.sum_cons,ih,Nat.succ_mul,Nat.add_comm]
  rw [make,sz,forest_sum]
  simp only [arms,List.map_append,List.sum_append,sum,A.ht,A.hm,A.hb]
  omega

private theorem abundance (k : Nat) {u v : List RT} (e : Matches Emb u v) :
    (u.map (fun t => if k ≤ sz t then 1 else 0)).sum ≤
    (v.map (fun t => if k ≤ sz t then 1 else 0)).sum := by
  obtain ⟨f,inj,sub⟩ := e
  apply slot_sum f inj
  intro i
  have h := (sub i).size_le
  split <;> split <;> omega

theorem make_order (A : Arm) {i j : Nat} {p q : Pair}
    (e : Emb (make A c i p) (make A c j q)) :
    i ≤ j ∧ i+p.1 ≤ j+q.1 ∧ i+p.1+p.2 ≤ j+q.1+q.2 := by
  rcases Emb.node_iff.mp e with ⟨t,ht,he⟩|⟨_,m⟩
  · have h := he.trans (parts A j q ht)
    have bad : sz (make A c i p) ≤ sz A.top := h.size_le
    rw [make_cost,A.ht] at bad; omega
  · have high := abundance 3 m
    have mid := abundance 2 m
    obtain ⟨f,inj,_⟩ := m
    have len := slot_length f inj
    have counts (k n : Nat) (x : RT) :
        ((List.replicate n x).map (fun t => if k ≤ sz t then 1 else 0)).sum =
          if k ≤ sz x then n else 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.replicate_succ,List.map_cons,List.sum_cons,ih]
        split <;> omega
    simp only [arms,List.map_append,List.sum_append,counts,A.ht,A.hm,A.hb] at high mid
    rw [arms_len,arms_len] at len
    simp at high mid; omega

theorem make_out (A : Arm) (c γ : Color) (k : Nat) (p : Pair) :
    ¬ Pure γ (make A c k p) := by
  rintro ⟨n,h⟩
  induction n with
  | zero =>
    have hs := h.size_le
    rw [make_cost,show sz (perfect γ 0) = 1 by rfl] at hs; omega
  | succ n ih =>
    rcases Emb.node_iff.mp h with ⟨x,hx,ex⟩|⟨_,f,hf,_⟩
    · simp at hx; subst x; exact ih ex
    · have len := slot_length f hf
      rw [arms_len] at len; simp at len; omega

theorem make_fits (A : Arm) (c : Color) (s k : Nat) (p : Pair) :
    Fits s (make A c k p) (node c (List.replicate s A.top)) := by
  intro u hu e
  have pos := sz_pos u
  cases u with
  | node d l =>
    rcases Emb.node_iff.mp e with ⟨x,hx,ex⟩|⟨rfl,f,hf,sub⟩
    · exact .down (show A.top ∈ List.replicate s A.top from
        List.mem_replicate.mpr ⟨by omega,rfl⟩) (ex.trans (parts _ _ _ hx))
    · have len := length_le_size l
      rw [sz] at hu
      let g : Fin l.length → Fin (List.replicate s A.top).length :=
        fun i => ⟨i.val,by rw [List.length_replicate]; omega⟩
      refine .root g (fun _ _ he => Fin.ext (congrArg Fin.val he : (g _).val = (g _).val)) ?_
      intro i
      rw [List.get_eq_getElem (l := List.replicate s A.top),List.getElem_replicate]
      exact (sub i).trans (parts _ _ _ (List.get_mem _ _))

theorem triple (γ : Color) (A : Arm) (h : Emb (node c (List.replicate s A.top)) t) :
    TripleAt s (fun z => ¬ Pure γ z) t := by
  have fam (i : Nat) (hi : i ≤ 1) : Family s (fun z => ¬ Pure γ z) t (make A c i) := by
    refine ⟨make_out A c γ i,?_,?_,?_⟩
    · intro p; rw [make_cost]; omega
    · intro p q bad e; have := make_order A e; omega
    · intro p z hz e; exact (make_fits A c s i p _ hz e).trans h
  exact ⟨_,_,fam 1 (by decide),fam 0 (by decide),fun _ _ e => by have := make_order A e; omega⟩

end Arms
end Tree3

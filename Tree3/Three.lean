import Tree3.Bounds
namespace Tree3.Comb
open Grid
variable {c : Color} {x y : Pt} {i j : Nat}

def three (c : Color) (i : Nat) (x : Pt) := wrap c i (fork c (two c x))

theorem size_three (c : Color) (i : Nat) (x : Pt) : sz (three c i x) = 7+i+vol x := by
  rw [three,size_wrap,size_fork,size_two]; omega

theorem three_iff : Emb (three c i x) (three c j y) ↔ i ≤ j ∧ Dom x y := by
  have hb : Emb (leaf c) (two c y) :=
    (leaf_node _ _).trans (sub_wrap c (y 0) (fork c (one c (y 1,y 2))))
  have no : ¬ Emb (fork c (two c x)) (two c y) :=
    fun h => two_one (fork_cancel (one_leaf c (y 1,y 2)) (fork_wrap (i := y 0) h))
  rw [three,three,cancel_gap hb no,two_iff]

theorem layer3 (c : Color) {p i : Nat} (hp : 7+i ≤ p) :
    ∃ l, Run sz Emb p l ∧ (∀ t ∈ l, ∃ z, t = three c i z) ∧
      p+l.length+3 = 7+i+tower (p-(7+i)+2) := by
  obtain ⟨l,hl,eq⟩ := lower3 hp
  refine ⟨l.map (three c i),hl.map _
    (by intro z _; rw [size_three]; exact Nat.le_refl _)
    (fun _ _ _ _ h => (three_iff.mp h).2),?_,by rw [List.length_map,eq]⟩
  intro t ht; obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht; exact ⟨z,rfl⟩

/-- Exactly the freedom used at the first monochromatic comb. -/
def FreeThree (N : Nat) (c : Color) (s : Nat) :=
  ∃ u, Run sz Emb 1 u ∧ s = 1+u.length ∧ s ≤ N ∧
    ∀ a ∈ u, ∀ i z, ¬ Emb a (three c i z)

theorem start_lower {N s : Nat} (h : IsTREE3 N) (free : FreeThree N c s)
    (hs : 8 ≤ s) : tower (tower (s-6)) < N+1 := by
  obtain ⟨u,hu,rfl,_,safe⟩ := free
  obtain ⟨l,hl,ml,el⟩ := layer3 c (i := 1) hs
  obtain ⟨t,ht,mt,et⟩ := layer3 c (i := 0) (p := 1+u.length+l.length) (by omega)
  have run : Run sz Emb (1+u.length) (l++t) := hl.append ht (by
    intro a ha b hb e
    obtain ⟨x,rfl⟩ := ml a ha
    obtain ⟨y,rfl⟩ := mt b hb
    have := (three_iff.mp e).1
    omega)
  have both := hu.append run (by
    intro a ha b hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨x,rfl⟩ := ml b hb; exact safe a ha 1 x
    · obtain ⟨x,rfl⟩ := mt b hb; exact safe a ha 0 x)
  have upper := h.bound both
  rw [List.length_append,List.length_append] at upper
  rw [show 1+u.length-(7+1)+2 = 1+u.length-6 by omega] at el
  rw [show 1+u.length+l.length-(7+0)+2 = tower (1+u.length-6) by omega] at et
  omega
end Tree3.Comb

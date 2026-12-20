import Phi.Fixed
namespace Phi
open T Classical
variable {a b c : T} {n : Nat}

theorem V_lt : V < B := high_lt (by decide)
theorem sum_Λ : Λ = B ⊞ V := by rw [Λ,φω_eq,φω_eq]
theorem Λ_nf : NF Λ := by rw [sum_Λ]; exact (NF.high _).add (.high _)

theorem lead (ha : NF a) (ne : a ≠ Z) :
    ∃ b c, NF b ∧ Atom b ∧ NF c ∧ a = b ⊞ c ∧ ∀ t ∈ parts c, t ≤ b := by
  have o := ha.ordered
  have u := ha.unpack
  cases e : parts a with
  | nil => exact (ha.parts_ne ne e).elim
  | cons b l =>
    rw [e] at o u
    have h := o.head
    have k := o.tail.out
    refine ⟨b,_,h.1,h.2,k.1,?_,by rw [k.2]; exact o.low⟩
    unfold add
    rw [h.2.parts,k.2,List.singleton_append,sort_eq o.1,u]

theorem interval (ha : NF a) (le : a ≤ Λ) (hi : B ≤ a) :
    ∃ b, NF b ∧ b ≤ V ∧ a = B ⊞ b := by
  have ne : a ≠ Z := fun h => nlt hi (h.symm ▸ Z_lt (.high _))
  obtain ⟨t,u,n,p,g,rfl,bound⟩ := lead ha ne
  have lo : B ≤ t := by
    apply le_nlt
    intro l
    apply nlt hi
    apply pack_lt (.high _)
    intro x m
    rcases List.mem_append.mp ((sort_perm _).subset m) with v|v
    · rw [p.parts] at v
      rw [List.mem_singleton.mp v]; exact l
    · exact le_lt (bound _ v) l
  have up : t ≤ B := by
    apply le_nlt
    intro k
    have lt : Λ < t := by
      rw [Λ_sum,φω_eq,φω_eq]
      exact plus_lt p k (lt_trans V_lt k)
    exact nlt (trans (le_add n g) le) lt
  have e := eq_of_le up lo
  subst t
  rw [sum_Λ] at le
  exact ⟨_,g,add_cancel n g (.high _) le,rfl⟩

theorem v_le_B (e : a ≤ V) : a ≤ B := .inl (le_lt e V_lt)

theorem shift_lt (ha : NF a) (e : a ≠ Z) : B < B ⊞ a := by
  have p := add_left_lt (NF.high 3) NF.zero ha (ha.pos e)
  rw [(NF.high _).addZ] at p
  exact p

theorem shift_next (ha : NF a) : next (B ⊞ a) = B ⊞ next a :=
  assoc (.high _) ha .unit

theorem shift_le (ha : NF a) (e : a ≤ V) : B ⊞ a ≤ Λ := by
  rw [sum_Λ]
  exact add_le_left (.high _) ha (.high _) e

theorem shift_lim (ha : NF a) (e : a ≤ V) (h : Lim a) : Lim (B ⊞ a) := by
  have hi := shift_lt ha h.1
  refine ⟨fun z => nlt NF.zero.zle (lt_trans (Z_lt (.high _)) (z ▸ hi)),?_⟩
  rintro ⟨t,ht,k⟩
  have p := shift_le ha e
  rw [k] at hi p
  have lo : B ≤ t := le_nlt (fun l => nlt (next_le ht (.high _) l) hi)
  obtain ⟨b,hb,_,rfl⟩ := interval ht (.inl (lt_le ht.lt_next p)) lo
  rw [shift_next hb] at k
  exact h.2 ⟨b,hb,eq_of_le (add_cancel (.high _) ha hb.next (.inr k))
    (add_cancel (.high _) hb.next ha (.inr k.symm))⟩

theorem Λ_lim : Lim Λ := by rw [sum_Λ]; exact shift_lim (.high _) (refl _) (lim_S _)

noncomputable def fundamental (a : T) (n : Nat) : T :=
  if B < a then B ⊞ fs true (pack (parts a).tail) n else fs false a n

theorem fundamental_shift (ha : NF a) (e : a ≤ V) (ne : a ≠ Z) (n) :
    fundamental (B ⊞ a) n = B ⊞ fs true a n := by
  rw [fundamental,if_pos (shift_lt ha ne),head_sum (.high _) (.high _) ha (v_le_B e)]
  simp [ha.unpack]

theorem fundamental_Λ (n) : fundamental Λ n = φω 3 ⊞ φ (unit :: List.replicate n Z) := by
  rw [sum_Λ,fundamental_shift (.high _) (refl _) (Atom.high _).ne,
      fs,if_pos (by exact ⟨rfl,rfl⟩),diag_eval,φω_eq]; rfl

theorem full_spec (ha : NF a) (e : a ≤ Λ) (h : Lim a) (n) :
    NF (fundamental a n) ∧ fundamental a n < a ∧
    fundamental a n < fundamental a (n+1) ∧
    ∀ b, NF b → b < a → ∃ i, b < fundamental a i := by
  rcases le_cases a B with k|hi
  · have eq (i) : fundamental a i = fs false a i := if_neg (nlt k)
    simp only [eq]
    have g := fs_spec false ha h n
    exact ⟨g.1,g.2.1,fs_strict _ ha h _,fun _ hb p => fs_cofinal _ ha h hb p⟩
  obtain ⟨t,ht,r,rfl⟩ := interval ha e (.inl hi)
  have l : Lim t := by
    refine ⟨?_,?_⟩
    · rintro rfl; rw [(NF.high _).addZ] at hi; exact irrefl _ hi
    · rintro ⟨b,hb,rfl⟩
      exact h.2 ⟨_,(NF.high _).add hb,(shift_next hb).symm⟩
  simp only [fundamental_shift ht r l.1]
  have g := fs_spec true ht l n
  refine ⟨(NF.high _).add g.1,add_left_lt (.high _) g.1 ht g.2.1,
    add_left_lt (.high _) g.1 (fs_spec true ht l _).1 (fs_strict _ ht l _),?_⟩
  intro b hb p
  rcases le_cases B b with k|k
  · obtain ⟨u,hu,_,rfl⟩ := interval hb (.inl (lt_le p e)) k
    have d : u < t := lt_nle (fun y => nlt (add_le_left (.high _) ht hu y) p)
    obtain ⟨i,q⟩ := fs_cofinal true ht l hu d
    exact ⟨_,add_left_lt (.high _) hu (fs_spec true ht l i).1 q⟩
  exact ⟨n,lt_le k (le_add (.high _) g.1)⟩

theorem f_low (ha : NF a) (e : a ≤ B) : f a = F a := by
  rcases e with l|rfl
  · exact f_small ha l
  have p := f_shift NF.zero (NF.high 3).zle
  rw [(NF.high _).addZ,G_zero] at p
  exact p

theorem f_zero (n) : f Z n = n+1 := by rw [f_low .zero (NF.high 3).zle,F,hier_zero]

theorem f_succ (ha : NF a) (e : next a ≤ Λ) (n) :
    f (next a) n = iter (f a) (n+1) n := by
  rcases le_cases B a with k|k
  · obtain ⟨t,ht,_,rfl⟩ := interval ha (.inl (lt_le ha.lt_next e)) k
    rw [shift_next ht,sum_Λ] at e
    have p := add_cancel (NF.high 3) ht.next (.high _) e
    rw [shift_next ht,f_shift ht.next (v_le_B p),f_shift ht (v_le_B (.inl (lt_le ht.lt_next p))),
      G,hier_succ _ _ ht]
  rw [f_low ha.next (next_le ha (.high _) k),f_small ha k,F,hier_succ _ _ ha]

theorem f_lim (ha : NF a) (e : a ≤ Λ) (h : Lim a) (n) :
    f a n = f (fundamental a n) n := by
  rcases le_cases a B with k|hi
  · have g := fs_spec false ha h n
    rw [fundamental,if_neg (nlt k),f_low ha k,f_small g.1 (lt_le g.2.1 k),F,hier_lim _ _ ha h]
  obtain ⟨t,ht,r,rfl⟩ := interval ha e (.inl hi)
  have l : Lim t := by
    refine ⟨?_,?_⟩
    · rintro rfl; rw [(NF.high _).addZ] at hi; exact irrefl _ hi
    · rintro ⟨b,hb,rfl⟩
      exact h.2 ⟨_,(NF.high _).add hb,(shift_next hb).symm⟩
  have g := fs_spec true ht l n
  rw [fundamental_shift ht r l.1,f_shift ht (v_le_B r),
    f_shift g.1 (v_le_B (.inl (lt_le g.2.1 r))),G,hier_lim _ _ ht l]

end Phi

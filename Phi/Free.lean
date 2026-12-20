import Phi.Residual
namespace Phi
open Classical Tree3 RT Binary Position
variable {c : Color} {a : T} {P Q : RT → Prop} {j w u n : Nat} {l k : List RT}

/-- One possible failed comparison with a free root. The matched children
become recursive positions. The rest form a bag of data. -/
noncomputable def failure (c : Color) (j : Nat) (h : Rate Tree P a w) : Slot where
  k := j
  X := Forest
  P := All P
  rank := mf a
  w := w+1
  good := h.bag
  E t d l := ∃ k, t = node c k ∧ k.Perm (l++d) ∧ l.length = j
  arity := by rintro _ _ _ ⟨_,_,_,e⟩; exact e
  cost := by
    rintro _ d l ⟨k,rfl,p,_⟩
    change 1+forestSize d+forestSize l ≤ sz _
    rw [sz,perm_forest p]; omega
  down := by
    rintro _ d l ⟨k,rfl,p,_⟩ t m
    exact below (p.symm.subset (List.mem_append_left _ m))
  root := by
    rintro _ _ _ _ _ _ ⟨k,rfl,p,_⟩ ⟨k',rfl,q,_⟩ e f
    exact (perm_emb c p).trans ((root_emb (f.matching.append e)).trans (perm_emb c q.symm))

def Restricted (P : RT → Prop) (c : Color) :=
  ∀ k, P (node c k) → All P k

theorem Restricted.cut {x} (h : Restricted P c) : Restricted (Tree.cut P x) c :=
  fun k t a m => ⟨h k t.1 a m,fun e => t.2 (Emb.down m e)⟩

def charges (pay : RT → Nat) : List RT → Nat
  | [] => 0
  | x::l => (pay x+2) + charges pay l

theorem fixed_charges (w : Nat) (l) : charges (fun _ => w) l = l.length*(w+2) := by
  induction l with
  | nil => simp [charges]
  | cons t l ih => rw [charges,ih,List.length_cons,Nat.succ_mul]; omega

theorem fails_under {cap : T} (pay : RT → Nat) (closed : ∀ {a}, NF a → a < cap → mf a < cap)
    (c : Color) (incl : ∀ t, P t → Q t) (sub : ∀ t ∈ l, Reduced Tree (Tree.cut Q t) cap (pay t)) (i) :
    ∃ R, load R ≤ charges pay l ∧
      (∀ s ∈ R, s.k < i+l.length ∧ s.rank < cap) ∧
      ∀ ys, All P ys → ¬ Matches Emb l ys →
      ∀ zs : List RT, zs.length = i → All P zs →
      ∀ k : List RT, k.Perm (zs++ys) → ∃ s ∈ R, Uses P (node c k) s := by
  induction l generalizing i with
  | nil =>
    refine ⟨[],by simp [load,charges],by simp,?_⟩
    exact fun _ _ bad => (bad (Matches.nil _)).elim
  | cons x l ih =>
    obtain ⟨a,v,hv,cost,h⟩ := sub x List.mem_cons_self
    obtain ⟨R,k,g,r⟩ := ih (fun _ m => sub _ (List.mem_cons_of_mem _ m)) (i+1)
    refine ⟨failure c i h::R,?_,?_,?_⟩
    · rw [load,charges]
      change 1+(v+1)+_ ≤ _
      omega
    · intro s m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨by change i < _; rw [List.length_cons]; omega,closed h.nf hv⟩
      · have e := g _ m
        rw [List.length_cons]
        exact ⟨by have := e.1; omega,e.2⟩
    · intro ys py bad zs len good ts pm
      by_cases ex : ∃ y ∈ ys, Emb x y
      · obtain ⟨y,m,e⟩ := ex
        obtain ⟨vs,p⟩ := pop m
        have ps := all_cons (all_perm p py)
        have miss : ¬ Matches Emb l vs :=
          fun u => bad ((Matches.cons e u).whole (perm_matches p.symm))
        have q : ts.Perm ((zs++[y])++vs) := by
          rw [List.append_assoc]; exact pm.trans (p.append_left zs)
        obtain ⟨s,m',ok⟩ := r vs ps.2 miss (zs++[y]) (by simp [len]) (by
          intro t a
          rcases List.mem_append.mp a with b|b
          · exact good _ b
          · rw [List.mem_singleton.mp b]
            exact ps.1) _ q
        exact ⟨s,List.mem_cons_of_mem _ m',ok⟩
      · refine ⟨_,List.mem_cons_self,ys,zs,?_,good,ts,rfl,pm,len⟩
        exact fun y m => ⟨incl _ (py _ m),fun e => ex ⟨_,m,e⟩⟩


def Covers (c : Color) (P : RT → Prop) (L : List Slot) (n : Nat) :=
  (∀ s ∈ L, s.k = 0 ∧ s.rank < S n) ∧
  ∀ t, P t → color t ≠ c → ∃ s ∈ L, ∃ d, s.P d ∧ s.E t d []

theorem free_residual {L : List Slot}
    (cls : Restricted P c) (base : Covers c P L n)
    (sub : ∀ t ∈ l, Reduced Tree (Tree.cut P t) (S n) w) :
    Reduced Tree (Tree.cut P (node c l)) (S n)
      ((l.length+2)*(load L+l.length*(w+2)+1)) := by
  obtain ⟨R,h,g,f⟩ := fails_under (cap := S n) (fun _ => w)
    (fun {a} h e => (Small.mf (show Small n a from ⟨h,e⟩)).lt) c
    (P := Tree.cut P (node c l)) (fun _ m => m.1) sub 0
  rw [fixed_charges] at h
  have k : ∀ s ∈ L++R, s.k ≤ l.length ∧ s.rank < S n := by
    intro s m
    rcases List.mem_append.mp m with m|m
    · exact ⟨by rw [(base.1 _ m).1]; omega,(base.1 _ m).2⟩
    · have a := g _ m
      exact ⟨by have := a.1; omega,a.2⟩
  have b : Builds (Tree.cut P (node c l)) (L++R) := by
    rintro t ht
    by_cases e : color t = c
    · cases t with
      | node d ys =>
        change d = c at e
        subst d
        obtain ⟨s,m,u⟩ := f ys (cls.cut ys ht) (fun p => ht.2 (root_emb p))
          [] rfl (by simp [All]) ys (.refl _)
        exact ⟨s,List.mem_append_right _ m,u⟩
    · obtain ⟨s,m,d,v,p⟩ := base.2 _ ht.1 e
      exact ⟨s,List.mem_append_left _ m,d,[],v,by simp [All],p⟩
  refine ⟨_,_,vr_small l.length (fun _ m => (k _ m).2),?_,
    scheme (n := l.length) (fun _ m => Nat.le_succ_of_le (k _ m).1) b⟩
  apply Nat.le_trans (vw_bound _ _)
  rw [load_add]
  exact Nat.mul_le_mul_left _ (by omega)

abbrev Token : Space := ⟨Unit,fun _ _ => True,fun _ => 0⟩
def atomSlot (Q : RT → Prop) (h : ∀ x, Q x → ∀ y, Q y → Emb x y) : Slot where
  k := 0
  X := Token
  P := fun _ => True
  rank := unit
  w := 1
  good := point (by intros; trivial)
  E t _ l := Q t ∧ l = []
  arity := fun e => by rw [e.2]; rfl
  cost := fun {a _ _} e => by rw [e.2]; exact sz_pos a
  down := fun e => by simp [e.2]
  root := fun x y _ _ => h _ x.1 _ y.1

structure Labels (c : Color) (P : RT → Prop) (j : Nat) where
  id : RT → Nat
  bound : ∀ t, P t → color t ≠ c → id t < j
  back : ∀ x, P x → color x ≠ c → ∀ y, P y → color y ≠ c → id x = id y → Emb x y

theorem Labels.slots (h : Labels c P j) (n) :
    ∃ L, load L = 2*j ∧ Covers c P L n := by
  suffices ∀ i, ∃ L, load L = 2*i ∧ (∀ s ∈ L, s.k = 0 ∧ s.rank < S n) ∧
      ∀ t, P t → color t ≠ c → h.id t < i → ∃ s ∈ L, ∃ d, s.P d ∧ s.E t d [] by
    obtain ⟨L,e,v,p⟩ := this j
    exact ⟨L,e,v,fun t m l => p _ m l (h.bound _ m l)⟩
  intro i
  induction i with
  | zero => exact ⟨[],by simp [load],by simp,by simp⟩
  | succ i ih =>
    obtain ⟨L,e,v,p⟩ := ih
    let s := atomSlot (fun t => P t ∧ color t ≠ c ∧ h.id t = i)
      (fun x m y k => h.back _ m.1 m.2.1 _ k.1 k.2.1 (m.2.2.trans k.2.2.symm))
    refine ⟨s::L,?_,?_,?_⟩
    · rw [load,e]; change 1+1+2*i = _; omega
    · intro f m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨rfl,op_high (by simp [Z_lt (Atom.high _)])⟩
      · exact v _ m
    · intro t pt ne lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with k|k
      · obtain ⟨x,m,q⟩ := p _ pt ne k
        exact ⟨_,List.mem_cons_of_mem _ m,q⟩
      · exact ⟨s,List.mem_cons_self,(),trivial,⟨pt,ne,k⟩,rfl⟩

def Labels.remove (h : Labels c P j) {x : RT} (m : P x) (e : color x ≠ c) :
    Labels c (Tree.cut P x) (j-1) where
  id t := if h.id t < h.id x then h.id t else h.id t-1
  bound := by
    rintro t ⟨pt,bad⟩ ne
    have a := h.bound x m e
    have b := h.bound t pt ne
    have p : h.id x ≠ h.id t := fun eq => bad (h.back _ m e _ pt ne eq)
    split <;> omega
  back := by
    rintro t ⟨pt,bad⟩ ne v ⟨pv,nv⟩ nv' eq
    have a : h.id x ≠ h.id t := fun p => bad (h.back _ m e _ pt ne p)
    have b : h.id x ≠ h.id v := fun p => nv (h.back _ m e _ pv nv' p)
    apply h.back _ pt ne _ pv nv'
    split at eq <;> split at eq <;> omega

def uw (j : Nat) := 2+3*j

theorem free_pay {i v : Nat} (p : u ≤ i) (q : v ≤ i) :
    (u+2)*(v+u*(overhead i+2)+1) ≤ overhead (i+1) := by
  apply poly_pay
  have b := overhead_big i
  have f := Nat.mul_le_mul (show u ≤ i+2 by omega)
    (show overhead i+2 ≤ 2*(1+overhead i) by omega)
  rw [Nat.mul_left_comm] at f
  have := Nat.le_mul_of_pos_left (1+overhead i) (show 0 < i+2 by omega)
  apply Nat.le_trans (Nat.mul_le_mul (show u+2 ≤ i+2 by omega)
    (show v+u*(overhead i+2)+1 ≤ 5*((i+2)*(1+overhead i)) by omega))
  rw [Nat.mul_left_comm,← Nat.mul_assoc (i+2),← Nat.mul_assoc,← Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem Labels.rate (h : Labels c P j) (cls : Restricted P c) : Rate Tree P (S j) (uw j) := by
  induction j using Nat.strongRecOn generalizing P with
  | ind j ih =>
    refine rate_iff.mpr ⟨⟨.high _,by unfold uw; omega,by rw [wt_S]; unfold uw; omega⟩,?_⟩
    intro t
    induction t using (measure sz).wf.induction with
    | h t recs =>
      intro pt
      by_cases e : color t = c
      · cases t with
        | node d l =>
          change d = c at e
          subst d
          obtain ⟨L,k,v⟩ := h.slots j
          let i := uw j + forestSize l
          have sub (a) (m : a ∈ l) : Reduced Tree (Tree.cut P a) (S j) (overhead i) := by
            have lt := child_lt (x := a) (y := node c l) m
            obtain ⟨b,w,f,g,r⟩ := recs a lt (cls _ pt _ m)
            rw [sz] at lt
            exact ⟨b,w,f,Nat.le_trans g (overhead_mono (by change uw j+sz a ≤ i; unfold i; omega)),r⟩
          obtain ⟨b,w,f,g,r⟩ := free_residual cls v sub
          have a := length_le_size l
          have p := free_pay (i := i) (u := l.length) (v := load L)
            (by unfold i; omega) (by unfold i uw; omega)
          have eq : uw j + Tree.cost (node c l) = i+1 := by
            change uw j + sz _ = _
            rw [sz]; unfold i; omega
          exact ⟨_,_,f,Nat.le_trans g (by rw [eq]; exact p),r⟩
      · have v := h.bound t pt e
        have p : j-1 < j := by omega
        refine ⟨_,_,high_lt p,?_,ih _ p (h.remove pt e) cls.cut⟩
        have := overhead_big (uw j+Tree.cost t)
        unfold uw at *
        omega

def plainLabels (c : Color) (p : ∀ t, P t → color t = c) : Labels c P 0 where
  id _ := 0
  bound := fun _ m e => (e (p _ m)).elim
  back := fun _ m e => (e (p _ m)).elim

end Phi

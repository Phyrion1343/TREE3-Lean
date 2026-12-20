import Phi.WeakSpec
import Phi.WeakUpper

/-! From valid child-slot paths to lists of addresses.
Only reflection is required for the upper bound. -/
namespace Phi.Address
open Tree3 Tree3.V Classical
variable {t s : RT} {x y : Tree3.V t} {u : Path} {c : Color}

def addr {t : RT} : Tree3.V t → Path
  | .root _ => []
  | .go i x => i.val :: addr x

def paths (t : RT) := (vertices t).map addr

theorem prefix_iff : Above (addr x) (addr y) ↔ Anc x y := by
  constructor
  · rintro ⟨w,e⟩
    induction x with
    | root => exact .top _
    | go i x ih =>
      cases y with
      | root => cases e
      | go j y =>
        obtain ⟨a,b⟩ := List.cons.inj e
        have h : i = j := Fin.ext a
        subst j
        exact .step (ih b)
  · intro h
    induction h with
    | top b => exact ⟨addr b,rfl⟩
    | step _ ih =>
      obtain ⟨w,e⟩ := ih
      exact ⟨w,congrArg (List.cons _) e⟩

theorem inj : Function.Injective (addr (t := t)) := by
  intro x y e
  exact Anc.antisymm (prefix_iff.mp (by rw [e]; exact ⟨[],List.append_nil _⟩))
    (prefix_iff.mp (by rw [e]; exact ⟨[],List.append_nil _⟩))

theorem closed (h : Above u (addr x)) : ∃ z : Tree3.V t, addr z = u := by
  obtain ⟨w,e⟩ := h
  induction x generalizing u with
  | root =>
    obtain ⟨a,_⟩ := List.append_eq_nil_iff.mp e
    exact ⟨.root _,a.symm⟩
  | @go t i x ih =>
    cases u with
    | nil => exact ⟨.root _,rfl⟩
    | cons b u =>
      obtain ⟨a,d⟩ := List.cons.inj e
      obtain ⟨z,rfl⟩ := ih d
      exact ⟨.go i z,congrArg (List.cons · (addr z)) a.symm⟩

theorem valid (t : RT) : Valid (paths t) := by
  have nd : (paths t).Nodup := by
    rw [paths,List.Nodup,List.pairwise_map]
    exact (nodup_vertices t).imp (fun ne eq => ne (inj eq))
  refine ⟨nd,List.mem_map.mpr ⟨_,mem_vertices (.root t),rfl⟩,?_⟩
  intro u v p e
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp p
  obtain ⟨z,rfl⟩ := closed e
  exact List.mem_map.mpr ⟨_,mem_vertices z,rfl⟩

theorem common {z : Tree3.V t} : Common (addr z) (addr x) (addr y) ↔ lca x y = z := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨u,v⟩ := lca_common x y
    exact Anc.antisymm (prefix_iff.mp (h _ (prefix_iff.mpr u) (prefix_iff.mpr v)))
      (lca_greatest (prefix_iff.mp a) (prefix_iff.mp b))
  · rintro rfl
    obtain ⟨u,v⟩ := lca_common x y
    refine ⟨prefix_iff.mpr u,prefix_iff.mpr v,?_⟩
    intro w m n
    obtain ⟨p,rfl⟩ := closed m
    exact prefix_iff.mpr (lca_greatest (prefix_iff.mp m) (prefix_iff.mp n))

def point (x : Tree3.V t) : Point (paths t) := ⟨addr x,List.mem_map.mpr ⟨x,mem_vertices _,rfl⟩⟩

theorem tag (h : Mono c t) (x : Tree3.V t) : label x = c := by
  induction x with
  | root => exact h.head
  | @go t i x ih =>
    apply ih
    cases t
    exact mono_closed _ _ h _ (Position.below (List.get_mem _ i))

theorem reflect (a : Mono c s) (b : Mono c t) (e : Copies (paths s) (paths t)) : Emb s t := by
  obtain ⟨f,h,g⟩ := e
  have existsV (x : Tree3.V s) : ∃ y : Tree3.V t, addr y = (f (point x)).val := by
    obtain ⟨y,_,p⟩ := List.mem_map.mp (f (point x)).property
    exact ⟨_,p⟩
  let k (x) := (existsV x).choose
  have eq (x) : addr (k x) = (f (point x)).val := (existsV x).choose_spec
  apply to_emb
  refine ⟨k,?_,fun x => (tag b _).trans (tag a _).symm,?_⟩
  · intro x y u
    apply inj
    have v := h _ _ (Subtype.ext ((eq x).symm.trans ((congrArg addr u).trans (eq y))))
    exact congrArg Subtype.val v
  · intro x y
    apply common.mp
    rw [eq,eq,eq]
    exact g _ _ _ (common.mpr rfl)

theorem upper {n : Nat} (bound : Upper n) : weak ≤ n := by
  obtain ⟨c,l,r,h,e⟩ := Finite.weak_spec.1
  rw [← e]
  apply bound l.length (fun i => paths (l.get i))
  · exact fun _ => valid _
  · intro i
    rw [paths,List.length_map,size_vertices,Nat.add_comm]
    exact (Run.iff_indices.mp r).1 i.val i.isLt
  · intro i j lt copies
    exact List.pairwise_iff_getElem.mp r.pairwise i.val j.val i.isLt j.isLt lt
      (reflect (h _ (List.get_mem _ _)) (h _ (List.get_mem _ _)) copies)

end Phi.Address

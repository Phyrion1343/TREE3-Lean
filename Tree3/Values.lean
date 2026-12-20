import Tree3.Counts

namespace Tree3.Measure
open RT Comb

abbrev Nums := List Nat
def units (a : Nums) := a.sum + a.length
def hits (a : Nums) (k : Nat) := (a.map (fun x => bit (k ≤ x))).sum

@[simp] theorem units_nil : units [] = 0 := rfl
@[simp] theorem hits_nil (k) : hits [] k = 0 := rfl
@[simp] theorem units_cons (x a) : units (x::a) = (x+1) + units a := by
  simp [units]; omega
@[simp] theorem hits_cons (x a k) : hits (x::a) k = bit (k ≤ x) + hits a k := rfl
@[simp] theorem units_add (a b) : units (a++b) = units a + units b := by
  simp [units]; omega
@[simp] theorem hits_add (a b k) : hits (a++b) k = hits a k + hits b k := by simp [hits]

structure Dim where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq

structure Vec where
  x : Nums
  y : Nums
  z : Nums

def Dim.n (d : Dim) := d.x+d.y+d.z
def Vec.dim (v : Vec) : Dim := ⟨v.x.length,v.y.length,v.z.length⟩
def Vec.cost (v : Vec) := 200*units v.x + 100*units v.y + 100*units v.z
def Vec.high (v : Vec) (k : Nat) := hits v.x k
def Vec.low (v : Vec) (k : Nat) := 12*units v.x + hits v.y k
def Vec.path (v : Vec) (k : Nat) := 100*units v.x + hits v.z k
instance : Add Dim := ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩⟩
instance : Add Vec := ⟨fun a b => ⟨a.x++b.x,a.y++b.y,a.z++b.z⟩⟩
instance : OfNat Vec 0 := ⟨⟨[],[],[]⟩⟩
instance : OfNat Dim 0 := ⟨⟨0,0,0⟩⟩

@[simp] theorem Dim.add_n (a b : Dim) : (a+b).n = a.n+b.n := by
  change (a.x+b.x)+(a.y+b.y)+(a.z+b.z) = _
  unfold Dim.n; omega
@[simp] theorem Vec.add_cost (a b : Vec) : (a+b).cost = a.cost+b.cost := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).cost = _
  simp [Vec.cost]; omega
@[simp] theorem Vec.add_high (a b : Vec) (k) : (a+b).high k = a.high k+b.high k :=
  hits_add _ _ k
@[simp] theorem Vec.add_low (a b : Vec) (k) : (a+b).low k = a.low k+b.low k := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).low k = _
  simp [Vec.low]; omega
@[simp] theorem Vec.add_path (a b : Vec) (k) : (a+b).path k = a.path k+b.path k := by
  change (Vec.mk (a.x++b.x) (a.y++b.y) (a.z++b.z)).path k = _
  simp [Vec.path]; omega

theorem Vec.split {v : Vec} {d e : Dim} (h : v.dim = d+e) :
    ∃ a b : Vec, v = a+b ∧ a.dim = d ∧ b.dim = e := by
  cases v with
  | mk x y z =>
    change Dim.mk _ _ _ = Dim.mk (d.x+e.x) (d.y+e.y) (d.z+e.z) at h
    simp only [Dim.mk.injEq] at h
    refine ⟨⟨x.take d.x,y.take d.y,z.take d.z⟩,⟨x.drop d.x,y.drop d.y,z.drop d.z⟩,?_,?_,?_⟩
    · simp [HAdd.hAdd,Add.add]
    · simp [Vec.dim,h.1,h.2.1,h.2.2]
    · simp [Vec.dim,h.1,h.2.1,h.2.2]

theorem Vec.zero {v : Vec} (e : v.dim = 0) : v = 0 := by
  cases v
  change Dim.mk _ _ _ = Dim.mk 0 0 0 at e
  simp at e
  obtain ⟨rfl,rfl,rfl⟩ := e; rfl

/-- The fixed top segment may coalesce with short incoming segments.
A distinct incoming color is separated even for an unbounded prefix. -/
structure Score (v : Vec) (b base : Nat) (head : Option Color) (t : RT) : Prop where
  size : sz t ≤ b + v.cost
  hi : ∀ k, total 2 k t = v.high k
  lo : ∀ k, total 1 k t = v.low k
  unary : ∀ k c n, (n+b < 100 ∨ head ≠ some c) →
    lines k c n t = base + v.path k + (if head = some c then 0 else pay k n)

variable {t : RT} {v : Vec} {b u : Nat} {h : Option Color}

theorem Score.relax {B : Nat} (s : Score v b u h t) (le : b ≤ B) :
    Score v B u h t :=
  ⟨by have := s.size; omega,s.hi,s.lo,fun k c n h' => s.unary k c n (h'.imp_left (by omega))⟩

theorem Score.blank (s : Score v b u h t) (small : b < 100) (k) :
    lines k 0 0 t = u + v.path k := by
  simp [s.unary k 0 0 (.inl (by omega))]

theorem lines_wrap (c d : Color) (k n m) (t : RT) :
    lines k c n (wrap d (m+1) t) =
    (if c = d then 0 else pay k n) +
      lines k d ((if c = d then n else 0) + (m+1)) t := by
  induction m generalizing c n with
  | zero => rw [wrap,lines_up,wrap]; split <;> simp
  | succ m ih =>
    rw [wrap,lines_up,ih]
    split <;> simp [Nat.add_assoc,show 1 + (m+1) = m+2 by omega]

theorem Score.fixed (s : Score v b u h t) (c : Color) {m : Nat} (pos : 0 < m)
    (small : b+m < 100) :
    Score v (b+m) (u + if h = some c then 0 else 1) (some c) (wrap c m t) := by
  refine ⟨by rw [size_wrap]; have := s.size; omega,fun k => by rw [total_wrap,s.hi],
    fun k => by rw [total_wrap,s.lo],?_⟩
  intro k d n hn
  cases m with
  | zero => omega
  | succ m =>
    rw [lines_wrap]
    have bound : ((if d = c then n else 0) + (m+1)) + b < 100 := by
      split
      · next e => subst d; simp at hn; omega
      · omega
    rw [s.unary _ _ _ (.inl bound)]
    have e : pay k ((if d = c then n else 0) + (m+1)) = 1 := by
      generalize (if d = c then n else 0) = q at bound ⊢
      unfold pay bit; (repeat first | omega | split)
    rw [e]
    by_cases eq : d = c <;> simp [eq,Ne.symm] <;> split <;> omega

def Vec.run (m : Nat) (v : Vec) : Vec := ⟨v.x,v.y,m::v.z⟩
theorem Score.active (s : Score v b u h t) (c : Color) (m : Nat) (sep : h ≠ some c) :
    Score (v.run m) b (u+1) (some c) (wrap c (100*(m+1)) t) := by
  refine ⟨?_,fun k => by rw [total_wrap,s.hi]; rfl,fun k => by rw [total_wrap,s.lo]; rfl,?_⟩
  · rw [size_wrap]
    have := s.size
    simp [Vec.run,Vec.cost] at this ⊢; omega
  intro k d n hn
  rw [show 100*(m+1) = 100*m+99+1 by omega,lines_wrap,s.unary _ _ _ (.inr sep),if_neg sep]
  have bound : (if d = c then n else 0) < 100 := by
    split
    · next e => subst d; simp at hn; omega
    · omega
  have e : pay k ((if d = c then n else 0) + (100*m+99+1)) = 1+bit (k ≤ m) := by
    generalize (if d = c then n else 0) = q at bound ⊢
    unfold pay bit; (repeat first | omega | split)
  rw [e]
  by_cases eq : d = c <;> simp [eq,Ne.symm,Vec.run,Vec.path] <;> omega

end Tree3.Measure

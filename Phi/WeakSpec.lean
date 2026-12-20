import Std

/-! Shared statement for the optional weak-tree computation.
This interface uses only lists, membership and natural numbers. -/
namespace Phi.Address

abbrev Path := List Nat
def Above (u v : Path) := ∃ w, u ++ w = v
def Common (w u v : Path) :=
  Above w u ∧ Above w v ∧ ∀ z, Above z u → Above z v → Above z w
def Valid (l : List Path) :=
  l.Nodup ∧ [] ∈ l ∧ ∀ u v, v ∈ l → Above u v → u ∈ l
abbrev Point (l : List Path) := {x // x ∈ l}
def Copies (l m : List Path) :=
  ∃ f : Point l → Point m, (∀ u v, f u = f v → u = v) ∧
    ∀ w u v, Common w.val u.val v.val → Common (f w).val (f u).val (f v).val

def Upper (b : Nat) := ∀ (n : Nat) (L : Fin n → List Path),
  (∀ i, Valid (L i)) → (∀ i, (L i).length ≤ i.val+4) →
  (∀ i j, i < j → ¬ Copies (L i) (L j)) → n ≤ b

end Phi.Address

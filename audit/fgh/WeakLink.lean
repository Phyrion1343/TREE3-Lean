import Phi.WeakSpec
import OpeningProgress

/-! Optional check with Dstty/weak-tree3 at 615d64d95d5ed194f5f5c62c6621d34569d80c66.
Build with Lean 4.19.0, separately from the main Lean 4.33.1 library. -/
theorem address_upper_from_exact : Phi.Address.Upper 844424930131960 := by
  intro n L valid size bad
  let t (i : Fin n) : WeakTree3.RootedTree :=
    ⟨L i, (valid i).1, (valid i).2.1, (valid i).2.2⟩
  apply WeakTree3.tree3_exact.2 n
  refine ⟨t,size,?_⟩
  rintro i j e ⟨f,h,g⟩
  exact bad i j e ⟨f,h,g⟩

#check WeakTree3.tree3_exact
#check address_upper_from_exact
#print axioms WeakTree3.tree3_exact
#print axioms address_upper_from_exact

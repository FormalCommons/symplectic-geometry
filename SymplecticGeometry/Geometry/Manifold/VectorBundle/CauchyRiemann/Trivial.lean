/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic

/-!
# Locality of `∂` and `∂̄` on functions

For a smooth almost complex structure `j` on `M` and a function `f : M → F` into a complex normed
space, Tau Ceti's operators `j.delFunction f x` and `j.dbarFunction f x` are the `(1,0)`- and
`(0,1)`-parts of the differential `mvfderiv I f x`. Since the differential at `x` depends only on
the germ of `f` at `x` (`Filter.EventuallyEq.mvfderiv_eq`), so do both operators:

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_congr_of_eventuallyEq`,
* `TauCeti.SmoothAlmostComplexStructure.delFunction_congr_of_eventuallyEq`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open scoped Topology ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (j : SmoothAlmostComplexStructure I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : M → F} {x : M}

/-- `∂̄ f` at `x` depends only on the germ of `f` at `x`. -/
theorem dbarFunction_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    j.dbarFunction f x = j.dbarFunction g x := by
  rw [dbarFunction_eq_zeroOnePart, dbarFunction_eq_zeroOnePart, h.mvfderiv_eq]

/-- `∂ f` at `x` depends only on the germ of `f` at `x`. -/
theorem delFunction_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    j.delFunction f x = j.delFunction g x := by
  rw [delFunction_eq_sub, delFunction_eq_sub, h.mvfderiv_eq,
    j.dbarFunction_congr_of_eventuallyEq h]

end TauCeti.SmoothAlmostComplexStructure

end

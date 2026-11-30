/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
public import Mathlib.Topology.VectorBundle.Riemannian
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import SymplecticGeometry.LinearAlgebra.Complex.DominantLinearPart.Symplectic

/-!
# Complex functions whose `∂` dominates `∂bar`

Let `J` be a smooth almost complex structure on `M` and `f : M → ℂ` a function with
`‖∂bar f(y)‖ < ‖∂ f(y)‖` at a point `y`, the operator norms taken for a metric on `T_y M`. The
derivative of `f` at `y` is then onto, for any metric; and if `σ` is compatible with `J` and the
metric is `σ(·, J ·)`, then `σ` is nondegenerate on its kernel. These are the pointwise statements
`TauCeti.AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt` and
`TauCeti.SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt` applied on
`(T_y M, σ_y, J_y)`, after `∂ f` and `∂bar f` are identified with the two parts of the differential
that commute and anticommute with `J`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_eq_complexLinearPartContinuousLinearMap`,
`TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_complexAntilinearPartContinuousLinearMap`).

## Main results

* `TauCeti.SmoothAlmostComplexStructure.surjective_mvfderiv_of_norm_dbarFunction_lt`: the
  derivative is onto.
* `TauCeti.SmoothAlmostComplexStructure.nondegenerate_ker_mvfderiv_of_norm_dbarFunction_lt`:
  for the metric `σ(·, J ·)`, `σ` is nondegenerate on the kernel of the derivative.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (Lemma 7.4.2).
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M) {f : M → ℂ} {y : M}

/-- **A complex function whose `∂` dominates `∂bar` is a submersion.** If `‖∂bar f(y)‖ < ‖∂ f(y)‖`
for some metric on `T_y M`, the derivative of `f : M → ℂ` at `y` is onto. -/
theorem surjective_mvfderiv_of_norm_dbarFunction_lt
    (h : ‖J.dbarFunction f y‖ < ‖J.delFunction f y‖) : Function.Surjective (mvfderiv I f y) := by
  refine AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt
    (J := J.almostComplexStructureAt y) (Module.finrank_self ℂ) ?_
  rwa [J.toContinuousLinearMap_almostComplexStructureAt,
    ← J.dbarFunction_eq_complexAntilinearPartContinuousLinearMap,
    ← J.delFunction_eq_complexLinearPartContinuousLinearMap]

/-- **The kernel of a complex function whose `∂` dominates `∂bar` is symplectic.** Let `σ` be
compatible with `J`, and let the metric on `T_y M` be `⟪v, w⟫ = σ(v, J w)`. If
`‖∂bar f(y)‖ < ‖∂ f(y)‖`, then `σ` is nondegenerate on the kernel of the derivative of
`f : M → ℂ` at `y`. -/
theorem nondegenerate_ker_mvfderiv_of_norm_dbarFunction_lt {σ : SmoothTwoForm I M}
    (hc : σ.Compatible J) (hg : ∀ v w : TangentSpace I y, ⟪v, w⟫_ℝ = σ.eval₂ y v (J y w))
    (h : ‖J.dbarFunction f y‖ < ‖J.delFunction f y‖) :
    ((σ.bilinFormAt y).restrict (mvfderiv I f y).ker).Nondegenerate := by
  have hω (v w : TangentSpace I y) :
      hc.isNondegenerate.symplecticFormAt y v (J.almostComplexStructureAt y w) = ⟪v, w⟫_ℝ := by
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, almostComplexStructureAt_apply, hg]
  rw [← hc.isNondegenerate.toBilinForm_symplecticFormAt]
  refine (SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt hω
    (Module.finrank_self ℂ) ?_).nondegenerate_restrict
  rwa [J.toContinuousLinearMap_almostComplexStructureAt,
    ← J.dbarFunction_eq_complexAntilinearPartContinuousLinearMap,
    ← J.delFunction_eq_complexLinearPartContinuousLinearMap]

end TauCeti.SmoothAlmostComplexStructure

end

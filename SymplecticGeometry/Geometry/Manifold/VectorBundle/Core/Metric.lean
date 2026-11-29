/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import SymplecticGeometry.Topology.VectorBundle.Core.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# The fibre metric of a vector bundle core with isometric coordinate changes

Let `Z` be a vector-bundle core whose model fibre `F` is a real inner product space. If every
coordinate change of `Z` preserves the norm of `F`, then the inner product of `F`, read on each
fibre through `VectorBundleCore.fiberEquiv`, is constant in every chart, hence a `C^n` section
of the bundle of bilinear forms for every model of the base and every `n`
(`VectorBundleCore.contMDiff_innerSL_fiberEquiv`). No smoothness of `Z` is needed. This section is
a `C^n` Riemannian metric on the bundle, `VectorBundleCore.innerMetric`, in any dimension: on each
fibre, the vectors of metric norm below one are the preimage of the unit ball of `F` under
`VectorBundleCore.fiberEquiv`, so they form a von Neumann bounded set.

## Implementation notes

The proof follows Tau Ceti's `TauCeti.AssociatedBundle.instIsContMDiffRiemannianBundle`
(`Geometry/Manifold/VectorBundle/Associated/Metric.lean`), which reads the metric of a bundle
associated with a principal bundle in a chart, where it is constant, and goes through
`TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`. The fibrewise conditions on
`VectorBundleCore.innerMetric`, symmetry, positivity and the bounded unit set, come from Tau
Ceti's `ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_inner`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, volume I, Chapter I, §5.
-/

public section

open Bundle
open scoped Manifold ContDiff InnerProductSpace

namespace VectorBundleCore

variable {EB HB B F ι : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ∞ω} (Z : VectorBundleCore ℝ B F ι)

/-- If the coordinate changes of a core preserve the norm of its model fibre `F`, then the inner
product of `F`, read on every fibre through `VectorBundleCore.fiberEquiv`, is a `C^n` section of
the bundle of bilinear forms. -/
theorem contMDiff_innerSL_fiberEquiv
    (h : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v, ‖Z.coordChange i j x v‖ = ‖v‖) :
    ContMDiff IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) n fun x ↦
      TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun x ↦ Z.Fiber x →L[ℝ] Z.Fiber x →L[ℝ] ℝ) x
        ((ContinuousLinearMap.precomp ℝ (Z.fiberEquiv x : Z.Fiber x →L[ℝ] F)).comp
          ((innerSL ℝ).comp (Z.fiberEquiv x : Z.Fiber x →L[ℝ] F))) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const (c := fun _ ↦ innerSL ℝ)
    fun a x hx _ ↦ ?_
  ext v w
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial B ℝ) hx hx (by simp [Trivial.eq_trivialization B ℝ])]
  simp only [Trivial.eq_trivialization B ℝ, Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearEquiv.coe_coe, Z.fiberEquiv_trivializationAt_symm hx, innerSL_apply_apply]
  -- The base set of the trivialization at `a` is by definition that of the chart `indexAt a`.
  have hi : x ∈ Z.baseSet (Z.indexAt a) := hx
  let L : F →ₗᵢ[ℝ] F :=
    ⟨(Z.coordChange (Z.indexAt a) (Z.indexAt x) x).toLinearMap,
      h _ _ x hi (Z.mem_baseSet_at x)⟩
  exact L.inner_map_map v w

/-- If the coordinate changes of a core preserve the norm of its model fibre `F`, then the inner
product of `F`, read on every fibre through `VectorBundleCore.fiberEquiv`, is a `C^n` Riemannian
metric on the bundle, for every model of the base and every `n`. -/
noncomputable def innerMetric
    (h : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v, ‖Z.coordChange i j x v‖ = ‖v‖) :
    ContMDiffRiemannianMetric IB n F Z.Fiber where
  inner x := (ContinuousLinearMap.precomp ℝ (Z.fiberEquiv x : Z.Fiber x →L[ℝ] F)).comp
    ((innerSL ℝ).comp (Z.fiberEquiv x : Z.Fiber x →L[ℝ] F))
  symm x := ((Z.fiberEquiv x).mem_setOfPred_symm_pos_isVonNBounded_of_inner fun _ _ ↦ rfl).1
  pos x := ((Z.fiberEquiv x).mem_setOfPred_symm_pos_isVonNBounded_of_inner fun _ _ ↦ rfl).2.1
  isVonNBounded x :=
    ((Z.fiberEquiv x).mem_setOfPred_symm_pos_isVonNBounded_of_inner fun _ _ ↦ rfl).2.2
  contMDiff := Z.contMDiff_innerSL_fiberEquiv h

/-- The metric `innerMetric` is the inner product of the model fibre, read through
`VectorBundleCore.fiberEquiv`. -/
@[simp]
theorem innerMetric_inner
    (h : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z.baseSet j → ∀ v, ‖Z.coordChange i j x v‖ = ‖v‖)
    (x : B) (v w : Z.Fiber x) :
    (Z.innerMetric h (IB := IB) (n := n)).inner x v w =
      ⟪Z.fiberEquiv x v, Z.fiberEquiv x w⟫_ℝ := by
  simp [innerMetric]

end VectorBundleCore

end

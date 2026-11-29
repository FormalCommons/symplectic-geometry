/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import SymplecticGeometry.Topology.VectorBundle.Core.Basic
public import TauCeti.Topology.Covering.AssociatedBundle
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# The fibre metric of a bundle associated with a covering by isometries

Let `Z` be a vector-bundle core whose model fibre `F` is a real inner product space. If every
coordinate change of `Z` preserves the norm of `F`, then the inner product of `F`, read on each
fibre through `VectorBundleCore.fiberEquiv`, is constant in every chart, hence a `C^n` section
of the bundle of bilinear forms for every model of the base and every `n`
(`VectorBundleCore.contMDiff_innerSL_fiberEquiv`). No smoothness of `Z` is needed.

The main case is the bundle `hp.associatedCore ρ` associated with a quotient covering map
`hp : IsQuotientCoveringMap p G` and a representation `ρ` of `G` on `F`, whose coordinate
changes are values of `ρ`. Each of its fibres is `F` by definition. Here it is given the norm and
the inner product of `F`, with Tau Ceti's `Topology/VectorBundle/Moebius.lean` as a model, which
does this by `inferInstanceAs` for the Möbius line bundle. The metric space structure is that of
`F` with its topology replaced (`MetricSpace.replaceTopology`) by the fibre topology of the core:
the two are equal, but not at instance reducibility, and without the replacement the fibre
bundle instance of the core would not be found for the topology of the norm. The norm of a fibre
is that of `F` (`IsQuotientCoveringMap.norm_associatedCore_fiber`). When the values of `ρ`
preserve the norm, these inner products vary smoothly:
`IsQuotientCoveringMap.isContMDiffRiemannianBundle_associatedCore`.

## Main results

* `VectorBundleCore.contMDiff_innerSL_fiberEquiv`: the inner product of the model fibre is a
  smooth fibre metric on a core whose coordinate changes are isometries.
* `IsQuotientCoveringMap.isContMDiffRiemannianBundle_associatedCore`: the bundle associated with
  a representation by isometries is a `C^n` Riemannian bundle with the inner product of `F`.

The argument follows Tau Ceti's `TauCeti.AssociatedBundle.instIsContMDiffRiemannianBundle`
(`Geometry/Manifold/VectorBundle/Associated/Metric.lean`), which reads the metric of a bundle
associated with a principal bundle in a chart, where it is constant, and goes through
`TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const`, as the library's
`SymplecticGeometry.Bundle.clutchingMetric` does for the clutching line bundle.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.2
  (the flat sphere bundles of its exercises, whose fibre metric this is)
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

end VectorBundleCore

namespace IsQuotientCoveringMap

variable {EB HB E X G F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace E] [TopologicalSpace X] [ChartedSpace HB X]
  [Group G] [MulAction G E] {p : E → X} (hp : IsQuotientCoveringMap p G)
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ρ : G →* (F →L[ℝ] F)ˣ) {n : ℕ∞ω}

/-- The fibres of the bundle associated with `ρ` carry the norm of the model fibre `F`. The metric
space structure is that of `F` with its topology replaced by the fibre topology of the core, which
is equal to it but not reducibly so; this makes the topology of the norm agree, at instance
reducibility, with the one that `VectorBundleCore.fiberBundle` uses. -/
noncomputable instance (x : X) : NormedAddCommGroup ((hp.associatedCore ρ).Fiber x) where
  toNorm := inferInstanceAs (Norm F)
  toAddCommGroup := (hp.associatedCore ρ).addCommGroupFiber x
  toMetricSpace :=
    (inferInstanceAs (MetricSpace F) : MetricSpace ((hp.associatedCore ρ).Fiber x)).replaceTopology
      rfl
  dist_eq := dist_eq_norm_neg_add (E := F)

/-- The fibres of the bundle associated with `ρ` carry the inner product of the model fibre
`F`. -/
noncomputable instance (x : X) : InnerProductSpace ℝ ((hp.associatedCore ρ).Fiber x) :=
  inferInstanceAs (InnerProductSpace ℝ F)

/-- The norm of a vector of a fibre of the bundle associated with `ρ` is its norm in `F`. -/
theorem norm_associatedCore_fiber {x : X} (v : (hp.associatedCore ρ).Fiber x) :
    ‖v‖ = ‖(hp.associatedCore ρ).fiberEquiv x v‖ := by
  rw [VectorBundleCore.fiberEquiv_def]
  rfl

/-- The inner product of two vectors of a fibre of the bundle associated with `ρ` is their inner
product in `F`. -/
theorem inner_associatedCore_fiber {x : X} (v w : (hp.associatedCore ρ).Fiber x) :
    ⟪v, w⟫_ℝ = ⟪(hp.associatedCore ρ).fiberEquiv x v, (hp.associatedCore ρ).fiberEquiv x w⟫_ℝ := by
  rw [VectorBundleCore.fiberEquiv_def]
  rfl

/-- If the values of `ρ` preserve the norm of `F`, then the inner products of `F` on the fibres
of the associated bundle vary smoothly: it is a `C^n` Riemannian bundle, for every model of the
base and every `n`. -/
theorem isContMDiffRiemannianBundle_associatedCore
    (hρ : ∀ g v, ‖(ρ g : F →L[ℝ] F) v‖ = ‖v‖) :
    IsContMDiffRiemannianBundle IB n F (hp.associatedCore ρ).Fiber where
  exists_contMDiff := ⟨_, (hp.associatedCore ρ).contMDiff_innerSL_fiberEquiv
    (fun _ _ _ _ _ v ↦ by rw [associatedCore_coordChange]; exact hρ _ v),
    fun _ v w ↦ hp.inner_associatedCore_fiber ρ v w⟩

end IsQuotientCoveringMap

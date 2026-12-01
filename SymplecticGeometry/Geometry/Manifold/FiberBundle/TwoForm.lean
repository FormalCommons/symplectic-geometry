/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.TwoForm.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas

/-!
# Two-forms on the fibres of a trivialization

Let `e` be a trivialization of a map `proj : M → B` with model fibre a manifold `F`, such that
`e` is differentiable with differentiable inverse, and let `τ` be a two-form on `M`. This file
reads the pull-back of `τ` along a fibre inclusion `v ↦ e⁻¹ (b, v)` through the derivative of `e`,
and compares its nondegeneracy with that of `τ` on the kernel of the derivative of `proj`.

## Main results

* `Bundle.Trivialization.nondegenerate_restrict_ker_mfderiv_iff_separatingLeft`: at a point of a
  fibre of a differentiable trivialization, a two-form is nondegenerate on the kernel of the
  derivative of `proj` exactly when its pull-back to the fibre is nondegenerate there.
* `Bundle.Trivialization.bilinFormAt_mpullback_fiberInclusionMap_apply_of_eq`: at a point `v` of
  the model fibre whose image `y` under the fibre inclusion over `b` lies in the source of `e`,
  the pull-back of a two-form `τ` to that fibre is `τ_y` on the vectors `D⁻¹ (0, w)`, where `D` is
  the derivative of `e` at `y`. Its two cases are
  `Bundle.Trivialization.bilinFormAt_mpullback_fiberInclusionMap_apply'`, at the point
  `e⁻¹ (b, v)`, and `Bundle.Trivialization.bilinFormAt_mpullback_fiberInclusionMap_apply`, at a
  point `x` of the source, over `(e x).1` and at `(e x).2`.

## Implementation notes

The kernel of the derivative of `proj` is identified with the tangent space of the model fibre
through the derivative of a fibre inclusion,
`Bundle.Trivialization.mfderivFiberInclusionMapEquiv`, which holds in any dimension.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace Bundle.Trivialization

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B]
  [ChartedSpace HB B]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {proj : M → B}

/-- **Two-forms on the tangent spaces of a fibre.** Let `e` be a trivialization of `proj` that is
differentiable with differentiable inverse. A two-form `τ` on `M` is
nondegenerate on the kernel of the derivative of `proj` at the point `e.fiberInclusionMap hb v`
exactly when its pull-back along the fibre inclusion of `e` over `b` is nondegenerate at `v`. -/
theorem nondegenerate_restrict_ker_mfderiv_iff_separatingLeft [IsManifold IF ∞ F]
    [IsManifold IM ∞ M] {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B}
    (hb : b ∈ e.baseSet) (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb))
    (τ : TauCeti.SmoothTwoForm IM M) (v : F) :
    ((τ.bilinFormAt (e.fiberInclusionMap hb v)).restrict
        (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker).Nondegenerate ↔
      ((TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt
        v).SeparatingLeft := by
  have hrefl : ((τ.bilinFormAt (e.fiberInclusionMap hb v)).restrict
      (mfderiv IM IB proj (e.fiberInclusionMap hb v)).ker).IsRefl :=
    (TauCeti.SmoothForm.isAlt_bilinFormAt τ _).isRefl.domRestrict _
  let i := mfderivFiberInclusionMapEquiv he hb v
  refine hrefl.nondegenerate_iff_separatingLeft.trans ?_
  rw [← LinearMap.separatingLeft_congr_iff i.symm.toLinearEquiv i.symm.toLinearEquiv]
  convert Iff.rfl
  ext u w
  simp [i]

/-- **Fibre pull-backs through the derivative of a trivialization.** Let `e` be a trivialization
of `proj` that is differentiable with differentiable inverse, `b` a point of its base set, `v` a
point of the model fibre, `y = e.fiberInclusionMap hb v` (a point of the source of `e`) and `D`
the derivative of `e` at `y`. The pull-back of a two-form `τ` on `M` along the fibre inclusion of
`e` over `b`, evaluated at `v` on `w` and `w'`, is `τ_y (D⁻¹ (0, w), D⁻¹ (0, w'))`. -/
theorem bilinFormAt_mpullback_fiberInclusionMap_apply_of_eq [IsManifold IF ∞ F]
    [IsManifold IM ∞ M] {e : Trivialization F proj}
    (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF)) {b : B} (hb : b ∈ e.baseSet)
    (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb)) (τ : TauCeti.SmoothTwoForm IM M)
    {v : F} {y : M} (hy : y ∈ e.source) (hv : e.fiberInclusionMap hb v = y)
    (w w' : TangentSpace IF v) :
    (TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt v w w' =
      τ.bilinFormAt y ((he.mfderiv hy).symm (0, w)) ((he.mfderiv hy).symm (0, w')) := by
  subst hv
  have hs : MDifferentiableAt (IB.prod IF) IM e.toOpenPartialHomeomorph.symm (b, v) :=
    he.mdifferentiableAt_symm (e.mem_target.2 hb)
  have hey : e.toOpenPartialHomeomorph (e.fiberInclusionMap hb v) = (b, v) :=
    e.apply_fiberInclusionMap hb v
  rw [TauCeti.SmoothForm.bilinFormAt_mpullback, LinearMap.BilinForm.comp_apply,
    ContinuousLinearMap.coe_coe, e.mfderiv_fiberInclusionMap_apply hb v hs,
    e.mfderiv_fiberInclusionMap_apply hb v hs, he.coe_mfderiv_symm, hey]

/-- **Fibre pull-backs through the derivative of a trivialization, at a fibre point.** Let `e` be
a trivialization of `proj` that is differentiable with differentiable inverse, `b` a point of its
base set, `v` a point of the model fibre and `D` the derivative of `e` at the point
`e.fiberInclusionMap hb v`. The pull-back of a two-form `τ` on `M` along the fibre inclusion of
`e` over `b`, evaluated at `v` on `w` and `w'`, is `τ (D⁻¹ (0, w), D⁻¹ (0, w'))` at
`e.fiberInclusionMap hb v`. -/
theorem bilinFormAt_mpullback_fiberInclusionMap_apply' [IsManifold IF ∞ F] [IsManifold IM ∞ M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    {b : B} (hb : b ∈ e.baseSet) (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb))
    (τ : TauCeti.SmoothTwoForm IM M) (v : F) (w w' : TangentSpace IF v) :
    (TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt v w w' =
      τ.bilinFormAt (e.fiberInclusionMap hb v)
        ((he.mfderiv (e.fiberInclusionMap_mem_source hb v)).symm (0, w))
        ((he.mfderiv (e.fiberInclusionMap_mem_source hb v)).symm (0, w')) :=
  e.bilinFormAt_mpullback_fiberInclusionMap_apply_of_eq he hb hι τ _ rfl w w'

/-- **Fibre pull-backs through the derivative of a trivialization, at a point of the source.** Let
`e` be a trivialization of `proj` that is differentiable with differentiable inverse, `x` a point
of its source and `D` the derivative of `e` at `x`. The pull-back of a two-form `τ` on `M` along
the fibre inclusion of `e` over `(e x).1`, evaluated at `(e x).2` on `w` and `w'`, is
`τ_x (D⁻¹ (0, w), D⁻¹ (0, w'))`. -/
theorem bilinFormAt_mpullback_fiberInclusionMap_apply [IsManifold IF ∞ F] [IsManifold IM ∞ M]
    {e : Trivialization F proj} (he : e.toOpenPartialHomeomorph.MDifferentiable IM (IB.prod IF))
    {x : M} (hx : x ∈ e.source) (hb : (e x).1 ∈ e.baseSet)
    (hι : ContMDiff IF IM ∞ (e.fiberInclusionMap hb)) (τ : TauCeti.SmoothTwoForm IM M)
    (w w' : TangentSpace IF (e x).2) :
    (TauCeti.SmoothForm.mpullback (e.fiberInclusionMap hb) hι τ).bilinFormAt (e x).2 w w' =
      τ.bilinFormAt x ((he.mfderiv hx).symm (0, w)) ((he.mfderiv hx).symm (0, w')) :=
  e.bilinFormAt_mpullback_fiberInclusionMap_apply_of_eq he hb hι τ hx
    (by rw [fiberInclusionMap_apply, Prod.mk.eta, ← coe_coe]; exact e.left_inv hx) w w'

end Bundle.Trivialization

end

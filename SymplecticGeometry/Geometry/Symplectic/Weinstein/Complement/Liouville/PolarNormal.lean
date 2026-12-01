/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Fibration.DiscBundle.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import SymplecticGeometry.GroupTheory.GroupAction.Hom

/-!
# The derivatives of the polar map of the disc bundle near the zero section

Let `Q → B` be a principal `Circle`-bundle and `k` an integer. The polar map
`SymplecticGeometry.PowerBundle.discBundlePolar Q k` sends a unitary frame `φ` of the fibre of
`PowerBundle Q k` over `x` and `r` to `r • φ 1` in the disc bundle of area `1/k`, and sends
`(φ, 0)` to the point of the zero section over `x`. This file computes its derivative there in
the radial direction `(0, 1)`, up to the tangent space of the zero section: the normal class of
that tangent vector is the class of the unit vector `φ 1`, under the identification
`SymplecticGeometry.PowerBundle.discBundleZeroSectionNormalEquiv` of the normal space of the zero
section with the fibre of `PowerBundle Q k`.

This is the step of Giroux's Section A that identifies the value at `r = 0` of a section pulled
back along the tube in polar coordinates and divided by the radius.

The file then treats the derivative `u (φ, r)` of the polar map on `(ξ φ, 0)`, for the
fundamental vector field `ξ` of `circleLieGenerator` on the frames, which vanishes on the slice
`r = 0`. Along the circle orbit of `φ` the polar map is `(t, r) ↦ r e^{it} φ 1`, so `u (φ, r)` is
`r` times the velocity on `i` of the map `discBundleFrameMap Q k x φ : z ↦ φ z` from `ℂ` to the
disc bundle at `z = r`. That velocity depends continuously on `r`, and at `r = 0` its normal
class to the zero section is the class of `φ i`. This is the input that Giroux's Lemma 7 needs
to compute, on the zero section, the circle derivative divided by the radius.

## Main definitions

* `SymplecticGeometry.PowerBundle.discBundleFrameMap Q k x φ`: the map `z ↦ φ z` from the disc
  `π k |z|² < 1` of `ℂ` into the disc bundle, for a unitary frame `φ` of the fibre over `x`.

## Main results

All in the namespace `SymplecticGeometry.PowerBundle`:

* `normalClass_mfderiv_discBundlePolar_zero`: the normal class of the derivative of the polar map
  at `(φ, 0)` on `(0, 1)` is the class of `φ 1`.
* `mfderiv_discBundlePolar_rightFundamentalVectorField_eq_smul`: where `π k r² < 1`, the
  derivative of the polar map at `(φ, r)` on `(ξ φ, 0)` is `r` times the derivative of
  `discBundleFrameMap Q k x φ` at `r` on `i`.
* `contMDiffOn_totalSpaceMk_mfderiv_discBundleFrameMap` and
  `continuousAt_totalSpaceMk_mfderiv_discBundleFrameMap_ofReal`: these derivatives are smooth in
  `z`, and continuous in `r` as tangent vectors at `discBundlePolar Q k (φ, r)`.
* `normalClass_mfderiv_discBundleFrameMap_zero`: the normal class of the derivative of
  `discBundleFrameMap Q k x φ` at `0` on `v` is the class of `φ v`.

## Implementation notes

The derivative on `(0, 1)` is that of the slice `r ↦ discBundlePolar Q k (φ, r)` at `0` on `1`
(`MDifferentiableAt.mfderiv_apply_zero_mk`). Read in the total space of
`PowerBundle Q k`, this slice is near `0` the line `r ↦ r • φ 1` of the fibre over `x`, whose
velocity has normal class `φ 1` under `discBundleZeroSectionNormalEquiv`
(`discBundleZeroSectionNormalEquiv_normalClass_mfderiv`).

The circle derivative is computed by writing `ξ φ` as the velocity of the orbit
`t ↦ φ · e^{it}` (`rightFundamentalVectorField_circleLieGenerator_eq_mfderiv`); by
`Bundle.sphereScale_homeomorph_op_smul`, the polar map at radius `r` along that orbit is
`discBundleFrameMap Q k x φ` along the circle `t ↦ r e^{it}`, whose velocity at `0` is `r i`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A, Lemma 7
  and its use in the proof of Proposition 5.
-/

public section

noncomputable section

open Bundle Manifold TauCeti TauCeti.OrthonormalFrameBundle Real MulOpposite
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'
  SymplecticGeometry.Bundle.contMDiffFiberBundle_circleFiber

namespace SymplecticGeometry

namespace PowerBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EB] [IB.Boundaryless]
  {Q : B → Type*} [TopologicalSpace (TotalSpace Circle Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle Circle Q] [∀ b, MulAction Circleᵐᵒᵖ (Q b)] [PrincipalBundle Circle Q]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] {k : ℤ}

/-- **The radial derivative of the polar map at the zero section.** For a unitary frame `φ` of
the fibre of `PowerBundle Q k` over `x`, the derivative of the polar map `discBundlePolar Q k` at
`(φ, 0)`, a point of the zero section, on the radial vector `(0, 1)` has the normal class to the
zero section that corresponds to the unit vector `φ 1` under
`discBundleZeroSectionNormalEquiv`. -/
theorem normalClass_mfderiv_discBundlePolar_zero (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) :
    (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
        (mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
          (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, 0) (0, 1)) =
      (discBundleZeroSectionNormalEquiv IB Q k x).symm (φ.frame 1) := by
  set Φ := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
    ⟨x, φ⟩
  set e := ManifoldTotalSpace.homeomorph (PowerModel k) (PowerBundle Q k)
  -- The polar map is smooth near `(φ, 0)`.
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (Φ, 0) :=
    (contMDiffAt_discBundlePolar IB (by simp)).mdifferentiableAt (by simp)
  have hslice : MDifferentiableAt 𝓘(ℝ) (IB.prod 𝓘(ℝ, PowerModel k))
      (fun r : ℝ ↦ discBundlePolar Q k (Φ, r)) 0 :=
    hpolar.comp (0 : ℝ) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  -- Read in the total space, the slice `r ↦ discBundlePolar Q k (Φ, r)` is the line `r ↦ r • φ 1`
  -- near `0`.
  have hline : (e.symm ∘ Subtype.val) ∘ (fun r : ℝ ↦ discBundlePolar Q k (Φ, r)) =ᶠ[nhds 0]
      fun r ↦ TotalSpace.mk' (PowerModel k) x
        (ContinuousLinearMap.toSpanSingleton ℝ (φ.frame 1) r) := by
    have h0 : {r : ℝ | π * k * r ^ 2 < 1} ∈ nhds (0 : ℝ) :=
      (isOpen_lt (continuous_const.mul (continuous_id.pow 2)) continuous_const).mem_nhds
        (by simp)
    filter_upwards [h0] with r hr
    simp [val_discBundlePolar (p := (Φ, r)) hr, e, Φ]
  -- The derivative on `(0, 1)` is the velocity of the slice at `0`.
  have hderiv : mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (Φ, 0) (0, 1) =
        mfderiv 𝓘(ℝ) (IB.prod 𝓘(ℝ, PowerModel k))
          (Subtype.val ∘ fun r : ℝ ↦ discBundlePolar Q k (Φ, r)) 0 1 :=
    (hpolar.mfderiv_apply_zero_mk 1).trans
      ((TauCeti.Manifold.mfderiv_subtype_val_apply (I := IB.prod 𝓘(ℝ, PowerModel k))
        (discBundlePolar Q k (Φ, 0)) _).symm.trans (mfderiv_comp_apply _
          (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp)) hslice _).symm)
  rw [ContinuousLinearEquiv.eq_symm_apply, hderiv]
  refine (discBundleZeroSectionNormalEquiv_normalClass_mfderiv hline 1).trans ?_
  exact (ContinuousLinearMap.toSpanSingleton_apply _ _ _).trans (one_smul ℝ _)

/-! ### The circle derivative of the polar map near the slice -/

variable (Q k) in
/-- The **line of a frame in the disc bundle**: for a unitary frame `φ` of the fibre of
`PowerBundle Q k` over `x`, the map sending `z : ℂ` to the point `φ z` of the disc bundle of area
`1/k` where `π k |z|² < 1`, and to the point `0` of the fibre over `x` elsewhere. -/
def discBundleFrameMap (x : B) (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) (z : ℂ) :
    discBundleOpens Q k :=
  if h : π * k * ‖z‖ ^ 2 < 1 then
    ⟨ManifoldTotalSpace.homeomorph _ _ ⟨x, φ.frame z⟩, by simpa using h⟩
  else ⟨ManifoldTotalSpace.homeomorph _ _ ⟨x, 0⟩, by simp⟩

theorem discBundleFrameMap_def (x : B) (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x)
    (z : ℂ) :
    discBundleFrameMap Q k x φ z =
      if h : π * k * ‖z‖ ^ 2 < 1 then
        ⟨ManifoldTotalSpace.homeomorph _ _ ⟨x, φ.frame z⟩, by simpa using h⟩
      else ⟨ManifoldTotalSpace.homeomorph _ _ ⟨x, 0⟩, by simp⟩ :=
  (rfl)

/-- Where `π k |z|² < 1`, the line of the frame `φ` in the disc bundle is `z ↦ φ z`. -/
theorem val_discBundleFrameMap {x : B} {φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x}
    {z : ℂ} (hz : π * k * ‖z‖ ^ 2 < 1) :
    (discBundleFrameMap Q k x φ z : ManifoldTotalSpace (PowerModel k) (PowerBundle Q k)) =
      ManifoldTotalSpace.homeomorph _ _ ⟨x, φ.frame z⟩ := by
  simp only [discBundleFrameMap_def, hz, ↓reduceDIte]

/-- On the real line, the line of the frame `φ` in the disc bundle is the polar map along `φ`. -/
theorem discBundleFrameMap_ofReal (x : B) (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x)
    (r : ℝ) :
    discBundleFrameMap Q k x φ r =
      discBundlePolar Q k (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, r) := by
  rw [discBundleFrameMap_def, discBundlePolar_def]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  split_ifs
  · have h : φ.frame (r : ℂ) = r • φ.frame 1 := by
      rw [SymplecticGeometry.map_eq_smul_map_one]; exact Complex.coe_smul r _
    simp [h]
  · simp

omit [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [IB.Boundaryless]
  [ContMDiffFiberBundle ∞ Circle Q IB (𝓡 1)] in
/-- The line of a frame in the disc bundle is smooth at each point of the disc
`π k |z|² < 1`. -/
theorem contMDiffAt_discBundleFrameMap {x : B}
    {φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x} {z : ℂ} (hz : π * k * ‖z‖ ^ 2 < 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) ∞ (discBundleFrameMap Q k x φ) z := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hU : {z : ℂ | π * k * ‖z‖ ^ 2 < 1} ∈ nhds z :=
    (isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const).mem_nhds hz
  refine (((ManifoldTotalSpace.contMDiff_homeomorph (IB := IB) ∞ (PowerModel k)
    (PowerBundle Q k)).comp (TauCeti.Manifold.contMDiff_totalSpaceMk (IB := IB) x)).comp
      (φ.frame.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contMDiff
      ).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hU] with z hz
  exact val_discBundleFrameMap hz

/-- **The normal class of the derivative of the line of a frame at `0`.** For a unitary frame `φ`
of the fibre of `PowerBundle Q k` over `x` and `v : ℂ`, the derivative of
`discBundleFrameMap Q k x φ` at `0` on `v`, a tangent vector at the point of the zero section over
`x`, has the normal class that corresponds to `φ v` under `discBundleZeroSectionNormalEquiv`. -/
theorem normalClass_mfderiv_discBundleFrameMap_zero (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) (v : ℂ) :
    (discBundleZeroSection IB Q k).isImmersion.normalClass x ENat.coe_top_ne_zero
        (mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ) 0 v) =
      (discBundleZeroSectionNormalEquiv IB Q k x).symm (φ.frame v) := by
  have h0 : π * k * ‖(0 : ℂ)‖ ^ 2 < 1 := by simp
  have hderiv : mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ) 0 v =
      mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k))
        (Subtype.val ∘ discBundleFrameMap Q k x φ) 0 v :=
    (TauCeti.Manifold.mfderiv_subtype_val_apply (I := IB.prod 𝓘(ℝ, PowerModel k))
        (discBundleFrameMap Q k x φ 0) _).symm.trans (mfderiv_comp_apply _
      (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp))
      ((contMDiffAt_discBundleFrameMap (IB := IB) h0).mdifferentiableAt (by simp)) _).symm
  have hU : {z : ℂ | π * k * ‖z‖ ^ 2 < 1} ∈ nhds (0 : ℂ) :=
    (isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const).mem_nhds h0
  rw [ContinuousLinearEquiv.eq_symm_apply, hderiv]
  refine discBundleZeroSectionNormalEquiv_normalClass_mfderiv
    (L := φ.frame.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ?_ v
  filter_upwards [hU] with z hz
  simp [val_discBundleFrameMap hz]

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The velocity of the line of a frame is smooth.** For `v : ℂ`, the map sending `z` to the
derivative of `discBundleFrameMap Q k x φ` at `z` on `v` is smooth on the disc
`π k |z|² < 1`, as a map into the tangent bundle of the disc bundle. -/
theorem contMDiffOn_totalSpaceMk_mfderiv_discBundleFrameMap (x : B)
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) (v : ℂ) :
    ContMDiffOn 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)).tangent ∞
      (fun z ↦ TotalSpace.mk' (EB × PowerModel k) (discBundleFrameMap Q k x φ z)
        (mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ) z v))
      {z | π * k * ‖z‖ ^ 2 < 1} :=
  ContMDiffOn.mfderiv_apply_sectionAlong (b := id) (n := ∞) (m := ∞)
    (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn
    (fun _ hz ↦ contMDiffAt_discBundleFrameMap hz) (by simp)

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The velocity of the line of a frame along the polar map is continuous.** For a unitary
frame `φ` of the fibre over `x` and `v : ℂ`, the map sending `r` to the derivative of
`discBundleFrameMap Q k x φ` at `r` on `v`, seen as a tangent vector at the point
`discBundlePolar Q k (φ, r)`, is continuous at every `r` with `π k r² < 1`, as a map into the
tangent bundle of the disc bundle. -/
theorem continuousAt_totalSpaceMk_mfderiv_discBundleFrameMap_ofReal {x : B}
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) (v : ℂ) {r : ℝ}
    (hr : π * k * r ^ 2 < 1) :
    ContinuousAt (fun r : ℝ ↦ TotalSpace.mk' (EB × PowerModel k)
        (E := TangentSpace (IB.prod 𝓘(ℝ, PowerModel k)))
        (discBundlePolar Q k (ManifoldTotalSpace.homeomorph _ _ ⟨x, φ⟩, r))
        (mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ) r v)) r := by
  have hr' : π * k * ‖(r : ℂ)‖ ^ 2 < 1 := by simpa [sq_abs] using hr
  have h := ((contMDiffOn_totalSpaceMk_mfderiv_discBundleFrameMap (IB := IB) x φ v).continuousOn
    |>.continuousAt ((isOpen_lt (continuous_const.mul (continuous_norm.pow 2))
      continuous_const).mem_nhds hr')).comp Complex.continuous_ofReal.continuousAt
  refine h.congr (.of_forall fun s ↦ ?_)
  rw [Function.comp_apply, discBundleFrameMap_ofReal]
  -- The two sides differ only in the base point that types the tangent vector.
  rfl

omit [FiniteDimensional ℝ EB] [IB.Boundaryless] in
/-- **The circle derivative of the polar map is `r` times a velocity of the line of the frame.**
For a unitary frame `φ` of the fibre of `PowerBundle Q k` over `x` and `r` with `π k r² < 1`,
the derivative of the polar map at `(φ, r)` on `(ξ φ, 0)`, for the fundamental vector field `ξ`
of `circleLieGenerator` on the frames, is `r` times the derivative of
`discBundleFrameMap Q k x φ` at `r` on `i`. -/
theorem mfderiv_discBundlePolar_rightFundamentalVectorField_eq_smul {x : B}
    (φ : Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ x) {r : ℝ} (hr : π * k * r ^ 2 < 1) :
    mfderiv ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundlePolar Q k)
        (ManifoldTotalSpace.homeomorph Circle _ ⟨x, φ⟩, r)
        (rightFundamentalVectorField (IB.prod (𝓡 1)) circleLieGenerator
          (ManifoldTotalSpace.homeomorph Circle _ ⟨x, φ⟩), 0) =
      r • mfderiv 𝓘(ℝ, ℂ) (IB.prod 𝓘(ℝ, PowerModel k)) (discBundleFrameMap Q k x φ) r
        Complex.I := by
  set Φ := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ (PowerModel k) (PowerBundle Q k) ℂ)
    ⟨x, φ⟩ with hΦ
  have hpolar : MDifferentiableAt ((IB.prod (𝓡 1)).prod 𝓘(ℝ)) (IB.prod 𝓘(ℝ, PowerModel k))
      (discBundlePolar Q k) (Φ, r) :=
    (contMDiffAt_discBundlePolar IB hr).mdifferentiableAt (by simp)
  have hslice : MDifferentiableAt (IB.prod (𝓡 1)) (IB.prod 𝓘(ℝ, PowerModel k))
      (fun φ' ↦ discBundlePolar Q k (φ', r)) Φ :=
    hpolar.comp Φ (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have horbit : MDifferentiable (𝓡 1) (IB.prod (𝓡 1)) (fun g : Circle ↦ op g • Φ) :=
    (TauCeti.PrincipalBundle.contMDiff_orbit (n := 1) Φ).mdifferentiable one_ne_zero
  have hr' : π * k * ‖(r : ℂ)‖ ^ 2 < 1 := by simpa [sq_abs] using hr
  -- Along the circle orbit of `φ`, the polar map at radius `r` is the line of `φ` along the
  -- circle `t ↦ r e^{it}`.
  have hcurve : (fun φ' ↦ discBundlePolar Q k (φ', r)) ∘ (fun t : ℝ ↦ op (Circle.exp t) • Φ) =
      discBundleFrameMap Q k x φ ∘ fun t : ℝ ↦ (r : ℂ) * Circle.exp t := by
    funext t
    refine Subtype.ext ?_
    have ht : π * k * ‖(r : ℂ) * Circle.exp t‖ ^ 2 < 1 := by simpa using hr'
    have hv : φ.frame ((r : ℂ) * Circle.exp t) = (Circle.exp t : ℂ) • r • φ.frame 1 := by
      rw [SymplecticGeometry.map_eq_smul_map_one, mul_comm, mul_smul]
      exact congrArg _ (Complex.coe_smul r _)
    rw [Function.comp_apply, Function.comp_apply, val_discBundleFrameMap ht,
      val_discBundlePolar hr, hΦ,
      ManifoldTotalSpace.smul_homeomorph, Bundle.sphereScale_homeomorph_op_smul, hv]
  have hc : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ (r : ℂ) * Circle.exp t) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((r : ℂ) * Complex.I)) := by
    have h : HasDerivAt (fun t : ℝ ↦ (r : ℂ) * Circle.exp t) ((r : ℂ) * Complex.I) 0 := by
      have he := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul
        (r : ℂ)
      simp only [id, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        Complex.ofReal_one] at he
      simpa only [Circle.coe_exp] using he
    exact h.hasFDerivAt.hasMFDerivAt
  have hcircle : MDifferentiableAt 𝓘(ℝ) (IB.prod (𝓡 1))
      (fun t : ℝ ↦ op (Circle.exp t) • Φ) 0 :=
    (horbit _).comp (0 : ℝ) (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero)
  rw [hpolar.mfderiv_apply_mk_zero,
    rightFundamentalVectorField_circleLieGenerator_eq_mfderiv (horbit 1),
    ← mfderiv_comp_apply_of_eq 0 hslice hcircle (by simp) 1, hcurve,
    mfderiv_comp_apply_of_eq 0 ((contMDiffAt_discBundleFrameMap hr').mdifferentiableAt (by simp))
      hc.mdifferentiableAt (by simp),
    hc.mfderiv]
  refine (congrArg _ ?_).trans (map_smul _ r Complex.I)
  exact (ContinuousLinearMap.toSpanSingleton_apply_one (R₁ := ℝ) _).trans Complex.real_smul.symm

end PowerBundle

end SymplecticGeometry

end

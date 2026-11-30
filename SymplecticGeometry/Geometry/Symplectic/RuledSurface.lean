/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Integration
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Associated
public import SymplecticGeometry.Geometry.Symplectic.Fibration.Basic
import SymplecticGeometry.Geometry.Symplectic.Fibration.WeinsteinCompatible
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.RiemannSphere
import SymplecticGeometry.Geometry.Manifold.DeRham.Integration.Bijective
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Positivity
import SymplecticGeometry.Geometry.Manifold.DeRham.CompactSupport
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.DeRham.SphereBundle
import SymplecticGeometry.Geometry.Manifold.FiberBundle.DeRham
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint
import SymplecticGeometry.Geometry.Manifold.FiberBundle.Principal.CurvatureIntegral
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.ChernWeil
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere

/-!
# The coefficients of a degree-two class on the ruled surface, and the normalized Weinstein form

Let `S` be a closed connected oriented surface and `ruledSurface S` the nontrivial oriented
`S²`-bundle over it, with its two pole sections `poleSection S 0 _` and `poleSection S ∞ _`
through the fixed points of the circle action. This file defines the coefficients of a de Rham
class `a` of degree two on `ruledSurface S`,
`SymplecticGeometry.ruledCoefficients S a : ℝ × ℝ`: the integrals over `S`, for its orientation
`S.o`, of the pull-backs of `a` along the pole section through `0` (first component) and along
the pole section through `∞` (second component).

It then builds a closed two-form `ruledForm S hα` on `ruledSurface S`, for each circle connection
form `α` on the unitary frame bundle `P₁` of the clutching line bundle of Chern number `1` of
which `ruledSurface S` is the associated sphere bundle: Weinstein's form
`SymplecticGeometry.associatedForm` for the Fubini–Study form `ω_FS` of the fibre, of total area
one, and the moment map `OnePoint.circleMomentMap` of the rotations, which is `0` at `0` and pairs
with `circleLieGenerator` to `-(2π)⁻¹` at `∞`. It restricts to `ω_FS` on the fibres, so it has
fibre integral `1`. Its pull-back along the pole section through a pole `p` is the value of the
moment map at `p` times the curvature of `α`, whose integral over `S` is `-2π` times the Chern
number `1` (`SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature`). So its coefficients
are `(0, 1)`, without any rescaling of `ω_FS`.

This fixes the sign conventions of McDuff–Salamon's `B_{±1}` and `μ_±`. The difference `μ₊ - μ₋`
of the coefficients of a class is its integral over a fibre, which is `1` for `ruledForm S hα`, so
the pole section through `∞` is `B_{+1}` and gives `μ₊` (second component), and the pole section
through `0` is `B_{-1}` and gives `μ₋` (first component). This agrees with their vertical Chern
numbers `1` and `-1` (`SymplecticGeometry.verticalChernNumber_poleSection_ruledSurface`).

The integral of `Θ ∧ Θ`, for `Θ = ruledForm S hα`, needs no Stokes argument on the complement of
the pole sections. Pointwise `Θ ∧ Θ = 2 μ̃ Θ ∧ π^* F_α`, for the function `μ̃ : [x, v] ↦ μ(v)(ξ₀)`
(`SymplecticGeometry.IsCircleConnectionForm.wedge_associatedForm_self`), and `μ̃ Θ` restricts to
`μ(·)(ξ₀) ω_FS` on every fibre. So the integral is `2 (∫_F μ(·)(ξ₀) ω_FS) (∫_S F_α)` by
integration along the fibres
(`TauCeti.MapFiber.Atlas.IsContMDiff.integralTopForm_wedge_mpullback_of_restrictsTo`), that is
`2 · (-(4π)⁻¹) · (-2π) = 1`, which is `μ₊² - μ₋²` for its coefficients `(0, 1)`.

The map `ruledCoefficients S` is linear, and well defined on cohomology because it is assembled
from Tau Ceti's pull-back on de Rham cohomology `TauCeti.deRhamCohomology.map` and its integration
on a compact oriented manifold `TauCeti.deRhamCohomology.integral`, which is integration on
compactly supported cohomology read through `toDeRhamCohomology_bijective`. So Stokes's theorem
enters only through Tau Ceti.

Every class `a` of degree two is `(μ₊ - μ₋) [Θ] + π^* y` with `∫_S y = μ₋`, by the de Rham
Leray–Hirsch theorem for sphere bundles (`SymplecticGeometry.exists_eq_smul_mk_add_map`) and the
values of the coefficients on `[Θ]` and on classes pulled back from `S`. This gives the formulas
for all classes: the integral of `a` over a fibre is `μ₊ - μ₋`, and for a closed form `φ` of
class `a`, `∫ φ ∧ φ = (μ₊ - μ₋)² ∫ Θ ∧ Θ + 2 (μ₊ - μ₋) ∫ Θ ∧ π^* β = μ₊² - μ₋²`, since
`π^* β ∧ π^* β = π^* (β ∧ β) = 0` and `∫ Θ ∧ π^* β = ∫_S β`
(`SymplecticGeometry.integralTopForm_wedge_mpullback`); `∫ φ ∧ φ` depends only on `a` by
`TauCeti.integralTopForm_wedge_self_eq_of_sub_mem_exactForms`. And `a` is determined by its
coefficients, since `∫_S` is injective on the top cohomology of `S`.

For a symplectic form `τ` compatible with the oriented atlas `ruledSurfaceAtlas S`
(`TauCeti.MapFiber.Atlas.IsOrientedCompatible`, for `S.o` and the complex orientation of the
Riemann sphere), these formulas bound the coefficients of `[τ]`. Its pull-back to a fibre is
symplectic with the complex orientation, so it is positive for that orientation and
`μ₊ - μ₋ = ∫_F τ > 0`. Each chart carries the symplectic orientation of `τ` to the product
orientation, so `μ₊² - μ₋² = ∫ τ ∧ τ`, computed with that orientation, is positive
(`TauCeti.SmoothTwoForm.IsNondegenerate.integralTopForm_wedge_self_pos`). Together they give
`|μ₋| < μ₊`. Only the fields of the structure are used.

Conversely, for `0 < μ₋ < μ₊` the form `τ = (μ₊ - μ₋) Θ + μ₋ π^* ω_S` is such a symplectic form
with coefficients `(μ₋, μ₊)`. Here `ω_S` is a positive area form on `S` of total area one
(`TauCeti.exists_smoothForm_isPositive_integralTopForm_eq_one`), and `Θ` is built from a circle
connection whose curvature is `-2π ω_S`, which exists because the clutching line bundle has Chern
number `1`
(`SymplecticGeometry.IsCircleConnectionForm.isCircleConnectionCurvature_of_integralTopForm_eq`).
Over a point of the fibre of height `h ∈ [0, 1]` the base part of `τ` is
`μ₋ ω_S + (μ₊ - μ₋) μ(v)(ξ₀) F_α = (μ₋ + (μ₊ - μ₋) h) ω_S`, which is positive, so
`SymplecticGeometry.IsCircleConnectionForm.isOrientedCompatible_smul_associatedForm_add` gives the
compatibility; the Fubini–Study form is positive for the complex orientation
(`OnePoint.isPositive_fubiniStudyForm`).

## Main results

* `SymplecticGeometry.ruledCoefficients_mk`: on the class of a closed two-form `φ`, the two
  coefficients are the integrals over `S` of the pull-backs of `φ` along the two pole sections.
* `SymplecticGeometry.ruledCoefficients_map_proj`: a class `y` pulled back from `S` along the
  projection has both coefficients equal to the integral of `y`, since each pole section is a
  section of the projection.
* `SymplecticGeometry.ruledCoefficients_mk_mpullback_proj`: its case for the class of the
  pull-back of a closed two-form `β` on `S`, in `simp` normal form: both coefficients are
  `∫_S β`.
* `SymplecticGeometry.isClosed_ruledForm`, `SymplecticGeometry.hasFiberIntegralOne_ruledForm`:
  the normalized Weinstein form is closed and has fibre integral `1` for the complex orientation
  of the Riemann sphere.
* `SymplecticGeometry.mpullback_poleSection_ruledForm`: its pull-back along the pole section
  through a fixed point `z` is the value of the moment map at `z` times the curvature of `α`.
* `SymplecticGeometry.mpullback_poleSection_zero_ruledForm`,
  `SymplecticGeometry.mpullback_poleSection_infty_ruledForm`: its pull-backs along the pole
  sections are `0` and `-(2π)⁻¹` times the curvature of `α`.
* `SymplecticGeometry.ruledCoefficients_ruledForm`: its coefficients are `(0, 1)`.
* `SymplecticGeometry.integralTopForm_curvature_clutchingLineBundle`: the curvature of a circle
  connection form on the unitary frame bundle of the clutching line bundle of Chern number `k`
  integrates over `S` to `-2πk`.
* `SymplecticGeometry.integralTopForm_wedge_ruledForm_self`: the square of the normalized
  Weinstein form integrates to `1`.
* `SymplecticGeometry.exists_eq_smul_mk_ruledForm_add_map`: every class of degree two is
  `(μ₊ - μ₋) [Θ] + π^* y` with `∫_S y = μ₋`.
* `SymplecticGeometry.integral_map_fiberInclusionMap_ruledSurfaceAtlas_eq_sub`,
  `SymplecticGeometry.fiberInclusionIntegral_ruledSurfaceAtlas_eq_sub`: the integral of a class,
  or of a closed form, over a fibre is `μ₊ - μ₋`.
* `SymplecticGeometry.ruledCoefficients_injective`: a class of degree two is determined by its
  coefficients.
* `SymplecticGeometry.integralTopForm_wedge_self_eq_sq_sub_sq`: the square of a closed two-form
  integrates to `μ₊² - μ₋²`.
* `SymplecticGeometry.ruledCoefficients_abs_lt_of_isOrientedCompatible`: the coefficients of the
  class of a compatible symplectic form satisfy `|μ₋| < μ₊`.
* `SymplecticGeometry.exists_isOrientedCompatible_of_lt_of_pos`: conversely, every pair
  `0 < μ₋ < μ₊` is the pair of coefficients of a compatible symplectic form.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, Theorem 6.2.5 and Exercise 6.2.6, and §6.3 for Weinstein's construction.
-/

public section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable (S : ClosedConnectedOrientedSurface)

/-- **The coefficients of a degree-two class on the ruled surface.** For a de Rham class `a` of
degree two on `ruledSurface S`, the pair of integrals over `S`, for its orientation `S.o`, of the
pull-backs of `a` along the pole section through `0` and along the pole section through `∞`.
The first component is McDuff–Salamon's `μ₋`, for the section `B_{-1}` through `0`, and the
second is `μ₊`, for the section `B_{+1}` through `∞`. -/
noncomputable def ruledCoefficients :
    deRhamCohomology ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2 →ₗ[ℝ] ℝ × ℝ :=
  (deRhamCohomology.integral S.o ∘ₗ deRhamCohomology.map
      (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
      (contMDiff_poleSection S OnePoint.circle_smul_zero) 2).prod
    (deRhamCohomology.integral S.o ∘ₗ deRhamCohomology.map
      (poleSection S OnePoint.infty OnePoint.circle_smul_infty)
      (contMDiff_poleSection S OnePoint.circle_smul_infty) 2)

/-- The coefficients of a class `a` are the integrals over `S` of its pull-backs along the pole
section through `0` (first component, `μ₋`, for `B_{-1}`) and along the pole section through `∞`
(second component, `μ₊`, for `B_{+1}`). -/
theorem ruledCoefficients_apply (a : deRhamCohomology ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
    ruledCoefficients S a =
      (deRhamCohomology.integral S.o (deRhamCohomology.map
          (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
          (contMDiff_poleSection S OnePoint.circle_smul_zero) 2 a),
        deRhamCohomology.integral S.o (deRhamCohomology.map
          (poleSection S OnePoint.infty OnePoint.circle_smul_infty)
          (contMDiff_poleSection S OnePoint.circle_smul_infty) 2 a)) :=
  (rfl)

/-- The coefficients of the class of a closed two-form `φ` on the ruled surface are the integrals
over `S` of the pull-backs of `φ` along the pole section through `0` (first component, `μ₋`, for
`B_{-1}`) and along the pole section through `∞` (second component, `μ₊`, for `B_{+1}`). -/
@[simp]
theorem ruledCoefficients_mk (φ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
    ruledCoefficients S (deRhamCohomology.mk _ 2 φ) =
      (integralTopForm S.o (SmoothForm.mpullback
          (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
          (contMDiff_poleSection S OnePoint.circle_smul_zero) φ.val).val,
        integralTopForm S.o (SmoothForm.mpullback
          (poleSection S OnePoint.infty OnePoint.circle_smul_infty)
          (contMDiff_poleSection S OnePoint.circle_smul_infty) φ.val).val) := by
  simp [ruledCoefficients_apply]

/-- **The coefficients of a class pulled back from the base.** A class `y` of degree two on `S`,
pulled back to the ruled surface along its projection, has both coefficients equal to the
integral of `y` over `S`: each pole section followed by the projection is the identity of `S`.
For the class of a closed two-form, see `ruledCoefficients_mk_mpullback_proj`. -/
@[simp]
theorem ruledCoefficients_map_proj (y : deRhamCohomology (𝓡 2) S 2) :
    ruledCoefficients S (deRhamCohomology.map (ruledSurface.proj S)
        (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj 2 y) =
      (deRhamCohomology.integral S.o y, deRhamCohomology.integral S.o y) := by
  simp [ruledCoefficients_apply, deRhamCohomology.map_map_of_leftInverse _ _
    (ruledSurface.proj_poleSection S _)]

/-- **The coefficients of a closed form pulled back from the base.** For a closed two-form `β` on
`S`, both coefficients of the class of its pull-back `π^* β` along the projection of the ruled
surface are `∫_S β`. It has priority over `ruledCoefficients_mk`, which also matches its left
side but leaves the pull-backs along the pole sections unsimplified. -/
@[simp high]
theorem ruledCoefficients_mk_mpullback_proj (β : closedForms (𝓡 2) S 2) :
    ruledCoefficients S (deRhamCohomology.mk _ 2 (closedForms.mpullback (ruledSurface.proj S)
        (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj 2 β)) =
      (integralTopForm S.o β.val.val, integralTopForm S.o β.val.val) := by
  rw [← deRhamCohomology.map_mk, ruledCoefficients_map_proj, deRhamCohomology.integral_mk]

/-! ### The normalized Weinstein form -/

section RuledForm

open _root_.Bundle OrthonormalFrameBundle Real SymplecticGeometry.Bundle
open scoped ContMDiffHermitianMetric VectorBundle.ComplexToReal TauCeti.ComplexManifold

variable {S}
  {α : SmoothForm ((𝓡 2).prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ ℂ
    (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber ℂ)) ℝ 1}

variable (S) in
/-- **The normalized Weinstein form on the ruled surface.** For a circle connection form `α` on
the unitary frame bundle `P₁` of the clutching line bundle whose associated sphere bundle is
`ruledSurface S`, the closed two-form on `ruledSurface S = P₁ ×_{S¹} OnePoint ℂ` that
Weinstein's construction (`SymplecticGeometry.associatedForm`) gives for the Fubini–Study form
`OnePoint.fubiniStudyForm` on the fibre, of total area one, and the moment map
`OnePoint.circleMomentMap` of the rotations. -/
noncomputable def ruledForm (hα : IsCircleConnectionForm α) :
    closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2 :=
  ⟨associatedForm OnePoint.fubiniStudyForm OnePoint.isEquivariantMomentMap_neg_circleMomentMap
      OnePoint.mpullback_circle_smul_fubiniStudyForm (isConnectionForm_mapCoeff_iff.2 hα),
    (isClosed_associatedForm ((SmoothForm.isClosed_def _).2 OnePoint.mextDeriv_fubiniStudyForm)
      _ _ _).mem_closedForms⟩

theorem ruledForm_val (hα : IsCircleConnectionForm α) :
    (ruledForm S hα).val = associatedForm OnePoint.fubiniStudyForm
      OnePoint.isEquivariantMomentMap_neg_circleMomentMap
      OnePoint.mpullback_circle_smul_fubiniStudyForm (isConnectionForm_mapCoeff_iff.2 hα) :=
  (rfl)

/-- The normalized Weinstein form is closed. -/
theorem isClosed_ruledForm (hα : IsCircleConnectionForm α) : (ruledForm S hα).val.IsClosed :=
  (SmoothForm.isClosed_iff_mem_closedForms _).2 (ruledForm S hα).property

/-- The normalized Weinstein form restricts to the Fubini–Study form on the fibres of the atlas
`ruledSurfaceAtlas S`. -/
theorem restrictsTo_ruledForm (hα : IsCircleConnectionForm α) :
    (ruledSurfaceAtlas S).RestrictsTo OnePoint.fubiniStudyForm (ruledForm S hα).val := by
  rw [ruledForm_val, ruledSurfaceAtlas_def]
  exact restrictsTo_associatedForm _ _ _

/-- **The normalized Weinstein form has fibre integral `1`**: its integral along the fibre
inclusion of every chart of `ruledSurfaceAtlas S`, for the complex orientation of the Riemann
sphere, is `1`, the area of the Fubini–Study form. -/
theorem hasFiberIntegralOne_ruledForm (hα : IsCircleConnectionForm α) :
    (isContMDiff_ruledSurfaceAtlas S).HasFiberIntegralOne
      (complexCurveOrientation ℂ (OnePoint ℂ)) (ruledForm S hα).val :=
  MapFiber.Atlas.IsContMDiff.hasFiberIntegralOne_def.2 fun _ ↦
    MapFiber.Atlas.IsContMDiff.hasFiberIntegralAt_def.2 fun _ hb ↦ by
      rw [MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral_def,
        (restrictsTo_ruledForm hα).mpullback_fiberInclusionMap_eq
          (isContMDiff_ruledSurfaceAtlas S), complexCurveOrientation_def]
      exact OnePoint.integralTopForm_fubiniStudyForm

/-- The pull-back of the normalized Weinstein form along the pole section through a fixed point
`z` of the circle action is the value of the moment map `OnePoint.circleMomentMap z` on
`circleLieGenerator` times the curvature of `α`. -/
theorem mpullback_poleSection_ruledForm (hα : IsCircleConnectionForm α) {z : OnePoint ℂ}
    (hz : ∀ u : Circle, u • z = z) :
    SmoothForm.mpullback (poleSection S z hz) (contMDiff_poleSection S hz) (ruledForm S hα).val =
      OnePoint.circleMomentMap z circleLieGenerator • hα.curvature := by
  refine (SmoothForm.mpullback_congr _ (AssociatedBundle.contMDiff_fixedPointSection ∞ (𝓡 2)
      𝓘(ℝ, ℂ) hz) (funext (poleSection_def S _ hz)) _).trans ?_
  rw [ruledForm_val, hα.mpullback_fixedPointSection_associatedForm]

/-- The pull-back of the normalized Weinstein form along the pole section through `0` vanishes,
since the moment map vanishes at `0`. -/
theorem mpullback_poleSection_zero_ruledForm (hα : IsCircleConnectionForm α) :
    SmoothForm.mpullback (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
      (contMDiff_poleSection S OnePoint.circle_smul_zero) (ruledForm S hα).val = 0 := by
  simp [mpullback_poleSection_ruledForm, OnePoint.circleMomentMap_zero]

/-- The pull-back of the normalized Weinstein form along the pole section through `∞` is
`-(2π)⁻¹` times the curvature of `α`, since the height is `1` at `∞`. -/
theorem mpullback_poleSection_infty_ruledForm (hα : IsCircleConnectionForm α) :
    SmoothForm.mpullback (poleSection S OnePoint.infty OnePoint.circle_smul_infty)
      (contMDiff_poleSection S OnePoint.circle_smul_infty) (ruledForm S hα).val =
      (-(2 * π)⁻¹) • hα.curvature := by
  rw [mpullback_poleSection_ruledForm, OnePoint.circleMomentMap_apply_circleLieGenerator,
    OnePoint.fubiniStudyHeight_infty, neg_div, one_div]

/-- The curvature of a circle connection form `α` on the unitary frame bundle of the clutching line
bundle of Chern number `k` integrates over `S` to `-2πk`
(`SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature`). -/
theorem integralTopForm_curvature_clutchingLineBundle (k : ℤ)
    {α : SmoothForm ((𝓡 2).prod (𝓡 1)) (ManifoldTotalSpace Circle (Fiber ℂ ℂ
      (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ k)
        Subsingleton.pairwise).Fiber ℂ)) ℝ 1}
    (hα : IsCircleConnectionForm α) :
    integralTopForm S.o hα.curvature.val = -(2 * π) * k := by
  have h := Bundle.chernNumber_eq_integral_curvature (clutchingMetric _ _ _ ∞)
    (clutchingMetric_inner_I_smul _ _ _ ∞) S.o hα
  rw [chernNumber_clutchingLineBundle_unique _ _ (finrank_euclideanSpace_fin (n := 2))] at h
  rw [h]
  field_simp

/-- **The coefficients of the normalized Weinstein form** are `0` along the pole section through
`0` and `1` along the pole section through `∞`: `μ₋ = 0` for `B_{-1}` (first component) and
`μ₊ = 1` for `B_{+1}` (second component). The second is `-(2π)⁻¹` times the integral of
the curvature of `α`, which is the Chern number `1` of the clutching line bundle
(`SymplecticGeometry.Bundle.chernNumber_eq_integral_curvature`). It has priority over
`ruledCoefficients_mk`, which also matches its left side. -/
@[simp high]
theorem ruledCoefficients_ruledForm (hα : IsCircleConnectionForm α) :
    ruledCoefficients S (deRhamCohomology.mk _ 2 (ruledForm S hα)) = (0, 1) := by
  rw [ruledCoefficients_mk, mpullback_poleSection_zero_ruledForm,
    mpullback_poleSection_infty_ruledForm]
  simp only [ZeroMemClass.coe_zero, integralTopForm_zero, Submodule.coe_smul, integralTopForm_smul,
    integralTopForm_curvature_clutchingLineBundle 1 hα, Int.cast_one]
  field_simp

/-! ### The integral of the square of the normalized Weinstein form -/

/-- **The integral of the square of the normalized Weinstein form** over the ruled surface is `1`,
for an orientation `oM` of `ruledSurface S` that every chart of `ruledSurfaceAtlas S` carries to
the product of `S.o` and of the complex orientation of the Riemann sphere. -/
theorem integralTopForm_wedge_ruledForm_self (hα : IsCircleConnectionForm α)
    (oM : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) (Fin (2 + 2)))
    (hoM : ∀ x, ∀ p ∈ ((ruledSurfaceAtlas S).trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM
        (S.o.prod (complexCurveOrientation ℂ (OnePoint ℂ))) ((ruledSurfaceAtlas S).trivAt x) p) :
    integralTopForm oM (SmoothForm.wedge (ruledForm S hα).val (ruledForm S hα).val).val = 1 := by
  -- The function `μ̃ : [x, v] ↦ μ(v)(ξ₀)`, read on `ruledSurface S`: stating its type makes the
  -- forms below use the instances of `ruledSurface S`, not those of the charted total space.
  let g : C^∞⟮(𝓡 2).prod 𝓘(ℝ, ℂ), ruledSurface S; ℝ⟯ := associatedMomentFunction (𝓡 2) _
    OnePoint.isEquivariantMomentMap_neg_circleMomentMap
  -- `Θ ∧ Θ = 2 μ̃ Θ ∧ π^* F_α`, and `μ̃ Θ` restricts to `μ(·)(ξ₀) ω_FS` on the fibres.
  have hsq : SmoothForm.wedge (ruledForm S hα).val (ruledForm S hα).val = (2 : ℝ) •
      SmoothForm.wedge (SmoothForm.funSMulₗ g (ruledForm S hα).val) (SmoothForm.mpullback
        (ruledSurface.proj S) (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj hα.curvature) := by
    rw [ruledForm_val]
    -- `ruledSurface.proj S` is the projection `projContMDiffMap` of the charted total space, and
    -- `g` is `μ̃`, both by definition; `ruledSurface S` has no lemma relating them.
    exact IsCircleConnectionForm.wedge_associatedForm_self _ _ hα (by simp) (by simp)
  have hres : (ruledSurfaceAtlas S).RestrictsTo
      (SmoothForm.funSMulₗ
        (circleMomentFunction OnePoint.isEquivariantMomentMap_neg_circleMomentMap)
        OnePoint.fubiniStudyForm)
      (SmoothForm.funSMulₗ g (ruledForm S hα).val) := by
    rw [ruledForm_val, ruledSurfaceAtlas_def]
    exact restrictsTo_funSMulₗ_associatedForm _ _ _
  rw [hsq, Submodule.coe_smul, integralTopForm_smul,
    (isContMDiff_ruledSurfaceAtlas S).integralTopForm_wedge_mpullback_of_restrictsTo S.o _ oM hoM
      hres hα.curvature, SmoothForm.coe_funSMulₗ]
  simp only [circleMomentFunction_apply]
  rw [OnePoint.integralTopForm_circleMomentMap_smul_fubiniStudyForm,
    integralTopForm_curvature_clutchingLineBundle 1 hα, Int.cast_one]
  field_simp
  ring

/-! ### Every class of degree two -/

/-- **A class of degree two in the basis of the normalized Weinstein form.** Every class `a` of
degree two on the ruled surface is `(μ₊ - μ₋) • [Θ] + π^* y` for the normalized Weinstein form
`Θ = ruledForm S hα`, its coefficients `(μ₋, μ₊) = ruledCoefficients S a` and a class `y` of
degree two on `S` with `∫_S y = μ₋`. -/
theorem exists_eq_smul_mk_ruledForm_add_map (hα : IsCircleConnectionForm α)
    (a : deRhamCohomology ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
    ∃ y : deRhamCohomology (𝓡 2) S 2,
      a = ((ruledCoefficients S a).2 - (ruledCoefficients S a).1) •
          deRhamCohomology.mk _ 2 (ruledForm S hα) +
        deRhamCohomology.map (ruledSurface.proj S)
          (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj 2 y ∧
      deRhamCohomology.integral S.o y = (ruledCoefficients S a).1 := by
  obtain ⟨c, y, h⟩ := exists_eq_smul_mk_add_map (isContMDiff_ruledSurfaceAtlas S)
    (hasFiberIntegralOne_ruledForm hα) a
  have hc : ruledCoefficients S a =
      (deRhamCohomology.integral S.o y, c + deRhamCohomology.integral S.o y) := by
    rw [h, map_add, _root_.map_smul, ruledCoefficients_ruledForm, ruledCoefficients_map_proj]
    ext <;> simp
  refine ⟨y, ?_, by rw [hc]⟩
  rw [hc, add_sub_cancel_right]
  exact h

/-- **The integral over a fibre.** The integral of a class `a` of degree two on the ruled surface
over the fibre inclusion of any chart of `ruledSurfaceAtlas S`, for the complex orientation of the
Riemann sphere, is `μ₊ - μ₋` for its coefficients `(μ₋, μ₊) = ruledCoefficients S a`. -/
theorem integral_map_fiberInclusionMap_ruledSurfaceAtlas_eq_sub {x b : S}
    (hb : b ∈ ((ruledSurfaceAtlas S).trivAt x).baseSet)
    (a : deRhamCohomology ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
    deRhamCohomology.integral (complexCurveOrientation ℂ (OnePoint ℂ))
        (deRhamCohomology.map (((ruledSurfaceAtlas S).trivAt x).fiberInclusionMap hb)
          (((ruledSurfaceAtlas S).trivAt x).contMDiff_fiberInclusionMap
            ((isContMDiff_ruledSurfaceAtlas S).contMDiffOn_trivAt_symm x) hb) 2 a) =
      (ruledCoefficients S a).2 - (ruledCoefficients S a).1 := by
  obtain ⟨α, hα⟩ := exists_isCircleConnectionForm (IB := 𝓡 2) (P := Fiber ℂ ℂ
    (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber ℂ)
  obtain ⟨y, hy, -⟩ := exists_eq_smul_mk_ruledForm_add_map hα a
  have h := integral_map_fiberInclusionMap_smul_mk_add_map (isContMDiff_ruledSurfaceAtlas S) hb
    ((hasFiberIntegralOne_ruledForm hα).fiberInclusionIntegral_eq_one hb)
    ((ruledCoefficients S a).2 - (ruledCoefficients S a).1) y
  rwa [← hy] at h

/-- **The integral over a fibre of a closed form.** The integral of a closed two-form `φ` on the
ruled surface over the fibre inclusion of any chart of `ruledSurfaceAtlas S`, for the complex
orientation of the Riemann sphere, is `μ₊ - μ₋` for the coefficients
`(μ₋, μ₊) = ruledCoefficients S [φ]` of its class. -/
theorem fiberInclusionIntegral_ruledSurfaceAtlas_eq_sub {x b : S}
    (hb : b ∈ ((ruledSurfaceAtlas S).trivAt x).baseSet)
    (φ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
    (isContMDiff_ruledSurfaceAtlas S).fiberInclusionIntegral
        (complexCurveOrientation ℂ (OnePoint ℂ)) hb φ.val =
      (ruledCoefficients S (deRhamCohomology.mk _ 2 φ)).2 -
        (ruledCoefficients S (deRhamCohomology.mk _ 2 φ)).1 := by
  rw [← (isContMDiff_ruledSurfaceAtlas S).integral_map_fiberInclusionMap_mk _ hb,
    integral_map_fiberInclusionMap_ruledSurfaceAtlas_eq_sub]

/-- **A class of degree two on the ruled surface is determined by its coefficients**: the
integrals over the two pole sections. -/
theorem ruledCoefficients_injective : Function.Injective (ruledCoefficients S) := by
  obtain ⟨α, hα⟩ := exists_isCircleConnectionForm (IB := 𝓡 2) (P := Fiber ℂ ℂ
    (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber ℂ)
  refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
  obtain ⟨y, hy, hyint⟩ := exists_eq_smul_mk_ruledForm_add_map hα a
  rw [ha, Prod.fst_zero, ← map_zero (deRhamCohomology.integral S.o)] at hyint
  rw [hy, ha, deRhamCohomology.injective_integral S.o hyint]
  simp

/-- **The integral of the square of a closed two-form on the ruled surface** is `μ₊² - μ₋²`, for
the coefficients `(μ₋, μ₊) = ruledCoefficients S [φ]` of its class and an orientation `oM` of
`ruledSurface S` that every chart of `ruledSurfaceAtlas S` carries to the product of `S.o` and of
the complex orientation of the Riemann sphere. -/
theorem integralTopForm_wedge_self_eq_sq_sub_sq
    (φ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2)
    (oM : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) (Fin (2 + 2)))
    (hoM : ∀ x, ∀ p ∈ ((ruledSurfaceAtlas S).trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM
        (S.o.prod (complexCurveOrientation ℂ (OnePoint ℂ))) ((ruledSurfaceAtlas S).trivAt x) p) :
    integralTopForm oM (SmoothForm.wedge φ.val φ.val).val =
      (ruledCoefficients S (deRhamCohomology.mk _ 2 φ)).2 ^ 2 -
        (ruledCoefficients S (deRhamCohomology.mk _ 2 φ)).1 ^ 2 := by
  obtain ⟨α, hα⟩ := exists_isCircleConnectionForm (IB := 𝓡 2) (P := Fiber ℂ ℂ
    (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber ℂ)
  obtain ⟨y, hy, hyint⟩ := exists_eq_smul_mk_ruledForm_add_map hα (deRhamCohomology.mk _ 2 φ)
  obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective (𝓡 2) 2 y
  rw [deRhamCohomology.integral_mk] at hyint
  set μ := ruledCoefficients S (deRhamCohomology.mk _ 2 φ)
  set c := μ.2 - μ.1
  set Θ := (ruledForm S hα).val
  set πβ := SmoothForm.mpullback (ruledSurface.proj S)
    (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj β.val
  -- `φ` is cohomologous to `ψ = c • Θ + π^* β`, so `φ ∧ φ` and `ψ ∧ ψ` have the same integral.
  let ψ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2 := c • ruledForm S hα +
    closedForms.mpullback (ruledSurface.proj S) (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj 2 β
  have hψ : ψ.val = c • Θ + πβ := by
    simp only [ψ, Submodule.coe_add, Submodule.coe_smul, closedForms.coe_mpullback, Θ, πβ]
  have hex : ψ.val - φ.val ∈ exactForms _ _ 2 := by
    rw [← deRhamCohomology.mk_eq_mk_iff, hy, map_add, _root_.map_smul, deRhamCohomology.map_mk]
  have hcs (ψ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2) :
      ψ.val ∈ compactlySupportedClosedForms _ _ 2 :=
    (compactlySupportedClosedForms_eq_closedForms _ 2).ge ψ.property
  have hφψ := integralTopForm_wedge_self_eq_of_sub_mem_exactForms oM even_two (hcs φ) (hcs ψ) hex
  rw [← SmoothForm.coe_wedge, ← SmoothForm.coe_wedge, hψ] at hφψ
  -- `ψ ∧ ψ = c² Θ ∧ Θ + 2c Θ ∧ π^* β`, since forms of degree two commute and `β ∧ β = 0`.
  have hππ : SmoothForm.wedge πβ πβ = 0 := by
    rw [← SmoothForm.mpullback_wedge, SmoothForm.eq_zero_of_finrank_lt (by simp)
      (SmoothForm.wedge β.val β.val), map_zero]
  have hsq : SmoothForm.wedge (c • Θ + πβ) (c • Θ + πβ) =
      c ^ 2 • SmoothForm.wedge Θ Θ + (2 * c) • SmoothForm.wedge Θ πβ := by
    simp only [map_add, _root_.map_smul, LinearMap.add_apply, LinearMap.smul_apply, hππ,
      SmoothForm.wedge_comm_of_even even_two πβ Θ]
    module
  obtain ⟨b⟩ : Nonempty S := inferInstance
  have hΘπβ := integralTopForm_wedge_mpullback (isContMDiff_ruledSurfaceAtlas S) S.o oM b (hoM b)
    (MapFiber.Atlas.IsContMDiff.hasFiberIntegralOne_def.1 (hasFiberIntegralOne_ruledForm hα) b)
    β.val
  rw [← hφψ, ← SmoothForm.integralTopFormₗ_apply, hsq, map_add, _root_.map_smul, _root_.map_smul,
    SmoothForm.integralTopFormₗ_apply, SmoothForm.integralTopFormₗ_apply,
    integralTopForm_wedge_ruledForm_self hα oM hoM, hΘπβ, hyint]
  simp only [c, smul_eq_mul]
  ring

/-! ### The coefficients of a compatible symplectic form -/

/-- **The coefficients of a compatible symplectic form.** If a symplectic form `τ` on the ruled
surface is compatible with the oriented atlas `ruledSurfaceAtlas S`, for the orientation `S.o` of
the base and the complex orientation of the Riemann sphere, then the coefficients
`(μ₋, μ₊) = ruledCoefficients S [τ]` of its class satisfy `|μ₋| < μ₊`. -/
theorem ruledCoefficients_abs_lt_of_isOrientedCompatible
    {τ : SmoothTwoForm ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S)}
    (h : (ruledSurfaceAtlas S).IsOrientedCompatible (isContMDiff_ruledSurfaceAtlas S) S.o
      (complexCurveOrientation ℂ (OnePoint ℂ)) τ) :
    |(ruledCoefficients S (deRhamCohomology.mk _ 2
        ⟨τ, h.isSymplectic.isClosed.mem_closedForms⟩)).1| <
      (ruledCoefficients S (deRhamCohomology.mk _ 2
        ⟨τ, h.isSymplectic.isClosed.mem_closedForms⟩)).2 := by
  obtain ⟨b⟩ : Nonempty S := inferInstance
  have : Nonempty (ruledSurface S) := ⟨poleSection S OnePoint.infty OnePoint.circle_smul_infty b⟩
  have hb := (ruledSurfaceAtlas S).mem_baseSet_trivAt b
  -- The form is positive on the fibres for the complex orientation, so `μ₊ - μ₋ > 0`.
  have hF := fiberInclusionIntegral_ruledSurfaceAtlas_eq_sub hb
    ⟨τ, h.isSymplectic.isClosed.mem_closedForms⟩
  rw [MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral_def] at hF
  have hFpos := (h.isPositive_mpullback b hb).integralTopForm_pos
    ((SmoothForm.isSmoothForm _).of_le bot_le) (isClosed_tsupport _).isCompact
  rw [hF] at hFpos
  -- `τ ∧ τ` is positive for the symplectic orientation of `τ`, so `μ₊² - μ₋² > 0`.
  have hM := h.finrank_eq (Classical.arbitrary (ruledSurface S))
  have hsq := h.isSymplectic.isNondegenerate.integralTopForm_wedge_self_pos hM
  rw [integralTopForm_wedge_self_eq_sq_sub_sq ⟨τ, h.isSymplectic.isClosed.mem_closedForms⟩ _
    fun _ _ hp ↦ h.isOrientationPreservingAt hM hp] at hsq
  rw [abs_lt]
  constructor <;> nlinarith


/-! ### Compatible symplectic forms with given coefficients -/

/-- **Compatible symplectic forms with given coefficients.** For real numbers `0 < μm < μp`, some
symplectic form `τ` on the ruled surface is compatible with the oriented atlas
`ruledSurfaceAtlas S`, for the orientation `S.o` of the base and the complex orientation of the
Riemann sphere, and the coefficients of its class are `ruledCoefficients S [τ] = (μm, μp)`.
These are McDuff–Salamon's `μ₋` and `μ₊`. -/
theorem exists_isOrientedCompatible_of_lt_of_pos {μm μp : ℝ} (hm : 0 < μm) (h : μm < μp) :
    ∃ (τ : SmoothTwoForm ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S))
      (hτ : (ruledSurfaceAtlas S).IsOrientedCompatible (isContMDiff_ruledSurfaceAtlas S) S.o
        (complexCurveOrientation ℂ (OnePoint ℂ)) τ),
      ruledCoefficients S (deRhamCohomology.mk _ 2
        ⟨τ, hτ.isSymplectic.isClosed.mem_closedForms⟩) = (μm, μp) := by
  -- An area form `ω_S` of total area one, and a circle connection with curvature `-2π ω_S`.
  obtain ⟨η, hη, hη1⟩ := exists_smoothForm_isPositive_integralTopForm_eq_one S.o
  obtain ⟨α₀, hα₀⟩ := exists_isCircleConnectionForm (IB := 𝓡 2) (P := Fiber ℂ ℂ
    (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1)
      Subsingleton.pairwise).Fiber ℂ)
  obtain ⟨α, hα, hcurv⟩ := (isCircleConnectionCurvature_def _ _).1
    (hα₀.isCircleConnectionCurvature_of_integralTopForm_eq S.o (σ := (-(2 * π)) • η) (by
      rw [Submodule.coe_smul, integralTopForm_smul, hη1,
        integralTopForm_curvature_clutchingLineBundle 1 hα₀, Int.cast_one, mul_one]))
  have hηc : (μm • η).IsClosed := SmoothForm.isClosed_of_finrank_le (by simp) _
  -- The form `τ = (μp - μm) Θ + π^* (μm ω_S)`, as a closed form.
  let ψ : closedForms ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2 := (μp - μm) • ruledForm S hα +
    closedForms.mpullback (ruledSurface.proj S) (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj 2
      ⟨μm • η, hηc.mem_closedForms⟩
  have hψ : ψ.val = (μp - μm) • (ruledForm S hα).val + SmoothForm.mpullback (ruledSurface.proj S)
      (isContMDiff_ruledSurfaceAtlas S).contMDiff_proj (μm • η) := by
    simp only [ψ, Submodule.coe_add, Submodule.coe_smul, closedForms.coe_mpullback]
  -- On a fibre over a point of height `h`, the base part is `(μm + (μp - μm) h) ω_S`.
  have hβ (v : OnePoint ℂ) : S.o.IsPositive
      (μm • η + ((μp - μm) * OnePoint.circleMomentMap v circleLieGenerator) •
        hα.curvature).val := by
    have hpos : 0 < μm + (μp - μm) * OnePoint.fubiniStudyHeight v := by
      nlinarith [OnePoint.fubiniStudyHeight_nonneg v]
    have heq : μm • η + ((μp - μm) * OnePoint.circleMomentMap v circleLieGenerator) •
        hα.curvature = (μm + (μp - μm) * OnePoint.fubiniStudyHeight v) • η := by
      rw [hcurv, smul_smul, ← add_smul, OnePoint.circleMomentMap_apply_circleLieGenerator]
      congr 1
      field_simp
    rw [heq, Submodule.coe_smul]
    exact hη.smul hpos
  have (b : S) : Nonempty (Fiber ℂ ℂ (clutchingLineBundle (fun _ : Unit ↦ ruledSurfaceDisc S)
      (fun _ ↦ 1) Subsingleton.pairwise).Fiber ℂ b) :=
    ⟨(FiberBundle.homeomorphAt Circle _ b).symm 1⟩
  have hτ : (ruledSurfaceAtlas S).IsOrientedCompatible (isContMDiff_ruledSurfaceAtlas S) S.o
      (complexCurveOrientation ℂ (OnePoint ℂ)) ψ.val := by
    have := hα.isOrientedCompatible_smul_associatedForm_add
      OnePoint.isEquivariantMomentMap_neg_circleMomentMap
      OnePoint.mpullback_circle_smul_fubiniStudyForm OnePoint.isPositive_fubiniStudyForm
      (sub_pos.2 h) hβ
    -- The proof of smoothness is an argument of `IsOrientedCompatible`, so it is generalized
    -- before `ruledSurfaceAtlas S` is unfolded.
    suffices ∀ hA : (ruledSurfaceAtlas S).IsContMDiff ∞ (𝓡 2) 𝓘(ℝ, ℂ) ((𝓡 2).prod 𝓘(ℝ, ℂ)),
        (ruledSurfaceAtlas S).IsOrientedCompatible hA S.o
          (complexCurveOrientation ℂ (OnePoint ℂ)) ψ.val from this _
    rw [ruledSurfaceAtlas_def, hψ, ruledForm_val]
    -- `ruledSurface.proj S` is the projection of the charted total space by definition, and
    -- `ruledSurface S` has no lemma relating them.
    exact fun _ ↦ this
  refine ⟨ψ.val, hτ, ?_⟩
  rw [Subtype.coe_eta, map_add, _root_.map_smul, map_add, _root_.map_smul,
    ruledCoefficients_ruledForm, ruledCoefficients_mk_mpullback_proj]
  simp [integralTopForm_smul, hη1]

end RuledForm

end SymplecticGeometry

end

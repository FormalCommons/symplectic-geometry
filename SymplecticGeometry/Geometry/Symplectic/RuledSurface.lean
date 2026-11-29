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
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.RiemannSphere
import SymplecticGeometry.Geometry.Manifold.DeRham.Map
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ChernNumber.ChernWeil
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

The map is linear, and well defined on cohomology because it is assembled from Tau Ceti's
pull-back on de Rham cohomology `TauCeti.deRhamCohomology.map` and its integration on a compact
oriented manifold `TauCeti.deRhamCohomology.integral`, which is integration on compactly
supported cohomology read through `toDeRhamCohomology_bijective`. So Stokes's theorem enters
only through Tau Ceti.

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
  have hc : (chernNumber (S.o.toHomologicalOrientation (finrank_euclideanSpace_fin (n := 2)))
      (finrank_euclideanSpace_fin (n := 2)) ℂ (clutchingLineBundle
        (fun _ : Unit ↦ ruledSurfaceDisc S) (fun _ ↦ 1) Subsingleton.pairwise).Fiber : ℝ) = 1 := by
    rw [chernNumber_clutchingLineBundle, Fintype.sum_unique, Int.cast_one]
  have h := Bundle.chernNumber_eq_integral_curvature (clutchingMetric _ _ _ ∞)
    (clutchingMetric_inner_I_smul _ _ _ ∞) S.o hα
  rw [hc] at h
  simp only [ZeroMemClass.coe_zero, integralTopForm_zero, Submodule.coe_smul, integralTopForm_smul]
  rw [← h]

end RuledForm

end SymplecticGeometry

end

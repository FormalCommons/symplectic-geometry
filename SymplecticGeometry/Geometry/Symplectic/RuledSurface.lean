/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Classification
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.Map

/-!
# The coefficients of a degree-two class on the ruled surface

Let `S` be a closed connected oriented surface and `ruledSurface S` the nontrivial oriented
`S²`-bundle over it, with its two pole sections `poleSection S 0 _` and `poleSection S ∞ _`
through the fixed points of the circle action. This file defines the coefficients of a de Rham
class `a` of degree two on `ruledSurface S`,
`SymplecticGeometry.ruledCoefficients S a : ℝ × ℝ`: the integrals over `S`, for its orientation
`S.o`, of the pull-backs of `a` along the pole section through `0` (first component) and along
the pole section through `∞` (second component). Which of the two is `μ₊` in McDuff–Salamon's
notation is not fixed here.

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

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, Theorem 6.2.5.
-/

public section

open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable (S : ClosedConnectedOrientedSurface)

/-- **The coefficients of a degree-two class on the ruled surface.** For a de Rham class `a` of
degree two on `ruledSurface S`, the pair of integrals over `S`, for its orientation `S.o`, of the
pull-backs of `a` along the pole section through `0` and along the pole section through `∞`. -/
noncomputable def ruledCoefficients :
    deRhamCohomology ((𝓡 2).prod 𝓘(ℝ, ℂ)) (ruledSurface S) 2 →ₗ[ℝ] ℝ × ℝ :=
  (deRhamCohomology.integral S.o ∘ₗ deRhamCohomology.map
      (poleSection S ((0 : ℂ) : OnePoint ℂ) OnePoint.circle_smul_zero)
      (contMDiff_poleSection S OnePoint.circle_smul_zero) 2).prod
    (deRhamCohomology.integral S.o ∘ₗ deRhamCohomology.map
      (poleSection S OnePoint.infty OnePoint.circle_smul_infty)
      (contMDiff_poleSection S OnePoint.circle_smul_infty) 2)

/-- The coefficients of a class `a` are the integrals over `S` of its pull-backs along the pole
section through `0` (first component) and along the pole section through `∞` (second
component). -/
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
over `S` of the pull-backs of `φ` along the pole section through `0` (first component) and along
the pole section through `∞` (second component). -/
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

end SymplecticGeometry

end

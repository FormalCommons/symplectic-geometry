/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat.Form
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Integration
import SymplecticGeometry.Geometry.Manifold.DeRham.SphereBundle

/-!
# The two integrals of `κ π^* ω_S + t Θ` on the pulled-back flat sphere bundle

Let `S` be a closed connected oriented surface, `f : S → torus` a smooth map, `π` the projection
of the pull-back `SymplecticGeometry.flatSphereBundle.pullback f` of the flat sphere bundle, and
`Θ = SymplecticGeometry.flatSphereBundle.pullback.fiberForm f` its fibre form
(`SphereBundle/Flat/Form.lean`). For a two-form `ω_S` on `S` and real numbers `κ` and `t`, this
file computes the two numbers that fix the de Rham class of `ω = κ π^* ω_S + t Θ`.

* Its integral along every fibre inclusion of a chart of the atlas `Bundle.unitVectorsAtlas`,
  for the orientation `complexCurveOrientation ℂ (OnePoint ℂ)` of the Riemann sphere, is `t`.
  Indeed `Θ` restricts to the Fubini–Study form on the fibres
  (`flatSphereBundle.pullback.restrictsTo_fiberForm`), so it has fibre integral `1`
  (`TauCeti.MapFiber.Atlas.RestrictsTo.hasFiberIntegralOne`), and `π^* ω_S` vanishes on the
  fibres (`TauCeti.MapFiber.Atlas.IsContMDiff.HasFiberIntegralAt.smul_mpullback_add_smul`).
* For an orientation `oM` of the total space that one chart carries to the product of `S.o` and
  of `complexCurveOrientation ℂ (OnePoint ℂ)`, `∫ ω ∧ ω = 2 κ t ∫_S ω_S`. This is the general
  expansion `SymplecticGeometry.integralTopForm_wedge_self_smul_mpullback_add_smul`
  (`DeRham/SphereBundle.lean`) for a closed form of fibre integral `1` and `Θ ∧ Θ = 0`
  (`flatSphereBundle.pullback.wedge_fiberForm_self`).

## Main results

* `flatSphereBundle.pullback.hasFiberIntegralOne_fiberForm`: `Θ` has fibre integral `1`.
* `flatSphereBundle.pullback.hasFiberIntegralAt_smul_mpullback_add_smul_fiberForm`:
  `κ π^* ω_S + t Θ` has fibre integral `t` at every chart.
* `flatSphereBundle.pullback.integralTopForm_wedge_self_smul_mpullback_add_smul_fiberForm`:
  `∫ (κ π^* ω_S + t Θ) ∧ (κ π^* ω_S + t Θ) = 2 κ t ∫_S ω_S`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Exercises 6.2.8 and 6.2.9.
-/

public section

namespace SymplecticGeometry

open _root_.Bundle Module TauCeti ClosedConnectedOrientedSurface
open SymplecticGeometry.Bundle (UnitVectors unitVectorsAtlas)
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {S : ClosedConnectedOrientedSurface} (f : C^∞⟮𝓡 2, S; 𝓡 2, torus⟯)

namespace flatSphereBundle.pullback

/-- The fibre form `Θ` of the pull-back of the flat sphere bundle has **fibre integral `1`**: its
integral along the fibre inclusion of every chart of `unitVectorsAtlas`, for the complex
orientation of the Riemann sphere, is `1`, the area of the Fubini–Study form. -/
theorem hasFiberIntegralOne_fiberForm :
    (isContMDiff_unitVectorsAtlas f).HasFiberIntegralOne
      (complexCurveOrientation ℂ (OnePoint ℂ)) (fiberForm f) :=
  (restrictsTo_fiberForm f).hasFiberIntegralOne (isContMDiff_unitVectorsAtlas f)

/-- **The fibre integral of `κ π^* ω_S + t Θ`.** For a two-form `ω_S` on `S` and real numbers
`κ` and `t`, the form `κ π^* ω_S + t Θ` on the pull-back of the flat sphere bundle has integral
`t` along the fibre inclusion of the chart of `unitVectorsAtlas` at `x` over every point of its
base set, for the complex orientation of the Riemann sphere. -/
theorem hasFiberIntegralAt_smul_mpullback_add_smul_fiberForm (κ t : ℝ)
    (ω_S : SmoothForm (𝓡 2) S ℝ 2) (x : S) :
    (isContMDiff_unitVectorsAtlas f).HasFiberIntegralAt (complexCurveOrientation ℂ (OnePoint ℂ))
      x t (κ • SmoothForm.mpullback UnitVectors.proj
        (isContMDiff_unitVectorsAtlas f).contMDiff_proj ω_S + t • fiberForm f) := by
  simpa only [mul_one] using
    ((hasFiberIntegralOne_fiberForm f).hasFiberIntegralAt x).smul_mpullback_add_smul two_ne_zero
      κ t ω_S

/-- **The integral of the square of `κ π^* ω_S + t Θ`.** For a two-form `ω_S` on `S`, real
numbers `κ` and `t`, and an orientation `oM` of the pull-back of the flat sphere bundle that the
chart of `unitVectorsAtlas` at some point `x` carries, on its source, to the product of `S.o` and
of the complex orientation of the Riemann sphere, the integral of
`(κ π^* ω_S + t Θ) ∧ (κ π^* ω_S + t Θ)` for `oM` is `2 κ t ∫_S ω_S`. -/
theorem integralTopForm_wedge_self_smul_mpullback_add_smul_fiberForm
    (oM : Manifold.Orientation
      𝓘(ℝ, Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) - 1) → ℝ)
      (pullback f) (Fin (2 + 2)))
    (x : S) (hoM : ∀ p ∈
      ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt x).source,
      Manifold.Orientation.IsOrientationPreservingAt oM
        (S.o.prod (complexCurveOrientation ℂ (OnePoint ℂ)))
        ((unitVectorsAtlas ((f : S → torus) *ᵖ flatVectorBundleCore.Fiber)).trivAt x) p)
    (κ t : ℝ) (ω_S : SmoothForm (𝓡 2) S ℝ 2) :
    integralTopForm oM (SmoothForm.wedge
      (κ • SmoothForm.mpullback UnitVectors.proj
        (isContMDiff_unitVectorsAtlas f).contMDiff_proj ω_S + t • fiberForm f)
      (κ • SmoothForm.mpullback UnitVectors.proj
        (isContMDiff_unitVectorsAtlas f).contMDiff_proj ω_S + t • fiberForm f)).val =
      2 * κ * t * integralTopForm S.o ω_S.val := by
  have h := integralTopForm_wedge_self_smul_mpullback_add_smul
    (Θ := ⟨fiberForm f, (SmoothForm.isClosed_iff_mem_closedForms _).1 (isClosed_fiberForm f)⟩)
    (isContMDiff_unitVectorsAtlas f) S.o oM x hoM
    ((hasFiberIntegralOne_fiberForm f).hasFiberIntegralAt x) κ t ω_S
  rw [h, SmoothForm.coe_wedge, wedge_fiberForm_self f, integralTopForm_zero, mul_zero, add_zero,
    mul_one]

end flatSphereBundle.pullback

end SymplecticGeometry

end

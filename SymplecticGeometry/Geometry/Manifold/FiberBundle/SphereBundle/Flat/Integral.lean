/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.SphereBundle.Flat.Form
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Integration
import SymplecticGeometry.Geometry.Manifold.DeRham.Basic
import SymplecticGeometry.Geometry.Manifold.DeRham.SphereBundle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere

/-!
# The two integrals of `κ π^* ω_S + t Θ` on the pulled-back flat sphere bundle

Let `S` be a closed connected oriented surface, `f : S → torus` a smooth map, `π` the projection
of the pull-back `SymplecticGeometry.flatSphereBundle.pullback f` of the flat sphere bundle, and
`Θ = SymplecticGeometry.flatSphereBundle.pullback.fiberForm f` its fibre form
(`SphereBundle/Flat/Form.lean`). For a two-form `ω_S` on `S` and real numbers `κ` and `t`, this
file computes the two numbers that fix the de Rham class of `ω = κ π^* ω_S + t Θ`.

* Its integral along every fibre inclusion of a chart of the atlas `Bundle.unitVectorsAtlas`,
  for the orientation `complexCurveOrientation ℂ (OnePoint ℂ)` of the Riemann sphere, is `t`.
  The fibre inclusions pull `π^* ω_S` back to `0`, as `π` is constant on the fibres
  (`Bundle.Trivialization.smoothForm_mpullback_fiberInclusionMap_mpullback_eq_zero`), and pull
  `Θ` back to the Fubini–Study form `σ₀` (`flatSphereBundle.pullback.restrictsTo_fiberForm`),
  whose integral is `1` (Tau Ceti's `OnePoint.integralTopForm_fubiniStudyForm`).
* For an orientation `oM` of the total space that one chart carries to the product of `S.o` and
  of `complexCurveOrientation ℂ (OnePoint ℂ)`, `∫ ω ∧ ω = 2 κ t ∫_S ω_S`. Indeed `Θ ∧ Θ = 0`
  (`flatSphereBundle.pullback.wedge_fiberForm_self`), `π^* ω_S ∧ π^* ω_S` is the pull-back of a
  four-form on a surface, so it vanishes, and the two cross terms are equal since two-forms
  commute. The remaining integral `∫ Θ ∧ π^* ω_S = ∫_S ω_S` is
  `SymplecticGeometry.integralTopForm_wedge_mpullback` (`DeRham/SphereBundle.lean`) for a closed
  form of fibre integral `1`. The expansion is that of the proof of
  `SymplecticGeometry.integralTopForm_wedge_self_eq_sq_sub_sq` (`Symplectic/RuledSurface.lean`).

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
  MapFiber.Atlas.IsContMDiff.hasFiberIntegralOne_def.2 fun _ ↦
    MapFiber.Atlas.IsContMDiff.hasFiberIntegralAt_def.2 fun _ hb ↦ by
      rw [MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral_def,
        (restrictsTo_fiberForm f).mpullback_fiberInclusionMap_eq (isContMDiff_unitVectorsAtlas f),
        complexCurveOrientation_def]
      exact OnePoint.integralTopForm_fubiniStudyForm

/-- **The fibre integral of `κ π^* ω_S + t Θ`.** For a two-form `ω_S` on `S` and real numbers
`κ` and `t`, the form `κ π^* ω_S + t Θ` on the pull-back of the flat sphere bundle has integral
`t` along the fibre inclusion of the chart of `unitVectorsAtlas` at `x` over every point of its
base set, for the complex orientation of the Riemann sphere. -/
theorem hasFiberIntegralAt_smul_mpullback_add_smul_fiberForm (κ t : ℝ)
    (ω_S : SmoothForm (𝓡 2) S ℝ 2) (x : S) :
    (isContMDiff_unitVectorsAtlas f).HasFiberIntegralAt (complexCurveOrientation ℂ (OnePoint ℂ))
      x t (κ • SmoothForm.mpullback UnitVectors.proj
        (isContMDiff_unitVectorsAtlas f).contMDiff_proj ω_S + t • fiberForm f) :=
  MapFiber.Atlas.IsContMDiff.hasFiberIntegralAt_def.2 fun _ hb ↦ by
    have h := (hasFiberIntegralOne_fiberForm f).fiberInclusionIntegral_eq_one hb
    rw [MapFiber.Atlas.IsContMDiff.fiberInclusionIntegral_def] at h ⊢
    rw [map_add, map_smul, map_smul,
      Trivialization.smoothForm_mpullback_fiberInclusionMap_mpullback_eq_zero _ _ _ two_ne_zero,
      smul_zero, zero_add, Submodule.coe_smul, integralTopForm_smul, h, mul_one]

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
  set Θ := fiberForm f
  set πω := SmoothForm.mpullback UnitVectors.proj (isContMDiff_unitVectorsAtlas f).contMDiff_proj
    ω_S
  -- `Θ ∧ Θ = 0`, and `π^* ω_S ∧ π^* ω_S = π^* (ω_S ∧ ω_S) = 0` as a four-form on a surface.
  have hΘΘ : SmoothForm.wedge Θ Θ = 0 :=
    Subtype.ext ((SmoothForm.coe_wedge _ _).trans (wedge_fiberForm_self f))
  have hππ : SmoothForm.wedge πω πω = 0 := by
    rw [← SmoothForm.mpullback_wedge, SmoothForm.eq_zero_of_finrank_lt (by simp)
      (SmoothForm.wedge ω_S ω_S), map_zero]
  have hsq : SmoothForm.wedge (κ • πω + t • Θ) (κ • πω + t • Θ) =
      (2 * κ * t) • SmoothForm.wedge Θ πω := by
    have hc : SmoothForm.wedge πω Θ = SmoothForm.wedge Θ πω :=
      SmoothForm.wedge_comm_of_even even_two πω Θ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hΘΘ, hππ, hc,
      smul_zero, zero_add, add_zero]
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  have hΘπ := integralTopForm_wedge_mpullback (Θ := ⟨Θ, (SmoothForm.isClosed_iff_mem_closedForms
      _).1 (isClosed_fiberForm f)⟩) (isContMDiff_unitVectorsAtlas f) S.o oM x hoM
    ((hasFiberIntegralOne_fiberForm f).hasFiberIntegralAt x) ω_S
  rw [hsq, Submodule.coe_smul, integralTopForm_smul, hΘπ, one_mul]

end flatSphereBundle.pullback

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Maps on `ℝ × Q` whose lines are integral curves

Let `φ : ℝ × Q → M` be differentiable at `(t, q)`. The velocity at `t` of its line
`s ↦ φ (s, q)` is the differential of `φ` at `(t, q)` applied to the unit vector `(1, 0)` of
the factor `ℝ` (Tau Ceti's `MDifferentiableAt.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero`).
So if that line is an integral curve of a vector field `Y` near `t`, the differential of `φ`
sends `(1, 0)` to `Y (φ (t, q))` (`IsMIntegralCurveAt.mfderiv_apply_one_zero`). Flows of vector
fields out of a hypersurface, such as Liouville collars, are maps of this kind.

## Main results

* `IsMIntegralCurveAt.mfderiv_apply_one_zero`: a map on `ℝ × Q`, differentiable at `(t, q)`,
  whose line through `(t, q)` is an integral curve of `Y` near `t`, sends `(1, 0)` to the field.
-/

public section

open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q]

/-- If `φ : ℝ × Q → M` is differentiable at `(t, q)` and its line `s ↦ φ (s, q)` is an integral
curve of `Y` near `t`, then the differential of `φ` at `(t, q)` sends the unit vector `(1, 0)` of
the factor `ℝ` to `Y (φ (t, q))`. -/
theorem IsMIntegralCurveAt.mfderiv_apply_one_zero {Y : (x : M) → TangentSpace I x}
    {φ : ℝ × Q → M} {t : ℝ} {q : Q} (hγ : IsMIntegralCurveAt (fun s ↦ φ (s, q)) Y t)
    (hφ : MDifferentiableAt (𝓘(ℝ).prod J) I φ (t, q)) :
    mfderiv (𝓘(ℝ).prod J) I φ (t, q) (1, 0) = Y (φ (t, q)) := by
  have hv := hφ.curveVelocity_eq_mfderiv_uncurry_apply_mk_zero (f := Function.curry φ)
    (hasDerivAt_id t)
  rw [Function.uncurry_curry, id_eq] at hv
  simp only [Function.curry_apply] at hv
  rw [← hv, ← TauCeti.Manifold.curveVelocityWithin_univ]
  exact TauCeti.Manifold.curveVelocityWithin_eq_of_hasMFDerivWithinAt
    hγ.hasMFDerivAt.hasMFDerivWithinAt uniqueDiffWithinAt_univ

end

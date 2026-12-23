/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.Add

/-!
# Functions whose difference has derivative zero

Two functions whose difference has derivative zero at a point have the same derivative there,
with no differentiability assumed. This is the one-variable case of
`HasFDerivAt.fderiv_eq_fderiv_of_sub` (`SymplecticGeometry/Analysis/Calculus/FDeriv/Add.lean`).

## Main results

* `HasDerivAt.deriv_eq_deriv_of_sub`: if `y ↦ f y - g y` has derivative `0` at `x`, then
  `deriv f x = deriv g x`.
-/

public section

/-- **Functions whose difference has derivative zero have the same derivative.** If
`y ↦ f y - g y` has derivative `0` at `x`, then `deriv f x = deriv g x`; neither `f` nor `g` need
be differentiable at `x`, since each is differentiable there exactly when the other is. This is
the case `E = 𝕜` of `HasFDerivAt.fderiv_eq_fderiv_of_sub`. -/
theorem HasDerivAt.deriv_eq_deriv_of_sub {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : 𝕜 → F} {x : 𝕜}
    (h : HasDerivAt (fun y ↦ f y - g y) 0 x) : _root_.deriv f x = _root_.deriv g x := by
  have h' : HasFDerivAt (fun y ↦ f y - g y) (0 : 𝕜 →L[𝕜] F) x := by
    simpa only [ContinuousLinearMap.toSpanSingleton_zero] using h.hasFDerivAt
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, h'.fderiv_eq_fderiv_of_sub]

end

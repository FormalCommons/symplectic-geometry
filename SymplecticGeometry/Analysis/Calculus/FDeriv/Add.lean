/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Functions whose difference has differential zero

Two functions whose difference has differential zero at a point have the same differential
there, with no differentiability assumed: where one of them is differentiable, so is the other,
and elsewhere both differentials are zero by convention.

## Main results

* `HasFDerivAt.fderiv_eq_fderiv_of_sub`: if `y ↦ f y - g y` has differential `0` at `x`, then
  `fderiv 𝕜 f x = fderiv 𝕜 g x`.
-/

public section

/-- **Functions whose difference has differential zero have the same differential.** If
`y ↦ f y - g y` has differential `0` at `x`, then `fderiv 𝕜 f x = fderiv 𝕜 g x`; neither `f` nor
`g` need be differentiable at `x`, since each is differentiable there exactly when the other
is. -/
theorem HasFDerivAt.fderiv_eq_fderiv_of_sub {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f g : E → F} {x : E} (h : HasFDerivAt (fun y ↦ f y - g y) (0 : E →L[𝕜] F) x) :
    fderiv 𝕜 f x = fderiv 𝕜 g x := by
  have hf : f = fun y ↦ (f y - g y) + g y := funext fun y ↦ (sub_add_cancel (f y) (g y)).symm
  by_cases hg : DifferentiableAt 𝕜 g x
  · rw [hf, fderiv_fun_add h.differentiableAt hg, h.fderiv, zero_add]
  · have hf' : ¬ DifferentiableAt 𝕜 f x := by
      rwa [hf, h.differentiableAt.fun_add_iff_right]
    rw [fderiv_zero_of_not_differentiableAt hf', fderiv_zero_of_not_differentiableAt hg]

end

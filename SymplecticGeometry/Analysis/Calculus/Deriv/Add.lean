/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Functions whose difference has derivative zero

Two functions whose difference has derivative zero at a point have the same derivative there,
with no differentiability assumed: where one of them is differentiable, so is the other, and
elsewhere both derivatives are zero by convention.

## Main results

* `HasDerivAt.deriv_eq_deriv_of_sub`: if `y ↦ f y - g y` has derivative `0` at `x`, then
  `deriv f x = deriv g x`.
-/

public section

/-- **Functions whose difference has derivative zero have the same derivative.** If
`y ↦ f y - g y` has derivative `0` at `x`, then `deriv f x = deriv g x`; neither `f` nor `g` need
be differentiable at `x`, since each is differentiable there exactly when the other is. -/
theorem HasDerivAt.deriv_eq_deriv_of_sub {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : 𝕜 → F} {x : 𝕜}
    (h : HasDerivAt (fun y ↦ f y - g y) 0 x) : _root_.deriv f x = _root_.deriv g x := by
  by_cases hg : DifferentiableAt 𝕜 g x
  · have hf : HasDerivAt f (0 + _root_.deriv g x) x := (h.add hg.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (sub_add_cancel (f y) (g y)).symm)
    rw [hf.deriv, zero_add]
  · have hf : ¬ DifferentiableAt 𝕜 f x := fun hf ↦
      hg ((hf.sub h.differentiableAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (sub_sub_cancel (f y) (g y)).symm))
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg]

end

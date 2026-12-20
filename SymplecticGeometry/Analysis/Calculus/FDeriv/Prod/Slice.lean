/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Partial derivatives of a map of two scalar variables

For a map `f : 𝕜 × 𝕜 → G` differentiable at `z`, its derivative at `z` applied to the
coordinate vectors `(1, 0)` and `(0, 1)` is the derivative of the slices `r ↦ f (r, z.2)` and
`t ↦ f (z.1, t)`: `fderiv_apply_one_zero_eq_deriv` and `fderiv_apply_zero_one_eq_deriv`. They
read Tau Ceti's `TauCeti.fderiv_slice_left` and `TauCeti.fderiv_slice_right` on these vectors.
-/

public section

namespace SymplecticGeometry

variable {𝕜 G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {f : 𝕜 × 𝕜 → G} {z : 𝕜 × 𝕜}

/-- The derivative of a map of two scalar variables along `(1, 0)` is the derivative of its slice
in the first variable. -/
theorem fderiv_apply_one_zero_eq_deriv (hf : DifferentiableAt 𝕜 f z) :
    fderiv 𝕜 f z (1, 0) = deriv (fun r ↦ f (r, z.2)) z.1 := by
  rw [← fderiv_apply_one_eq_deriv, TauCeti.fderiv_slice_left hf]
  simp

/-- The derivative of a map of two scalar variables along `(0, 1)` is the derivative of its slice
in the second variable. -/
theorem fderiv_apply_zero_one_eq_deriv (hf : DifferentiableAt 𝕜 f z) :
    fderiv 𝕜 f z (0, 1) = deriv (fun t ↦ f (z.1, t)) z.2 := by
  rw [← fderiv_apply_one_eq_deriv, TauCeti.fderiv_slice_right hf]
  simp

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Translation

/-!
# The derivative of a periodic map into a manifold

If a map `u` from a real normed space `E` to a manifold is periodic of period `c`, that is
`u (z + c) = u z` for every `z`, then its derivative is periodic too:
`mfderiv 𝓘(ℝ, E) I u (z + c) = mfderiv 𝓘(ℝ, E) I u z` (`Function.Periodic.mfderiv`). Both sides
are linear maps from `E` to the model space of the manifold, since the tangent spaces at the two
points are the same by definition.

This is the manifold version of Tau Ceti's `Function.Periodic.fderiv`, and its proof is the same,
through Tau Ceti's `TauCeti.mfderiv_comp_add_right` in place of `fderiv_comp_add_right`.
-/

public section

open scoped Manifold

namespace Function.Periodic

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] {u : E → M} {c : E}

/-- The derivative of a periodic map from a real normed space to a manifold is periodic: if
`u (w + c) = u w` for every `w`, then the derivatives of `u` at `z + c` and at `z` agree. -/
protected theorem mfderiv (hu : Periodic u c) (z : E) :
    mfderiv 𝓘(ℝ, E) I u (z + c) = mfderiv 𝓘(ℝ, E) I u z := by
  rw [← TauCeti.mfderiv_comp_add_right, hu.funext]

end Function.Periodic

end

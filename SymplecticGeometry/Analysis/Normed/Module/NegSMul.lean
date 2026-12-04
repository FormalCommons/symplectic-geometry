/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module

/-!
# Vectors near `v` are not nonpositive multiples of `v`

In a real seminormed space, every `-μ • v` with `0 ≤ μ` lies at distance `(1 + μ) * ‖v‖` from
`v`. So a vector `w` with `‖w - v‖ < ‖v‖` is not of that form
(`SymplecticGeometry.ne_neg_smul_of_norm_sub_lt`).
-/

public section

namespace SymplecticGeometry

/-- A vector at distance less than `‖v‖` from `v` is not a nonpositive multiple of `v`. -/
theorem ne_neg_smul_of_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} (h : ‖w - v‖ < ‖v‖) {μ : ℝ} (hμ : 0 ≤ μ) : w ≠ -μ • v := by
  rintro rfl
  have : ‖-μ • v - v‖ = (1 + μ) * ‖v‖ := by
    rw [show -μ • v - v = -(1 + μ) • v by module, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg v]

end SymplecticGeometry

end

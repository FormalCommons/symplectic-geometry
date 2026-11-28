/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness of the real logarithm on the positive reals

Mathlib's `Real.contDiffOn_log` states that `Real.log` is `C^n` on `{0}ᶜ`. This file restricts
it to the open half-line `(0, ∞)` (`Real.contDiffOn_log_Ioi`), the domain on which the
logarithm is usually composed with positive quantities such as squared norms.
-/

public section

open scoped ContDiff

namespace Real

/-- The real logarithm is `C^n` on `(0, ∞)`, for every order `n`. -/
theorem contDiffOn_log_Ioi {n : ℕ∞ω} : ContDiffOn ℝ n log (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_log.2 (ne_of_gt hx)).contDiffWithinAt

end Real

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smoothness of the real logarithm on the positive reals

Mathlib's `Real.contDiffOn_log` states that `Real.log` is `C^n` on `{0}ᶜ`. This file restricts
it to the open half-line `(0, ∞)` (`Real.contDiffOn_log_Ioi`), the domain on which the
logarithm is usually composed with positive quantities such as squared norms.

It also treats `u ↦ √(log (u / δ))` for `δ > 0`, which vanishes at `δ`: it is continuous on
`[δ, ∞)` (`Real.continuousOn_sqrt_log_div`), and its derivative at `u > δ` is
`1 / (2 u √(log (u / δ)))` (`Real.hasDerivAt_sqrt_log_div`). Finally, the derivative of
`r ↦ -log (c - r)` at `r < c` is `(c - r)⁻¹` (`Real.hasDerivAt_neg_log_sub`).
-/

public section

open scoped ContDiff

namespace Real

/-- The real logarithm is `C^n` on `(0, ∞)`, for every order `n`. -/
theorem contDiffOn_log_Ioi {n : ℕ∞ω} : ContDiffOn ℝ n log (Set.Ioi 0) :=
  fun _ hx ↦ (contDiffAt_log.2 (ne_of_gt hx)).contDiffWithinAt

variable {δ : ℝ}

/-- For `δ > 0`, `u ↦ √(log (u / δ))` is continuous on `[δ, ∞)`. -/
theorem continuousOn_sqrt_log_div (hδ : 0 < δ) :
    ContinuousOn (fun u ↦ √(log (u / δ))) (Set.Ici δ) := by
  refine (ContinuousOn.log (continuousOn_id.div_const δ) fun u hu ↦ ?_).sqrt
  have : 0 < u / δ := div_pos (hδ.trans_le hu) hδ
  exact this.ne'

/-- The derivative of `u ↦ √(log (u / δ))` at `u > δ > 0` is `1 / (2 u √(log (u / δ)))`. -/
theorem hasDerivAt_sqrt_log_div (hδ : 0 < δ) {u : ℝ} (hu : δ < u) :
    HasDerivAt (fun u ↦ √(log (u / δ))) (1 / (2 * u * √(log (u / δ)))) u := by
  have hu₀ : 0 < u := hδ.trans hu
  have hL : 0 < log (u / δ) := log_pos ((one_lt_div hδ).2 hu)
  have h := (((hasDerivAt_id' u).div_const δ).log (div_pos hu₀ hδ).ne').sqrt hL.ne'
  convert h using 1
  field_simp

/-- For `r < c`, the derivative of `r ↦ -log (c - r)` at `r` is `(c - r)⁻¹`. -/
theorem hasDerivAt_neg_log_sub {c r : ℝ} (hr : r < c) :
    HasDerivAt (fun r ↦ -log (c - r)) (c - r)⁻¹ r :=
  (((hasDerivAt_id' r).const_sub c).log (sub_ne_zero.2 hr.ne')).neg.congr_deriv (by simp [neg_div])

end Real

end

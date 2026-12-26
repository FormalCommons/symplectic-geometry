/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Normed division rings: points and inverses on either side of a circle

In a normed division ring, the norm of an inverse is the inverse of the norm (Mathlib's
`norm_inv`). So a point `a` with `‖a‖ < r` is never the inverse of a nonzero point `b` with
`‖b‖ < r⁻¹`, since that inverse has norm greater than `r` (`ne_inv_of_norm_lt`). This separates
the two charts of the Riemann sphere around the circle of radius `r`.
-/

public section

/-- A point `a` with `‖a‖ < r` is not the inverse of a point `b ≠ 0` with `‖b‖ < r⁻¹`. -/
theorem ne_inv_of_norm_lt {𝕜 : Type*} [NormedDivisionRing 𝕜] {a b : 𝕜} {r : ℝ} (ha : ‖a‖ < r)
    (hb : ‖b‖ < r⁻¹) (hb0 : b ≠ 0) : a ≠ b⁻¹ := by
  rintro rfl
  have hr : 0 < r := (norm_nonneg _).trans_lt ha
  rw [norm_inv] at ha
  exact ha.not_gt ((lt_inv_comm₀ (norm_pos_iff.2 hb0) hr).1 hb)

end

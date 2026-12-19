/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Segments in a real normed space

A complement to Mathlib's `Mathlib.Analysis.Normed.Module.Convex`: in a real normed space, the
segment from `x` to `x + t • v`, for `t ≥ 0`, lies in the closed ball of radius `s` about `x`
as soon as `t * ‖v‖ ≤ s` (`segment_add_smul_subset_closedBall`). It follows from Mathlib's
`segment_subset_closedBall_left`, and is kept in the root namespace next to it.
-/

public section

open Metric

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space, for `t ≥ 0` and `t * ‖v‖ ≤ s`, the segment from `x` to `x + t • v`
lies in the closed ball of radius `s` about `x`. -/
theorem segment_add_smul_subset_closedBall {x v : E} {t s : ℝ} (ht : 0 ≤ t)
    (hts : t * ‖v‖ ≤ s) : segment ℝ x (x + t • v) ⊆ closedBall x s :=
  (segment_subset_closedBall_left _ _).trans (closedBall_subset_closedBall (by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht]
    exact hts))

end

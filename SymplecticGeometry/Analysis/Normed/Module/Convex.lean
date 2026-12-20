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
`segment_subset_closedBall_left`, and is kept in the root namespace next to it. Also, the point
`(1 - c) • p + c • q` of the segment from `p` to `q`, for `c ∈ [0, 1]`, is at distance at most
`‖y - q‖ + ‖p - q‖` from any `y` (`norm_sub_smul_add_smul_le`).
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

/-- For `c ∈ [0, 1]`, the distance from `y` to the point `(1 - c) • p + c • q` of the segment from
`p` to `q` is at most `‖y - q‖ + ‖p - q‖`. -/
theorem norm_sub_smul_add_smul_le {p q y : E} {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ‖y - ((1 - c) • p + c • q)‖ ≤ ‖y - q‖ + ‖p - q‖ := by
  have h : y - ((1 - c) • p + c • q) = (y - q) - (1 - c) • (p - q) := by
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hc.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hc.1])

end

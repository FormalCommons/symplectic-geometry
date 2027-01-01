/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.RCLike.OperatorNorm

/-!
# The operator norm of a real-linear map out of an `RCLike` field

A continuous real-linear map `L` out of an `RCLike` field `K` is controlled by its values on any
vector `w` and on `w I`: `‖L‖ ‖w‖ ≤ ‖L w‖ + ‖L (w I)‖`. For `w = 1` this is Tau Ceti's
`ContinuousLinearMap.norm_apply_le_norm_one_add_norm_I`, and the general case follows from it
applied to `L` precomposed with multiplication by `w`.

## Main results

* `ContinuousLinearMap.opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I`: the bound above.
-/

public section

namespace ContinuousLinearMap

variable {K V : Type*} [RCLike K] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- A real-linear map out of an `RCLike` field is controlled by its values on any `w` and on
`w I`: `‖L‖ ‖w‖ ≤ ‖L w‖ + ‖L (w I)‖`. -/
theorem opNorm_mul_norm_le_norm_apply_add_norm_apply_mul_I (L : K →L[ℝ] V) (w : K) :
    ‖L‖ * ‖w‖ ≤ ‖L w‖ + ‖L (w * RCLike.I)‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  rw [← le_div_iff₀ (norm_pos_iff.2 hw)]
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  have h := (L.comp (w • ContinuousLinearMap.id ℝ K)).norm_apply_le_norm_one_add_norm_I (v / w)
  rw [div_mul_comm, mul_comm]
  simpa [mul_div_cancel₀ _ hw] using h

end ContinuousLinearMap

end

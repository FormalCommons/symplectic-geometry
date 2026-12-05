/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# The squared norm in a seminormed group

In a seminormed group, the set of the points `z` with `c * ‖z‖ ^ 2 < 1` is open, for every real
`c` (`SymplecticGeometry.isOpen_setOf_mul_norm_sq_lt`). For `c > 0` it is the open ball of
radius `1 / √c` about `0`, and for `c ≤ 0` it is the whole space. Such sets describe discs of a
given area, as in the disc bundles of a line bundle.

If `‖v‖ ≤ A` and `‖u - v‖ ≤ B`, then `‖u‖ ^ 2 ≤ 2 (A ^ 2 + B ^ 2)`
(`SymplecticGeometry.norm_sq_le_of_norm_le_of_norm_sub_le`): a perturbation `u` of `v`, bounded
in squared norms.
-/

public section

namespace SymplecticGeometry

/-- The set of the points `z` of a seminormed group with `c ‖z‖² < 1` is open. -/
theorem isOpen_setOf_mul_norm_sq_lt {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) :
    IsOpen {z : E | c * ‖z‖ ^ 2 < 1} :=
  isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const

/-- In a seminormed group, if `‖v‖ ≤ A` and `‖u - v‖ ≤ B`, then `‖u‖ ^ 2 ≤ 2 (A ^ 2 + B ^ 2)`. -/
theorem norm_sq_le_of_norm_le_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {u v : E}
    {A B : ℝ} (hv : ‖v‖ ≤ A) (huv : ‖u - v‖ ≤ B) : ‖u‖ ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg u)
    ((norm_le_norm_add_norm_sub' u v).trans (add_le_add hv huv)) 2).trans add_sq_le

end SymplecticGeometry

end

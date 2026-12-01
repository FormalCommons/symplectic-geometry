/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Strict sublevel sets of a multiple of the squared norm

In a seminormed group, the set of the points `z` with `c * ‖z‖ ^ 2 < 1` is open, for every real
`c` (`SymplecticGeometry.isOpen_setOf_mul_norm_sq_lt`). For `c > 0` it is the open ball of
radius `1 / √c` about `0`, and for `c ≤ 0` it is the whole space. Such sets describe discs of a
given area, as in the disc bundles of a line bundle.
-/

public section

namespace SymplecticGeometry

/-- The set of the points `z` of a seminormed group with `c ‖z‖² < 1` is open. -/
theorem isOpen_setOf_mul_norm_sq_lt {E : Type*} [SeminormedAddCommGroup E] (c : ℝ) :
    IsOpen {z : E | c * ‖z‖ ^ 2 < 1} :=
  isOpen_lt (continuous_const.mul (continuous_norm.pow 2)) continuous_const

end SymplecticGeometry

end

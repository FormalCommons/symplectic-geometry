/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.OrderClosed

/-!
# Inequalities on a closed ball from the open ball

A complement to Mathlib's `Mathlib.Analysis.Normed.Module.RCLike.Real`. In a real seminormed
space, the closed ball of nonzero radius `r` about `x` is the closure of the open ball
(`closure_ball`). So an inequality `f w ≤ g w` between two functions with values in an
order-closed space, which holds on the open ball, holds at every point `z` of the closed ball
where both functions are continuous within the open ball
(`ContinuousWithinAt.closedBall_le`). This is `ContinuousWithinAt.closure_le` with the closure
of the ball written out.

## Main results

* `ContinuousWithinAt.closedBall_le`: an inequality on `ball x r` extends by continuity to
  `closedBall x r`, for `r ≠ 0`.
-/

public section

open Metric

variable {E α : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace α]
  [Preorder α] [OrderClosedTopology α]

/-- If `f w ≤ g w` for every `w` in the open ball of radius `r ≠ 0` about `x`, then `f z ≤ g z`
at every point `z` of the closed ball where `f` and `g` are continuous within the open ball. -/
theorem ContinuousWithinAt.closedBall_le {f g : E → α} {x z : E} {r : ℝ} (hr : r ≠ 0)
    (hz : z ∈ closedBall x r) (hf : ContinuousWithinAt f (ball x r) z)
    (hg : ContinuousWithinAt g (ball x r) z) (h : ∀ w ∈ ball x r, f w ≤ g w) : f z ≤ g z :=
  hf.closure_le (by rwa [closure_ball x hr]) hg h

end

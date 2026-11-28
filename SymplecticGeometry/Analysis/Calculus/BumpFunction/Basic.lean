/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Smooth bump functions vanish near each point outside their outer ball

A bump function `f : ContDiffBump c` is `0` on a neighbourhood of every point `x` with
`f.rOut < dist x c` (`ContDiffBump.eventuallyEq_zero_of_rOut_lt_dist`), since such a point lies
outside `tsupport f = closedBall c f.rOut`. This complements Mathlib's
`ContDiffBump.eventuallyEq_one_of_mem_ball` and the pointwise `ContDiffBump.zero_of_le_dist`.
-/

public section

open Filter Metric
open scoped Topology

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E] {c x : E}
  (f : ContDiffBump c)

/-- A bump function vanishes on a neighbourhood of every point outside its closed outer ball. -/
theorem eventuallyEq_zero_of_rOut_lt_dist (h : f.rOut < dist x c) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.1 <| by
    rwa [f.tsupport_eq, mem_closedBall, not_le]

end ContDiffBump

end

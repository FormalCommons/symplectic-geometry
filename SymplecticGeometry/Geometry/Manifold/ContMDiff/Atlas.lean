/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Smoothness of the inverse of an extended chart at a point

Mathlib's `contMDiffOn_extChartAt_symm` says that the inverse of an extended chart is smooth on
the chart target, as a map from the model vector space. When the model has no boundary the chart
target is open, so the inverse is smooth at each of its points; this file states that pointwise
form.

## Main results

* `contMDiffAt_extChartAt_symm`: on a manifold whose model has no boundary, the inverse of an
  extended chart is `C^n` at each point of the chart target.
-/

public section

open scoped Manifold

/-- On a `C^n` manifold whose model has no boundary, the inverse of the extended chart at `x` is
`C^n` at each point of the chart target. -/
theorem contMDiffAt_extChartAt_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : WithTop ℕ∞} [IsManifold I n M] {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    ContMDiffAt 𝓘(𝕜, E) I n (extChartAt I x).symm y :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds' hy)

end

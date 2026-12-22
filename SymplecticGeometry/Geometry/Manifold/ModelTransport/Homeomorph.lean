/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Chart sources after a change of model space

Tau Ceti's `OpenPartialHomeomorph.chartedSpaceComp` and `Homeomorph.chartedSpaceComp` chart a
space `M` on `H'` by following each chart of `M` on `H` with a map of models defined on all of
`H`. Since that map is defined everywhere, the new chart at a point has the same source as the old
one (`OpenPartialHomeomorph.chartAt_chartedSpaceComp_source`,
`Homeomorph.chartAt_chartedSpaceComp_source`).
-/

public section

open Set

variable {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']

namespace OpenPartialHomeomorph

/-- The chart at `x` of `e.chartedSpaceComp he M` has the source of the chart at `x` of `M`. -/
theorem chartAt_chartedSpaceComp_source (e : OpenPartialHomeomorph H H') (he : e.source = univ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    letI := e.chartedSpaceComp he M
    (chartAt H' x).source = (chartAt H x).source := by
  rw [chartAt_chartedSpaceComp, trans_source, he, preimage_univ, inter_univ]

end OpenPartialHomeomorph

namespace Homeomorph

/-- The chart at `x` of `Φ.chartedSpaceComp M` has the source of the chart at `x` of `M`. -/
theorem chartAt_chartedSpaceComp_source (Φ : H ≃ₜ H') {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) :
    letI := Φ.chartedSpaceComp M
    (chartAt H' x).source = (chartAt H x).source := by
  rw [chartedSpaceComp_def, OpenPartialHomeomorph.chartAt_chartedSpaceComp_source]

end Homeomorph

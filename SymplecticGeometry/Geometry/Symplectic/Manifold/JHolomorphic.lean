/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

/-!
# Pseudoholomorphic maps between almost complex manifolds

General API for Tau Ceti's pseudoholomorphic maps
(`TauCeti/Geometry/Symplectic/Manifold/JHolomorphic.lean`) that the pinned Tau Ceti lacks.

## Main results

* `TauCeti.IsPseudoholomorphicOn.isPseudoholomorphicAt`: a map pseudoholomorphic on a
  neighbourhood of a point is pseudoholomorphic at that point. This follows Mathlib's
  `MDifferentiableOn.mdifferentiableAt` and `ContinuousOn.continuousAt`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.1
-/

public section

open scoped ContDiff Topology

namespace TauCeti

variable {E H M E' H' M' : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
variable {j : SmoothAlmostComplexStructure I M} {J : SmoothAlmostComplexStructure I' M'}
  {u : M → M'} {s : Set M} {x : M}

/-- A map pseudoholomorphic on a neighbourhood of a point is pseudoholomorphic at that point. -/
theorem IsPseudoholomorphicOn.isPseudoholomorphicAt (hu : IsPseudoholomorphicOn j J u s)
    (hs : s ∈ 𝓝 x) : IsPseudoholomorphicAt j J u x :=
  (hu.isPseudoholomorphicWithinAt (mem_of_mem_nhds hs)).isPseudoholomorphicAt_of_mem_nhds hs

end TauCeti

end

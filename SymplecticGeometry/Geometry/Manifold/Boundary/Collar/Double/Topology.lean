/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Boundary.Collar.Double.Basic

/-!
# The double along a collar is Hausdorff, compact and connected

The double `c.Double` of a manifold `W` along a smooth collar `c` (`Collar/Double/Basic.lean`) is
a type synonym for Tau Ceti's boundary gluing `TauCeti.BoundaryPushout` of `W` with itself along
the identity of its boundary. This file carries Tau Ceti's point-set facts about that gluing over
to `c.Double`:

* the first copy `inl` of `W` is a closed embedding, by
  `TauCeti.BoundaryPushout.isClosedEmbedding_inl`;
* `c.Double` is Hausdorff when `W` is, compact when `W` is, and connected when `W` is
  preconnected with nonempty boundary, by Tau Ceti's instances on `TauCeti.BoundaryPushout`.

So the double of a compact connected Hausdorff manifold with nonempty boundary along a smooth
collar is a closed connected manifold.

## Main results

* `TauCeti.SmoothCollar.Double.isClosedEmbedding_inl`.
* `TauCeti.SmoothCollar.Double.instT2Space`, `Double.instCompactSpace`,
  `Double.instConnectedSpace`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 8, §2 (gluing manifolds
  along boundaries by collars).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.SmoothCollar.Double

variable {n : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  (c : SmoothCollar n ∞ W)

/-- The first copy `inl` of `W` in its double along a collar is a closed embedding. -/
theorem isClosedEmbedding_inl : Topology.IsClosedEmbedding (inl c) :=
  inl_def c ▸ BoundaryPushout.isClosedEmbedding_inl _

/-- The double of a Hausdorff manifold along a collar is Hausdorff. -/
instance instT2Space [T2Space W] : T2Space c.Double :=
  inferInstanceAs (T2Space
    (BoundaryPushout (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph))

/-- The double of a compact manifold along a collar is compact. -/
instance instCompactSpace [CompactSpace W] : CompactSpace c.Double :=
  inferInstanceAs (CompactSpace
    (BoundaryPushout (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph))

/-- The double of a preconnected manifold with nonempty boundary along a collar is connected. -/
instance instConnectedSpace [PreconnectedSpace W] [Nonempty ((𝓡∂ (n + 1)).boundary W)] :
    ConnectedSpace c.Double :=
  inferInstanceAs (ConnectedSpace
    (BoundaryPushout (Diffeomorph.refl (𝓡 n) ((𝓡∂ (n + 1)).boundary W) ∞).toHomeomorph))

end TauCeti.SmoothCollar.Double

end

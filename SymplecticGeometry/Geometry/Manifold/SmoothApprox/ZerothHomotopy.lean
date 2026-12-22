/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Connected.PathConnected
import TauCeti.Geometry.Manifold.SmoothApprox.Basic
import TauCeti.Topology.Homotopy.Homotopic.With
import TauCeti.Topology.PathComponent

/-!
# Smooth maps in the path components of a mapping space

Let `N` be a σ-compact Hausdorff manifold, possibly with corners, and `M` a Hausdorff manifold
without boundary points, both finite-dimensional. Then:

* `ContinuousMap.exists_contMDiff_joined_of_isCompact_closure_range`: a continuous map
  `f : C(N, M)` whose image has compact closure is joined by a path in `C(N, M)`, with the
  compact-open topology, to a `C^n` map;
* `ZerothHomotopy.exists_contMDiff_mk_eq`: when `N` is compact, every path component of `C(N, M)`
  contains a `C^n` map.

Both follow from Tau Ceti's Whitney approximation theorem
`ContinuousMap.exists_contMDiff_homotopic_of_isCompact_closure_range`, since for a locally compact
`N` two maps are homotopic exactly when a path in `C(N, M)` joins them
(`ContinuousMap.homotopic_iff_joined`).

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Theorem 6.26 (Whitney approximation for
  maps into manifolds)
-/

public section

open Set
open scoped ContDiff Manifold

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [SigmaCompactSpace N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [BoundarylessManifold J M]

namespace ContinuousMap

/-- A continuous map `f` from a σ-compact Hausdorff manifold, possibly with corners, into a
Hausdorff manifold without boundary points, whose image has compact closure, is joined by a path
in the space of continuous maps `C(N, M)` to a `C^n` map. -/
theorem exists_contMDiff_joined_of_isCompact_closure_range (n : ℕ∞) (f : C(N, M))
    (hf : IsCompact (closure (range f))) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ Joined f g := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨g, hg, hfg⟩ :=
    f.exists_contMDiff_homotopic_of_isCompact_closure_range (I := I) (J := J) n hf
  exact ⟨g, hg, homotopic_iff_joined.1 hfg⟩

end ContinuousMap

namespace ZerothHomotopy

/-- Every path component of the space `C(N, M)` of continuous maps from a compact Hausdorff
manifold, possibly with corners, to a Hausdorff manifold without boundary points contains a
`C^n` map. -/
theorem exists_contMDiff_mk_eq [CompactSpace N] (n : ℕ∞) (c : ZerothHomotopy C(N, M)) :
    ∃ g : C(N, M), ContMDiff I J n g ∧ ZerothHomotopy.mk g = c := by
  induction c using ZerothHomotopy.rec with
  | mk f =>
    obtain ⟨g, hg, hfg⟩ := f.exists_contMDiff_joined_of_isCompact_closure_range (I := I) (J := J) n
      (isCompact_range f.continuous).closure
    exact ⟨g, hg, mk_eq_mk_iff.2 hfg.symm⟩

end ZerothHomotopy

end

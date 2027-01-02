/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import SymplecticGeometry.Geometry.Manifold.Boundary.HalfSpaceChart

/-!
# The inclusion of a regular sublevel is a smooth embedding

For a regular value `a` of a `C^m` function `f`, `1 ≤ m`, on a boundaryless manifold `M` of
dimension `n + 1`, the sublevel `{f ≤ a}` with Tau Ceti's atlas
`TauCeti.scalarRegularSublevelChartedSpace` is a manifold with boundary, and this file shows that
its inclusion into `M` is a smooth embedding
(`TauCeti.isSmoothEmbedding_subtypeVal_scalarRegularSublevel`). It is the case of Tau Ceti's
half-space-chart atlases treated in `SymplecticGeometry.Geometry.Manifold.Boundary.HalfSpaceChart`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 (regular sublevel sets are regular domains) and Theorem 5.51.
-/

public section

open Module Set Topology OpenPartialHomeomorph
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {m : ℕ∞ω} [IsManifold I m M] {n : ℕ}

/-- **The inclusion of a regular sublevel is a smooth embedding.** For a regular value `a` of a
`C^m` function `f`, `1 ≤ m`, on a boundaryless manifold of dimension `n + 1`, the inclusion of the
sublevel `{f ≤ a}`, with Tau Ceti's atlas `TauCeti.scalarRegularSublevelChartedSpace`, into `M` is
a `C^m` smooth embedding. -/
theorem isSmoothEmbedding_subtypeVal_scalarRegularSublevel {f : M → ℝ} {a : ℝ}
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hn : finrank ℝ E = n + 1) (hm : 1 ≤ m)
    (hf : ContMDiff I 𝓘(ℝ) m f) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) I m (Subtype.val : {x | f x ≤ a} → M) :=
  letI := scalarRegularSublevelChartedSpace (hf.of_le hm) hreg hn
  isSmoothEmbedding_subtypeVal_of_forall_mem_atlas_halfSpaceChart hn
    (forall_mem_atlas_scalarRegularSublevel hreg hn hm hf)

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow

/-!
# The flow of an adapted pseudo-gradient is its maximal flow

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.flow` is the global flow of an adapted pseudo-gradient
`X` on a compact manifold, built from the maximal integral curves of `X`. This file records that
it is the maximal flow `flowOf X`, so that results about `flowOf`, such as the smoothness in a
parameter of `SymplecticGeometry.Geometry.Manifold.Flow.Parametric`, apply to it. The library's
`SymplecticGeometry.IsWeinsteinStructure.flowOf_eq_flow` is the same rewrite for Weinstein
structures.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`: `flowOf X = ⇑hX.flow`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The maximal flow `flowOf X` of an adapted pseudo-gradient `X` on a compact manifold is its
flow `hX.flow`. -/
theorem IsAdaptedPseudoGradient.flowOf_eq_flow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    flowOf X = ⇑hX.flow := by
  funext t x
  rw [hX.flow_apply, flowOf_apply]

end TauCeti

end

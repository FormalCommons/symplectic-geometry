/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow

/-!
# The flow of an adapted pseudo-gradient is its global and its maximal flow

Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.flow` is the flow of an adapted pseudo-gradient `X` on
a compact manifold, built from the maximal integral curves of `X`, and
`TauCeti.IsBottAdaptedPseudoGradient.flow` is its Morse–Bott counterpart. This file records that
each is the global flow `globalFlow X` of its field, so that results stated for `globalFlow`, such
as `TauCeti.stableSet_globalFlow_eq_of_eqOn`, apply to it. Tau Ceti defines `flow` as that global
flow, but the definition is not exposed to `module` files, so the equality is proved pointwise
from `flow_apply` and `globalFlow_apply`.

It also records that the flow of an adapted pseudo-gradient is the maximal flow `flowOf X`, so
that results about `flowOf`, such as the smoothness in a parameter of
`SymplecticGeometry.Geometry.Manifold.Flow.Parametric`, apply to it. The library's
`SymplecticGeometry.IsWeinsteinStructure.flowOf_eq_flow` is the same rewrite for Weinstein
structures.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.flow_eq_globalFlow` and
  `TauCeti.IsBottAdaptedPseudoGradient.flow_eq_globalFlow`: `hX.flow = globalFlow X _ _`.
* `TauCeti.IsAdaptedPseudoGradient.flowOf_eq_flow`: `flowOf X = ⇑hX.flow`.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- The flow of a pseudo-gradient adapted to `f` in the Morse–Bott sense, on a compact manifold, is
the global flow of its field. -/
theorem IsBottAdaptedPseudoGradient.flow_eq_globalFlow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsBottAdaptedPseudoGradient f X) :
    hX.flow = globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, globalFlow_apply]

/-- The flow of an adapted pseudo-gradient on a compact manifold is the global flow of its
field. -/
theorem IsAdaptedPseudoGradient.flow_eq_globalFlow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    hX.flow = globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField :=
  Flow.ext fun t y ↦ by rw [hX.flow_apply, globalFlow_apply]

/-- The maximal flow `flowOf X` of an adapted pseudo-gradient `X` on a compact manifold is its
flow `hX.flow`. -/
theorem IsAdaptedPseudoGradient.flowOf_eq_flow {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : IsAdaptedPseudoGradient f X) :
    flowOf X = ⇑hX.flow := by
  funext t x
  rw [hX.flow_apply, flowOf_apply]

end TauCeti

end

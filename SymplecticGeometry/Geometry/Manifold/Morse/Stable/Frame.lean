/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import TauCeti.Geometry.Manifold.Morse.Stable.Transversality

/-!
# The velocity on a stable manifold has no normal coordinates

Let `X` be a pseudo-gradient adapted to `f`, linear in a Morse chart `φ` of `f` at a critical
point `x`. Along `W^s(x)`, Tau Ceti's stable frame splits each tangent vector into its coordinates
along the stable manifold and its normal coordinates
(`TauCeti.IsAdaptedPseudoGradient.stableNormal`). Since `W^s(x)` is invariant under the flow of
`X`, the velocity `X y` at a point `y` of `W^s(x)` is tangent to it, so its normal coordinates
vanish.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.stableNormal_apply_eq_zero_of_mem_stableSet`: at a point `y` of
  `W^s(x)`, the normal coordinates of `X y` vanish.

This is a step of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`, stated on its own.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The velocity has no normal coordinates.** If `X` is linear in a Morse chart `φ` of `f` at
`x`, then at each point `y` of `W^s(x)` the normal coordinates of `X y` vanish. -/
theorem stableNormal_apply_eq_zero_of_mem_stableSet {x : M} {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.stableSet x) :
    hX.stableNormal φ y (X y) = 0 :=
  (stableNormal_eq_zero_iff hφ hy _).2 (Submodule.subset_span
    (hX.mem_mtangentConeAt_of_isInvariant (Flow.isInvariant_stableSet hX.flow x) hy))

end IsAdaptedPseudoGradient

end TauCeti

end

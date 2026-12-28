/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic

/-!
# Tangent spaces of stable, unstable and invariant sets

Facts about the tangent spaces of the invariant sets of an adapted pseudo-gradient `X` for `f`
on a compact boundaryless manifold, read through derivatives of maps:

* `TauCeti.IsAdaptedPseudoGradient.range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet`:
  if `g` sends an open set `U` into the unstable set of `a`, the derivative of
  `v ↦ flowOf X T (g v)` at a point of `U` lies in the tangent space of that set, since the flow
  preserves it (`TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`).

How the differential of a time map of the flow acts on the tangent spaces of invariant sets, and
on their transversality, holds for any flow with differentiable time maps: see
`Flow.span_mtangentConeAt_apply` and
`Flow.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff`
(`SymplecticGeometry.Geometry.Manifold.Flow.TangentCone`), which apply to the flow of an adapted
pseudo-gradient through `TauCeti.IsAdaptedPseudoGradient.contMDiff_flow_apply`.

Where a smooth embedding parametrizes a stable or unstable set, as
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet` provides, the range of its
derivative is the tangent space of that set, as for the image of any smooth embedding of a
boundaryless manifold: see `Manifold.IsSmoothEmbedding.span_mtangentConeAt_range_eq_range_mfderiv`
(`SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.TangentCone`).

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014]
-/

public section

open Filter Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **The flow carries the tangent space of an unstable set into itself.** Let `X` be an adapted
pseudo-gradient for `f`, `g : V → M` a map from a normed space, `U` an open subset of `V` that
`g` sends into the unstable set of `a`, and `T` a time. At every `u ∈ U`, the range of the
derivative of `v ↦ flowOf X T (g v)` lies in the span of the tangent cone of the unstable set of
`a` at `flowOf X T (g u)`: the map sends `U` into that set, which the flow preserves. -/
theorem range_mfderiv_flowOf_comp_le_span_mtangentConeAt_unstableSet
    (hX : IsAdaptedPseudoGradient f X) {a : M} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : V → M} {U : Set V} (hU : IsOpen U)
    (hgU : ∀ v ∈ U, g v ∈ hX.flow.unstableSet a) (T : ℝ) {u : V} (hu : u ∈ U) :
    LinearMap.range (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun v ↦ flowOf X T (g v)) u).toLinearMap ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) (flowOf X T (g u))) := by
  refine range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds
    (mem_of_superset (hU.mem_nhds hu) fun v hv ↦ ?_)
  rw [mem_preimage, hX.flowOf_eq_flow]
  exact Flow.isInvariant_unstableSet _ a T (hgU v hv)

end IsAdaptedPseudoGradient

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic

/-!
# Tangent spaces of stable, unstable and invariant sets

Facts about the tangent spaces of the stable, unstable and invariant sets of an adapted
pseudo-gradient `X` for `f` on a compact boundaryless manifold, read through derivatives of maps:

* `TauCeti.IsAdaptedPseudoGradient.range_mfderiv_eq_span_mtangentConeAt_stableSet`: if `e : L → M`
  is a smooth embedding onto the stable set of `b` with `dim L + ind b = dim M`, as
  `TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet` provides, the range of the
  derivative of `e` is the span of the tangent cone of the stable set. It lies in it by
  `HasMFDerivAt.range_le_span_mtangentConeAt_range`, and both have dimension `dim M - ind b`, by
  injectivity of the derivative and by
  `TauCeti.IsAdaptedPseudoGradient.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex`.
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

The passage from the range of the derivative of an embedding to the tangent cone of its range
follows the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isNullSet_setOf_not_isMorseSmaleMap`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014]
-/

public section

open Filter Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **A parametrization of a stable set has the stable set's tangent space as image.** Let
`e : L → M` be a smooth embedding of a subspace `L` of the model space onto the stable set of a
point `b` for an adapted pseudo-gradient, with `dim L + ind b = dim M`, as
`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_stableSet` provides. Then at every `z`
the range of the derivative of `e` is the span of the tangent cone of the stable set at `e z`: it
lies in it, and both have dimension `dim M - ind b`. -/
theorem range_mfderiv_eq_span_mtangentConeAt_stableSet (hX : IsAdaptedPseudoGradient f X) {b : M}
    {L : Submodule ℝ E} (hL : finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b = finrank ℝ E)
    {e : L → M} (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, L) 𝓘(ℝ, E) ∞ e)
    (hr : range e = hX.flow.stableSet b) (z : L) :
    LinearMap.range ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) e z).toLinearMap : L →ₗ[ℝ] E) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (e z)) := by
  have hle : LinearMap.range ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) e z).toLinearMap : L →ₗ[ℝ] E) ≤
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (range e) (e z)) :=
    ((he.contMDiff z).mdifferentiableAt (by simp)).hasMFDerivAt
      |>.range_le_span_mtangentConeAt_range
  rw [hr] at hle
  -- The instance is given explicitly: elaborating it from `hle` meets the tangent space at `e z`
  -- in place of `E`.
  have hfd : FiniteDimensional ℝ
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) (e z))) := inferInstance
  refine @Submodule.eq_of_le_of_finrank_eq ℝ E _ _ _ _ _ hfd hle ?_
  have hdim := hX.finrank_span_mtangentConeAt_stableSet_add_manifoldMorseIndex
    (hr ▸ mem_range_self z : e z ∈ hX.flow.stableSet b)
  have h1 : finrank ℝ (LinearMap.range
      ((mfderiv 𝓘(ℝ, L) 𝓘(ℝ, E) e z).toLinearMap : L →ₗ[ℝ] E)) = finrank ℝ L :=
    LinearMap.finrank_range_of_inj (he.isImmersion.mfderiv_injective (by simp) z)
  exact h1.trans (by omega)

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

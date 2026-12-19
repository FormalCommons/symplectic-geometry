/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.TangentCone.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import SymplecticGeometry.Dynamics.Flow.Invariant
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.TangentCone.Diffeomorph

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
* `TauCeti.IsBottAdaptedPseudoGradient.span_mtangentConeAt_flow_apply` and
  `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_flow_apply`: the differential of the
  time-`t` map of the flow carries the tangent space at `y` of a set invariant under the flow,
  such as a stable or unstable set, onto its tangent space at `hX.flow t y`.
* `IsBottAdaptedPseudoGradient.span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff`
  and `IsAdaptedPseudoGradient.span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff`
  in the namespace `TauCeti`: two invariant sets are transverse at `hX.flow t y` if and only if
  they are transverse at `y`.

The last two are the manifold forms of Tau Ceti's `Flow.span_tangentConeAt_apply` and
`Flow.span_tangentConeAt_sup_span_tangentConeAt_apply_eq_top_iff`, stated there for a flow on a
normed space. They hold for pseudo-gradients adapted in the Morse–Bott sense, and follow for
adapted ones through `TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient_flow`. The
proofs apply Tau Ceti's `Diffeomorph.map_span_mtangentConeAt_preimage` and the library's
`Diffeomorph.span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff` to
`TauCeti.IsBottAdaptedPseudoGradient.flowDiffeomorph`, an invariant set being its own preimage
under each time map (`IsInvariant.preimage_flow_eq`).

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

namespace IsBottAdaptedPseudoGradient

/-- **The flow carries the tangent space of an invariant set along itself.** For a pseudo-gradient
`X` adapted in the Morse–Bott sense and a set `S` invariant under its flow, the differential of the
time-`t` map at `y` carries the span of the tangent cone of `S` at `y` onto the span of the tangent
cone of `S` at `hX.flow t y`. -/
theorem span_mtangentConeAt_flow_apply (hX : IsBottAdaptedPseudoGradient f X) {S : Set M}
    (hS : IsInvariant hX.flow S) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (hX.flow t y)) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) y).toLinearMap : E →ₗ[ℝ] E) := by
  have hcoe : ⇑(hX.flowDiffeomorph t) = hX.flow t := funext (hX.flowDiffeomorph_apply t)
  have h := (hX.flowDiffeomorph t).map_span_mtangentConeAt_preimage (by simp) S y
  rw [hcoe, hS.preimage_flow_eq t] at h
  exact h.symm

/-- **Transversality of invariant sets propagates along the flow.** For a pseudo-gradient `X`
adapted in the Morse–Bott sense and sets `S`, `S'` invariant under its flow, the tangent spaces of
`S` and `S'` span the tangent space of `M` at `hX.flow t y` if and only if they span it at `y`. -/
theorem span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff
    (hX : IsBottAdaptedPseudoGradient f X) {S S' : Set M} (hS : IsInvariant hX.flow S)
    (hS' : IsInvariant hX.flow S') (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (hX.flow t y)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S' (hX.flow t y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S' y) = ⊤ := by
  have hcoe : ⇑(hX.flowDiffeomorph t) = hX.flow t := funext (hX.flowDiffeomorph_apply t)
  have h := (hX.flowDiffeomorph t).span_mtangentConeAt_sup_span_mtangentConeAt_apply_eq_top_iff
    (by simp) S S' y
  rwa [hcoe, hS.preimage_flow_eq t, hS'.preimage_flow_eq t] at h

end IsBottAdaptedPseudoGradient

namespace IsAdaptedPseudoGradient

/-- **The flow carries the tangent space of an invariant set along itself.** For an adapted
pseudo-gradient `X` and a set `S` invariant under its flow, the differential of the time-`t` map at
`y` carries the span of the tangent cone of `S` at `y` onto the span of the tangent cone of `S` at
`hX.flow t y`. -/
theorem span_mtangentConeAt_flow_apply (hX : IsAdaptedPseudoGradient f X) {S : Set M}
    (hS : IsInvariant hX.flow S) (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (hX.flow t y)) =
      (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y)).map
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) y).toLinearMap : E →ₗ[ℝ] E) := by
  rw [← hX.isBottAdaptedPseudoGradient_flow] at hS ⊢
  exact hX.isBottAdaptedPseudoGradient.span_mtangentConeAt_flow_apply hS t y

/-- **Transversality of invariant sets propagates along the flow.** For an adapted pseudo-gradient
`X` and sets `S`, `S'` invariant under its flow, the tangent spaces of `S` and `S'` span the
tangent space of `M` at `hX.flow t y` if and only if they span it at `y`. -/
theorem span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff
    (hX : IsAdaptedPseudoGradient f X) {S S' : Set M} (hS : IsInvariant hX.flow S)
    (hS' : IsInvariant hX.flow S') (t : ℝ) (y : M) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S (hX.flow t y)) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S' (hX.flow t y)) = ⊤ ↔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) S' y) = ⊤ := by
  rw [← hX.isBottAdaptedPseudoGradient_flow] at hS hS' ⊢
  exact
    hX.isBottAdaptedPseudoGradient.span_mtangentConeAt_sup_span_mtangentConeAt_flow_apply_eq_top_iff
    hS hS' t y

end IsAdaptedPseudoGradient

end TauCeti

end

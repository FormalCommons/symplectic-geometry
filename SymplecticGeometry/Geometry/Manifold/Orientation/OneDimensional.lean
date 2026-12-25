/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.InducedOrientation
public import TauCeti.Geometry.Manifold.Orientation.OneDimensional
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.Orientation.OpenSubset
import TauCeti.Topology.ConnectedComponents
import SymplecticGeometry.Topology.Homeomorph.Subtype.Basic

/-!
# Parametrizing a compact oriented one-manifold by finitely many circles

A compact Hausdorff oriented smooth one-manifold `M` without boundary is the disjoint union of
finitely many circles, each run through positively: there are finitely many open embeddings
`φ i : Circle → M`, with pairwise disjoint ranges that cover `M`, each preserving orientation
from `TauCeti.circleOrientation` at every point.

The connected components of `M` are open, since a manifold is locally connected, and so they are
finitely many, since `M` is compact. Each of them, as an open subset of `M` with the restricted
orientation, is a compact connected oriented one-manifold without boundary, which Tau Ceti's
`TauCeti.exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt` parametrizes by
`Circle`.

Applied to the boundary of a compact surface with the boundary orientation
`TauCeti.boundaryOrientation`, this gives the family of boundary loops that
`TauCeti.Manifold.Orientation.boundaryMaslovIndex_interior_eq_sum` and
`TauCeti.Manifold.Orientation.exists_extension_iff_sum_maslovIndex_eq_zero` take as hypotheses.

## Main results

* `TauCeti.exists_circle_parametrization_isOrientationPreservingAt`: the finite family of
  positively oriented circles that cover a compact oriented one-manifold without boundary.
* `TauCeti.exists_circle_parametrization_boundary_isOrientationPreservingAt`: the same for the
  boundary of a compact surface over `𝓡∂ 2`, oriented by `TauCeti.boundaryOrientation`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia (1965),
  Appendix (the classification of compact one-manifolds, of which this is the oriented form).
-/

public section

open Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [CompactSpace M]

/-- A compact Hausdorff oriented smooth one-manifold `M` without boundary is covered by finitely
many circles run through positively: there are a finite type `κ` and open embeddings
`φ i : Circle → M` with pairwise disjoint ranges covering `M`, each preserving orientation from
`circleOrientation` to `o` at every point. -/
theorem exists_circle_parametrization_isOrientationPreservingAt
    (o : Manifold.Orientation I M (Fin 1)) :
    ∃ (κ : Type u) (_ : Fintype κ) (φ : κ → C(Circle, M)), (∀ i, IsOpenEmbedding (φ i)) ∧
      (∀ i z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation o (φ i) z) ∧
      Pairwise (fun i k ↦ Disjoint (range (φ i)) (range (φ k))) ∧
      ∀ x, ∃ i, x ∈ range (φ i) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  have he (i : ConnectedComponents M) : ∃ e : Circle ≃ₘ^∞⟮𝓡 1, I⟯ i.opens,
      ∀ z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation
        (o.restrict i.opens) e z := by
    have : CompactSpace i.opens :=
      isCompact_iff_compactSpace.mp i.isClopen_opens.isClosed.isCompact
    obtain ⟨x, hx⟩ := i.surjective_coe
    obtain ⟨e, -, he⟩ := exists_diffeomorph_circle_apply_one_eq_and_isOrientationPreservingAt
      (o.restrict i.opens) ⟨x, ConnectedComponents.mem_opens.mpr hx⟩
    exact ⟨e, he⟩
  choose e he using he
  have hrange (i : ConnectedComponents M) :
      range (Subtype.val ∘ e i) = (i.opens : Set M) := by
    refine Subset.antisymm (range_subset_iff.mpr fun z ↦ (e i z).property) fun x hx ↦ ?_
    exact ⟨(e i).symm ⟨x, hx⟩, by simp⟩
  refine ⟨ConnectedComponents M, Fintype.ofFinite _,
    fun i ↦ ⟨Subtype.val ∘ e i, continuous_subtypeVal.comp (e i).continuous⟩,
    fun i ↦ (e i).toHomeomorph.isOpenEmbedding_coe_subtype i.opens.isOpen,
    fun i z ↦ (o.isOrientationPreservingAt_restrict i.opens _).comp (he i z),
    fun i k hik ↦ ?_, fun x ↦ ⟨ConnectedComponents.mk x, ?_⟩⟩
  · simpa only [ContinuousMap.coe_mk, hrange] using
      Opens.coe_disjoint.mpr (ConnectedComponents.pairwise_disjoint_opens hik)
  · simp only [ContinuousMap.coe_mk, hrange, SetLike.mem_coe, ConnectedComponents.mem_opens]

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]

attribute [local instance] isManifold_boundary

/-- The boundary of a compact smooth surface `S` over `𝓡∂ 2`, oriented by `o`, is covered by
finitely many circles run through positively: there are a finite type `κ` and open embeddings
`φ i : Circle → ∂S` with pairwise disjoint ranges covering `∂S`, each preserving orientation from
`circleOrientation` to the boundary orientation `boundaryOrientation o` at every point. These are
the hypotheses on the boundary loops of
`TauCeti.Manifold.Orientation.boundaryMaslovIndex_interior_eq_sum`. -/
theorem exists_circle_parametrization_boundary_isOrientationPreservingAt
    (o : Manifold.Orientation (𝓡∂ 2) S (Fin 2)) :
    ∃ (κ : Type u) (_ : Fintype κ) (φ : κ → C(Circle, (𝓡∂ 2).boundary S)),
      (∀ i, IsOpenEmbedding (φ i)) ∧
      (∀ i z, Manifold.Orientation.IsOrientationPreservingAt circleOrientation
        (boundaryOrientation o) (φ i) z) ∧
      Pairwise (fun i k ↦ Disjoint (range (φ i)) (range (φ k))) ∧
      ∀ x, ∃ i, x ∈ range (φ i) :=
  exists_circle_parametrization_isOrientationPreservingAt (boundaryOrientation o)

end TauCeti

end

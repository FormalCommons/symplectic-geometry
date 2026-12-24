/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

/-!
# The dimension of a subdivision of a geometric simplicial complex

A geometric simplicial complex `K` has no dimension of its own in Tau Ceti; we read it on its
vertex scheme, as `K.vertexScheme.dimension : WithBot ℕ∞`. This file shows that a subdivision
`L` of `K` has dimension at most that of `K`, and the same dimension when it is locally finite,
with no finiteness assumption on the dimension of `K`.

The inequality holds because a face of `L` lies in the affine span of a face of `K`. For the
reverse inequality, every face of `K` has at most as many vertices as some maximal face of `L`,
by `IsSubdivision.exists_maximal_card_le`.

## Main results

* `Geometry.SimplicialComplex.dimension_vertexScheme`: the dimension of the vertex scheme is that
  of the complex seen as a precomplex on its faces, so that Tau Ceti's lemmas on the dimension of
  a precomplex apply.
* `Geometry.SimplicialComplex.IsSubdivision.dimension_le`: a subdivision has dimension at most
  that of the subdivided complex.
* `Geometry.SimplicialComplex.IsSubdivision.dimension_eq`: a locally finite subdivision has the
  dimension of the subdivided complex.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
-/

public section

open Set

namespace Geometry.SimplicialComplex

section VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E}

/-- The dimension of the vertex scheme of a geometric complex is the dimension of the complex,
seen as a precomplex on its faces. -/
theorem dimension_vertexScheme :
    K.vertexScheme.dimension = K.toPreAbstractSimplicialComplex.dimension := by
  classical
  rw [← AbstractSimplicialComplex.dimension_toPreAbstractSimplicialComplex,
    ← PreAbstractSimplicialComplex.dimension_map_of_injective Subtype.val Subtype.val_injective,
    map_val_vertexScheme]

end VertexScheme

section Field

variable {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E}

/-- A subdivision `L` of `K` has dimension at most that of `K`. -/
theorem IsSubdivision.dimension_le (h : L.IsSubdivision K) :
    L.vertexScheme.dimension ≤ K.vertexScheme.dimension := by
  rw [dimension_vertexScheme, dimension_vertexScheme,
    PreAbstractSimplicialComplex.dimension_le_iff]
  intro _ hs
  obtain ⟨_, ht, hst⟩ := h.exists_card_le hs
  exact (Nat.cast_le.2 (Nat.sub_le_sub_right hst 1)).trans
    (PreAbstractSimplicialComplex.le_dimension (K := K.toPreAbstractSimplicialComplex) ht)

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}

/-- **A locally finite subdivision has the dimension of the complex it subdivides.** If `L` is
a subdivision of `K` whose faces form a locally finite family, for instance one with finitely
many faces, then `L` and `K` have the same dimension, finite or not. -/
theorem IsSubdivision.dimension_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) :
    L.vertexScheme.dimension = K.vertexScheme.dimension := by
  refine h.dimension_le.antisymm ?_
  rw [dimension_vertexScheme, dimension_vertexScheme,
    PreAbstractSimplicialComplex.dimension_le_iff]
  intro t ht
  obtain ⟨u, hu, htu⟩ := h.exists_maximal_card_le hL ht
  exact (Nat.cast_le.2 (Nat.sub_le_sub_right htu 1)).trans
    (PreAbstractSimplicialComplex.le_dimension (K := L.toPreAbstractSimplicialComplex) hu.prop)

end Real

end Geometry.SimplicialComplex

end

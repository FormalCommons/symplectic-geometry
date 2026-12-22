/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension
public import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier

/-!
# The dimension of a subdivision of a geometric simplicial complex

A geometric simplicial complex `K` has no dimension of its own in Tau Ceti; we read it on its
vertex scheme, as `K.vertexScheme.dimension : WithBot ℕ∞`. This file shows that a subdivision
`L` of `K` has dimension at most that of `K`, and the same dimension when it is locally finite,
with no finiteness assumption on the dimension of `K`.

The inequality holds because a face of `L` lies in the affine span of a face of `K`. For the
reverse inequality, given a face `t` of `K`, take a point `x` of the intrinsic interior of its
convex hull. By local finiteness only finitely many faces of `L` contain `x`, so one of them, `u`,
is maximal among them, and then maximal in `L`. The face of `K` whose convex hull contains
that of `u` contains `x`, hence contains `t`, and
`IsSubdivision.card_le_card_of_maximal` shows that `u` has at least as many vertices as `t`.

## Main results

* `Geometry.SimplicialComplex.dimension_vertexScheme_le_iff`,
  `Geometry.SimplicialComplex.le_dimension_vertexScheme`: the dimension of a geometric complex is
  the supremum of the dimensions of its faces.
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
  {K : SimplicialComplex 𝕜 E} {s : Finset E}

/-- The dimension of a geometric complex, read on its vertex scheme, is at most `n` exactly when
every face of the complex has dimension at most `n`. -/
theorem dimension_vertexScheme_le_iff {n : WithBot ℕ∞} :
    K.vertexScheme.dimension ≤ n ↔ ∀ s ∈ K.faces, ((s.card - 1 : ℕ) : WithBot ℕ∞) ≤ n := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  constructor
  · intro h s hs
    obtain ⟨σ, hσ, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 hs
    simpa using h σ hσ
  · intro h σ hσ
    simpa using h _ (mem_vertexScheme_iff.1 hσ)

/-- The dimension of a face of a geometric complex bounds the dimension of the complex, read on
its vertex scheme. -/
theorem le_dimension_vertexScheme (hs : s ∈ K.faces) :
    ((s.card - 1 : ℕ) : WithBot ℕ∞) ≤ K.vertexScheme.dimension :=
  dimension_vertexScheme_le_iff.1 le_rfl s hs

end VertexScheme

section Field

variable {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K L : SimplicialComplex 𝕜 E}

/-- A subdivision `L` of `K` has dimension at most that of `K`. -/
theorem IsSubdivision.dimension_le (h : L.IsSubdivision K) :
    L.vertexScheme.dimension ≤ K.vertexScheme.dimension :=
  dimension_vertexScheme_le_iff.2 fun _ hs =>
    let ⟨_, ht, hst⟩ := h.exists_card_le hs
    (Nat.cast_le.2 (Nat.sub_le_sub_right hst 1)).trans (le_dimension_vertexScheme ht)

end Field

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  {t : Finset E}

/-- In a locally finite subdivision `L` of `K`, every face `t` of `K` has at most as many
vertices as some maximal face of `L`. -/
theorem IsSubdivision.exists_maximal_card_le (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (ht : t ∈ K.faces) :
    ∃ u, Maximal (· ∈ L.faces) u ∧ t.card ≤ u.card := by
  have := (K.nonempty_of_mem_faces ht).coe_sort
  set x := Finset.univ.centroid ℝ ((↑) : t → E)
  have hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
    have h0 := (K.indep ht).centroid_mem_intrinsicInterior_convexHull
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h0
  -- The faces of `L` whose convex hull contains `x` form a finite nonempty family.
  set S := {s | s ∈ L.faces ∧ x ∈ convexHull ℝ (s : Set E)}
  have hSfin : S.Finite := by
    refine ((hL.point_finite x).image Subtype.val).subset fun s ⟨hs, hxs⟩ => ?_
    exact ⟨⟨s, hs⟩, hxs, rfl⟩
  have hxL : x ∈ L.space :=
    h.space_eq ▸ mem_iUnion₂.2 ⟨t, ht, intrinsicInterior_subset hx⟩
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hxL
  obtain ⟨u, -, hu⟩ := hSfin.exists_le_maximal (a := s) ⟨hs, hxs⟩
  -- A maximal member of that family is a maximal face of `L`.
  have hu' : Maximal (· ∈ L.faces) u := ⟨hu.prop.1, fun f hf huf =>
    hu.2 ⟨hf, convexHull_mono (Finset.coe_subset.2 huf) hu.prop.2⟩ huf⟩
  obtain ⟨t', ht', hut'⟩ := h.exists_convexHull_subset hu.prop.1
  have htt' := subset_of_mem_intrinsicInterior_of_mem_convexHull ht ht' hx (hut' hu.prop.2)
  exact ⟨u, hu', (Finset.card_le_card htt').trans
    (h.card_le_card_of_maximal hL hu' ht' hut')⟩

/-- **A locally finite subdivision has the dimension of the complex it subdivides.** If `L` is
a subdivision of `K` whose faces form a locally finite family, for instance one with finitely
many faces, then `L` and `K` have the same dimension, finite or not. -/
theorem IsSubdivision.dimension_eq (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) :
    L.vertexScheme.dimension = K.vertexScheme.dimension := by
  refine h.dimension_le.antisymm (dimension_vertexScheme_le_iff.2 fun t ht => ?_)
  obtain ⟨u, hu, htu⟩ := h.exists_maximal_card_le hL ht
  exact (Nat.cast_le.2 (Nat.sub_le_sub_right htu 1)).trans (le_dimension_vertexScheme hu.prop)

end Real

end Geometry.SimplicialComplex

end

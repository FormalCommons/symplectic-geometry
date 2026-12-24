/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Connected
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.OrientationDescent
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

/-!
# Finite subdivisions of pseudomanifolds

Let `L` be a subdivision of a geometric simplicial complex `K` in a real normed space, with
finitely many faces. If the vertex scheme of `K` is a pseudomanifold of dimension `k`
(`PreAbstractSimplicialComplex.IsPseudomanifold`), then so is the vertex scheme of `L`, whatever
linear orders the vertices of `K` and `L` carry. The complex `K` need not be finite: only the
finiteness of `L` is used, through the local finiteness of its faces. Conversely, if the vertex
scheme of `L` is a pseudomanifold of dimension `k`, then so is the vertex scheme of `K`.

Each condition was carried over to subdivisions on its own:

* purity and a top simplex, in `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure`:
  `Geometry.SimplicialComplex.IsSubdivision.isPure` and
  `Geometry.SimplicialComplex.IsSubdivision.exists_mem_faces_card_eq`;
* one or two cofacets, in `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold`:
  `Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_vertexScheme_eq_one_or_two`;
* connectedness of the top simplices, in
  `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Connected`:
  `Geometry.SimplicialComplex.IsSubdivision.reflTransGen_facetAdj_vertexScheme`;
* a coherent orientation, in `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Orientation`:
  `Geometry.SimplicialComplex.IsSubdivision.exists_isCoherentOrientation`.

and back from the subdivision to the complex, in the namespace `Geometry.SimplicialComplex`:

* purity and a top simplex, in `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure`:
  `IsSubdivision.isPure_iff` and
  `IsSubdivision.exists_mem_faces_card_eq_iff`;
* one or two cofacets, in `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold`:
  `IsSubdivision.forall_ncard_cofacets_vertexScheme_eq_one_or_two_iff`;
* connectedness of the top simplices, in
  `SymplecticGeometry.Analysis.Convex.SimplicialComplex.Connected`:
  `IsSubdivision.reflTransGen_facetAdj_vertexScheme_of_forall_subdivision`;
* a coherent orientation, in
  `SymplecticGeometry.Analysis.Convex.SimplicialComplex.OrientationDescent`:
  `IsSubdivision.exists_isCoherentOrientation_iff`.

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.isPseudomanifold_vertexScheme`: a finite subdivision
  of a pseudomanifold of dimension `k` is a pseudomanifold of dimension `k`, on the vertex
  schemes.
* `Geometry.SimplicialComplex.IsSubdivision.isPseudomanifold_vertexScheme_iff`: the vertex scheme
  of a finite subdivision is a pseudomanifold of dimension `k` exactly when that of the complex
  is.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7 (subdivisions
  of cells, in the proof of Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)).
-/

public section

open PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] [LinearOrder L.vertices]

/-- **A finite subdivision of a pseudomanifold is a pseudomanifold.** Let `L` be a subdivision of
a geometric complex `K` with finitely many faces. If the vertex scheme of `K` is a pseudomanifold
of dimension `k`, so is the vertex scheme of `L`, for any linear orders on the vertices of `K` and
of `L`. The complex `K` need not be finite. -/
theorem IsSubdivision.isPseudomanifold_vertexScheme {k : ℕ} (h : L.IsSubdivision K)
    (hL : L.faces.Finite)
    (hK : K.vertexScheme.toPreAbstractSimplicialComplex.IsPseudomanifold k) :
    L.vertexScheme.toPreAbstractSimplicialComplex.IsPseudomanifold k := by
  have hLf := locallyFinite_convexHull_of_finite hL
  have hKp : K.IsPure k := isPure_vertexScheme_iff.1 hK.isPure
  obtain ⟨σ, hσ, -⟩ := hK.exists_facet
  refine ⟨isPure_vertexScheme_iff.2 (h.isPure hLf hKp),
    exists_mem_vertexScheme_card_eq_iff.2
      (h.exists_mem_faces_card_eq hLf hKp (mem_vertexScheme_iff.1 hσ)),
    h.ncard_cofacets_vertexScheme_eq_one_or_two hLf hKp hK.ncard_cofacets,
    h.reflTransGen_facetAdj_vertexScheme hLf hKp hK.facets_connected, ?_⟩
  rintro n rfl
  exact h.exists_isCoherentOrientation hKp hL (hK.exists_isCoherentOrientation n rfl)

/-- **The pseudomanifold conditions are invariant under finite subdivision.** Let `L` be a
subdivision of a geometric complex `K` with finitely many faces. The vertex scheme of `L` is a
pseudomanifold of dimension `k` if and only if the vertex scheme of `K` is, for any linear orders
on the vertices of `K` and of `L`. The complex `K` need not be finite. -/
theorem IsSubdivision.isPseudomanifold_vertexScheme_iff {k : ℕ} (h : L.IsSubdivision K)
    (hL : L.faces.Finite) :
    L.vertexScheme.toPreAbstractSimplicialComplex.IsPseudomanifold k ↔
      K.vertexScheme.toPreAbstractSimplicialComplex.IsPseudomanifold k := by
  refine ⟨fun hL' => ?_, h.isPseudomanifold_vertexScheme hL⟩
  have hLf := locallyFinite_convexHull_of_finite hL
  have hKp : K.IsPure k := (h.isPure_iff hLf).1 (isPure_vertexScheme_iff.1 hL'.isPure)
  refine ⟨isPure_vertexScheme_iff.2 hKp,
    exists_mem_vertexScheme_card_eq_iff.2 ((h.exists_mem_faces_card_eq_iff hLf hKp).1
      (exists_mem_vertexScheme_card_eq_iff.1 hL'.exists_facet)),
    (h.forall_ncard_cofacets_vertexScheme_eq_one_or_two_iff hLf hKp).1 hL'.ncard_cofacets,
    h.reflTransGen_facetAdj_vertexScheme_of_forall_subdivision hLf hKp hL'.facets_connected, ?_⟩
  rintro n rfl
  exact (h.exists_isCoherentOrientation_iff hKp hL).2 (hL'.exists_isCoherentOrientation n rfl)

end Geometry.SimplicialComplex

end

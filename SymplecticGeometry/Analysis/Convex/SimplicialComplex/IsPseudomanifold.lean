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
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure

/-!
# Finite subdivisions of pseudomanifolds

Let `L` be a subdivision of a geometric simplicial complex `K` in a real normed space, with
finitely many faces. If the vertex scheme of `K` is a pseudomanifold of dimension `k`
(`PreAbstractSimplicialComplex.IsPseudomanifold`), then so is the vertex scheme of `L`, whatever
linear orders the vertices of `K` and `L` carry. The complex `K` need not be finite: only the
finiteness of `L` is used, through the local finiteness of its faces.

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

## Main results

* `Geometry.SimplicialComplex.IsSubdivision.isPseudomanifold_vertexScheme`: a finite subdivision
  of a pseudomanifold of dimension `k` is a pseudomanifold of dimension `k`, on the vertex
  schemes.
* `Geometry.SimplicialComplex.isPseudomanifold_vertexScheme_iff_of_map_eq`: when the faces of a
  geometric complex are an injective relabeling of a precomplex `M` on a linearly ordered type,
  its vertex scheme is a pseudomanifold of dimension `k` exactly when `M` is. This moves the
  condition between the vertex scheme and other vertex types, such as a set of points that
  contains the vertices.

## References

* [C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972],
  Chapter 2 (subdivisions of simplicial complexes).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7 (subdivisions
  of cells, in the proof of Lemma 8.7.4).
-/

public section

open PreAbstractSimplicialComplex

namespace Geometry.SimplicialComplex

section Relabel

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E} [LinearOrder K.vertices]

/-- Let `M` be a precomplex on a linearly ordered type `ι` and `f : ι → E` injective, such that
relabeling `M` along `f` gives the faces of a geometric complex `K`. Then the vertex scheme of
`K` is a pseudomanifold of dimension `k` exactly when `M` is, whatever linear order the vertices
of `K` carry. -/
theorem isPseudomanifold_vertexScheme_iff_of_map_eq {ι : Type*} [LinearOrder ι] [DecidableEq E]
    {M : PreAbstractSimplicialComplex ι} {f : ι → E} (hf : Function.Injective f)
    (hM : M.map f = K.toPreAbstractSimplicialComplex) {k : ℕ} :
    K.vertexScheme.toPreAbstractSimplicialComplex.IsPseudomanifold k ↔ M.IsPseudomanifold k := by
  have hv (v : M.vertices) : f v ∈ K.vertices := by
    have h := (image_mem_map_iff (K := M) hf).2
      (PreAbstractSimplicialComplex.mem_vertices.1 v.property)
    rwa [hM, Finset.image_singleton, ← PreAbstractSimplicialComplex.mem_faces] at h
  let g : M.vertices → K.vertices := fun v => ⟨f v, hv v⟩
  have hg : Function.Injective g := fun v w h => Subtype.ext (hf (congrArg Subtype.val h))
  have hmap : (M.restrict M.vertices).map g = K.vertexScheme.toPreAbstractSimplicialComplex := by
    refine map_injective (Subtype.val_injective (p := (· ∈ K.vertices)))
      (?_ : ((M.restrict M.vertices).map g).map Subtype.val =
        K.vertexScheme.toPreAbstractSimplicialComplex.map Subtype.val)
    have hfg : Subtype.val ∘ g = f ∘ Subtype.val := rfl
    rw [map_val_vertexScheme, map_map, hfg, ← map_map,
      map_val_restrict_of_vertices_subset subset_rfl, hM]
  rw [← hmap, ← isPseudomanifold_restrict_iff (S := M.vertices) subset_rfl,
    ← isPseudomanifold_map_iff hg]
  -- The two relabelings differ only in their instances of decidable equality on `K.vertices`.
  congr!

end Relabel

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

end Geometry.SimplicialComplex

end

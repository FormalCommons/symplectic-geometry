/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.SubdivisionClass
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.CoordinateMap

/-!
# The map of pairs from a finite subdivision of a stratum complex to the closed stratum

Let `X` be a cell (`SymplecticGeometry.PLCell`), `s` a stratum, and `L` a finite subdivision of
the stratum complex `X.stratumComplex s`, a geometric complex in the barycentric coordinate space
`X.triangulation.ι → ℝ` whose underlying space is the closed stratum of `s` in barycentric
coordinates. This file defines the map of pairs

`(|V(L)|, |∂V(L)|) ⟶ X.closedStratumPair s`

from the realization of the vertex scheme of `L`, with the polyhedron of its pseudomanifold
boundary in degree `X.dim s`, to the closed stratum of `s` with the union of the closed strata
below `s`. A point `x` goes to the point of `X` whose barycentric coordinate vector is the
ambient point `L.realizationToAmbient x`, through the map
`Geometry.SimplicialComplex.coordinateRealizationMap` to the realization of the triangulating
complex. The ambient point lies in the closed stratum of `s` since `L` and the stratum complex
have the same underlying space
(`PLCell.coe_e_symm_mem_space_stratumComplex_iff`). A point over the pseudomanifold boundary of
`L` lies over the boundary simplices of the stratum complex, by
`Geometry.SimplicialComplex.IsSubdivision.realizationToAmbient_mem_biUnion_pseudomanifoldBoundary`,
and their union is the union of the closed strata below `s`
(`PLCell.biUnion_pseudomanifoldBoundary_stratumComplex`).

The map depends only on `L`, not on a retriangulation of `X` that `L` may come from. This is the
map through which Pardon's proof of Lemma 8.7.4 compares the orientation classes of a stratum
read in two compatible triangulations. Since the stratum complex `K` is a finite subdivision of
itself, it has such a map too, and the map of `L` factors through it along the map of pairs
`Geometry.SimplicialComplex.IsSubdivision.realizationPolyhedronPairHom` of any continuous map
`|V(L)| → |V(K)|` over the identity of the coordinate space: both send a point to the point of
`X` with the same barycentric coordinates.

## Main definitions

* `SymplecticGeometry.PLCell.subdivisionPairHom`: the map of pairs above.

## Main results

* `SymplecticGeometry.PLCell.realizationPolyhedronPairHom_comp_subdivisionPairHom`: the map of
  pairs of `L` is the map of pairs of a map `|V(L)| → |V(K)|` over the coordinate space followed
  by the map of pairs of the stratum complex `K` itself.
* `SymplecticGeometry.PLCell.coe_e_symm_subdivisionPairHom_fst_apply`: the barycentric coordinate
  vector of the image of a point `x` is `L.realizationToAmbient x`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

noncomputable section

open Set AbstractSimplicialComplex PreAbstractSimplicialComplex CategoryTheory
open Geometry.SimplicialComplex (coordinateRealizationMap coe_coordinateRealizationMap_apply)

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}} {s : X.Idx} {L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}

/-- The underlying space of a subdivision `L` of the stratum complex of `s` lies in the image of
the realization of the triangulating complex under the barycentric-coordinate map. -/
private theorem space_subset_range (h : L.IsSubdivision (X.stratumComplex s)) :
    L.space ⊆ range fun y : Realization X.triangulation.K => (y.val : X.triangulation.ι → ℝ) := by
  rw [h.space_eq, space_stratumComplex]
  exact image_subset_range _ _

/-- The map `coordinateRealizationMap` from the realization of the vertex scheme of `L`, followed
by the triangulation homeomorphism, lands in the closed stratum of `s`. -/
private theorem stratum_e_coordinateRealizationMap_le (h : L.IsSubdivision (X.stratumComplex s))
    (x : Realization L.vertexScheme) :
    X.stratum (X.triangulation.e (coordinateRealizationMap (toFinite _) (space_subset_range h) x))
      ≤ s := by
  rw [← coe_e_symm_mem_space_stratumComplex_iff, Homeomorph.symm_apply_apply,
    coe_coordinateRealizationMap_apply, ← h.space_eq]
  exact L.realizationToAmbient_mem_space x

/-- A point of the realization of the vertex scheme of a finite subdivision `L` of the stratum
complex of `s` lies over the pseudomanifold boundary of `L`, in degree `X.dim s`, only if its
ambient point lies in a closed stratum below `s`. -/
private theorem exists_lt_mem_space_stratumComplex (h : L.IsSubdivision (X.stratumComplex s))
    (hL : L.faces.Finite) {x : Realization L.vertexScheme}
    (hx : x.val.support ∈
      L.vertexScheme.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (X.dim s)) :
    ∃ t < s, L.realizationToAmbient x ∈ (X.stratumComplex t).space := by
  -- The results on subdivisions of pure complexes are stated in normed spaces, and the coordinate
  -- space is normed with the sup norm, which needs a `Fintype` instance.
  have := Fintype.ofFinite X.triangulation.ι
  have hU := h.realizationToAmbient_mem_biUnion_pseudomanifoldBoundary
    (Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite hL) (isPure_stratumComplex s) hx
  rw [biUnion_pseudomanifoldBoundary_stratumComplex] at hU
  simpa only [mem_iUnion, exists_prop] using hU

/-- **The map of pairs from a finite subdivision of a stratum complex to the closed stratum.**
For a finite subdivision `L` of the stratum complex of a stratum `s` of a cell `X`, the map of
pairs from the realization of the vertex scheme of `L`, with the polyhedron of its pseudomanifold
boundary in degree `X.dim s`, to the closed stratum of `s`, with the union of the closed strata
below `s`. It sends a point `x` to the point of `X` whose barycentric coordinate vector is
`L.realizationToAmbient x` (`PLCell.coe_e_symm_subdivisionPairHom_fst_apply`). -/
def subdivisionPairHom (h : L.IsSubdivision (X.stratumComplex s)) (hL : L.faces.Finite) :
    realizationPolyhedronPair L.vertexScheme
        (pseudomanifoldBoundary_le L.vertexScheme.toPreAbstractSimplicialComplex (X.dim s)) ⟶
      X.closedStratumPair s :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨X.triangulation.e
        (coordinateRealizationMap (toFinite _) (space_subset_range h) x.val),
          stratum_e_coordinateRealizationMap_le h _⟩,
      ((X.triangulation.e.continuous.comp
        (coordinateRealizationMap (toFinite _) (space_subset_range h)).continuous).comp
          continuous_subtypeVal).subtype_mk fun x ↦ stratum_e_coordinateRealizationMap_le h x.val⟩
    fun x hx ↦ by
      obtain ⟨t, hts, hxt⟩ :=
        exists_lt_mem_space_stratumComplex h hL (mem_realizationPolyhedron.1 hx)
      refine ((coe_e_symm_mem_space_stratumComplex_iff _ t).1 ?_).trans_lt hts
      rwa [ContinuousMap.coe_mk, Homeomorph.symm_apply_apply, coe_coordinateRealizationMap_apply]

/-- The point of `X` that `PLCell.subdivisionPairHom` gives a point `x` has barycentric
coordinate vector `L.realizationToAmbient x`. -/
@[simp]
theorem coe_e_symm_subdivisionPairHom_fst_apply (h : L.IsSubdivision (X.stratumComplex s))
    (hL : L.faces.Finite)
    (x : (realizationPolyhedronPair L.vertexScheme
      (pseudomanifoldBoundary_le L.vertexScheme.toPreAbstractSimplicialComplex (X.dim s))).fst) :
    ⇑(X.triangulation.e.symm (TopPair.Hom.fst (subdivisionPairHom h hL) x).val).val =
      L.realizationToAmbient x.val := by
  rw [subdivisionPairHom, TopPair.ofInclusionMap_fst_apply, ContinuousMap.coe_mk,
    Homeomorph.symm_apply_apply, coe_coordinateRealizationMap_apply]

/-- **The map of pairs of a finite subdivision factors through the subdivision.** For a finite
subdivision `L` of the stratum complex `K` of `s`, and a continuous map `ψ : |V(L)| → |V(K)|` of
the realizations of the vertex schemes that commutes with the comparison maps into the coordinate
space, such as `Geometry.SimplicialComplex.IsSubdivision.vertexSchemeRealizationHomeomorph`, the
map of pairs `PLCell.subdivisionPairHom` of `L` is the map of pairs of `ψ` followed by
`PLCell.subdivisionPairHom` of `K`, seen as a subdivision of itself. -/
theorem realizationPolyhedronPairHom_comp_subdivisionPairHom [Fintype X.triangulation.ι]
    (h : L.IsSubdivision (X.stratumComplex s)) (hL : L.faces.Finite)
    (ψ : C(Realization L.vertexScheme, Realization (X.stratumComplex s).vertexScheme))
    (hψ : ∀ x, (X.stratumComplex s).realizationToAmbient (ψ x) = L.realizationToAmbient x) :
    h.realizationPolyhedronPairHom
        (Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite hL)
        (isPure_stratumComplex s) ψ hψ ≫
      subdivisionPairHom (Geometry.SimplicialComplex.IsSubdivision.refl _)
        (finite_faces_stratumComplex s) =
    subdivisionPairHom h hL := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  apply X.triangulation.e.symm.injective
  apply Subtype.ext
  apply DFunLike.coe_injective
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, coe_e_symm_subdivisionPairHom_fst_apply,
    coe_e_symm_subdivisionPairHom_fst_apply,
    Geometry.SimplicialComplex.IsSubdivision.coe_realizationPolyhedronPairHom_fst_apply,
    hψ]

end PLCell

end SymplecticGeometry

end

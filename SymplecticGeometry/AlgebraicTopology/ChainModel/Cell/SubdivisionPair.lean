/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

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
ambient point `L.realizationToAmbient x`. The ambient point lies in the closed stratum of `s`
since `L` and the stratum complex have the same underlying space
(`PLCell.coe_e_symm_mem_space_stratumComplex_iff`). A point over the pseudomanifold boundary of
`L` lies over the boundary simplices of the stratum complex
(`Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_iff`), whose union is the
union of the closed strata below `s` (`PLCell.biUnion_pseudomanifoldBoundary_stratumComplex`).

The map depends only on `L`, not on a retriangulation of `X` that `L` may come from. This is the
map through which Pardon's proof of Lemma 8.7.4 compares the orientation classes of a stratum
read in two compatible triangulations.

## Main definitions

* `SymplecticGeometry.PLCell.subdivisionPairHom`: the map of pairs above.

## Main results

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

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X : PLCell.{u}} {s : X.Idx} {L : Geometry.SimplicialComplex ℝ (X.triangulation.ι → ℝ)}

/-- The ambient point of a point of the realization of the vertex scheme of a subdivision `L` of
the stratum complex of `s` is the barycentric coordinate vector of a point of the realization of
the triangulating complex. -/
private theorem realizationToAmbient_mem_range_of_isSubdivision
    (h : L.IsSubdivision (X.stratumComplex s)) (x : Realization L.vertexScheme) :
    L.realizationToAmbient x ∈
      range fun y : Realization X.triangulation.K => (y.val : X.triangulation.ι → ℝ) := by
  have hx := L.realizationToAmbient_mem_space x
  rw [h.space_eq, space_stratumComplex] at hx
  exact image_subset_range _ _ hx

/-- The continuous map from the realization of the vertex scheme of a subdivision `L` of the
stratum complex of `s` to the realization of the triangulating complex of `X` that keeps the
barycentric coordinate vector: a point `x` goes to the point whose coordinate vector is
`L.realizationToAmbient x`. -/
private def realizationMap (h : L.IsSubdivision (X.stratumComplex s)) :
    C(Realization L.vertexScheme, Realization X.triangulation.K) where
  toFun x := (X.triangulation.K.realizationHomeomorphRange (toFinite _)).symm
    ⟨L.realizationToAmbient x, realizationToAmbient_mem_range_of_isSubdivision h x⟩
  continuous_toFun := (Homeomorph.continuous _).comp
    (Geometry.SimplicialComplex.continuous_realizationToAmbient.subtype_mk _)

private theorem coe_realizationMap_apply (h : L.IsSubdivision (X.stratumComplex s))
    (x : Realization L.vertexScheme) :
    ⇑(realizationMap h x).val = L.realizationToAmbient x := by
  simp only [realizationMap, ContinuousMap.coe_mk, coe_realizationHomeomorphRange_symm_apply]

/-- The map `realizationMap h` followed by the triangulation homeomorphism lands in the closed
stratum of `s`. -/
private theorem stratum_e_realizationMap_le (h : L.IsSubdivision (X.stratumComplex s))
    (x : Realization L.vertexScheme) : X.stratum (X.triangulation.e (realizationMap h x)) ≤ s := by
  rw [← coe_e_symm_mem_space_stratumComplex_iff, Homeomorph.symm_apply_apply,
    coe_realizationMap_apply, ← h.space_eq]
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
  have hσL : x.val.support ∈ L.vertexScheme := pseudomanifoldBoundary_le _ _ hx
  obtain ⟨ρ, hρ, hxρ⟩ := mem_iUnion₂.1 ((h.mem_pseudomanifoldBoundary_vertexScheme_iff
    (Geometry.SimplicialComplex.locallyFinite_convexHull_of_finite hL) (isPure_stratumComplex s)
    hσL).1 hx ((Geometry.SimplicialComplex.realizationToAmbient_mem_convexHull_map_iff
      ⟨_, hσL⟩ x).2 subset_rfl))
  have hU := (biUnion_pseudomanifoldBoundary_stratumComplex s).subset <| mem_iUnion₂.2
    ⟨_, (Geometry.SimplicialComplex.mem_pseudomanifoldBoundary_vertexScheme_iff _ _).1 hρ, hxρ⟩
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
    ⟨fun x ↦ ⟨X.triangulation.e (realizationMap h x.val), stratum_e_realizationMap_le h _⟩,
      ((X.triangulation.e.continuous.comp (realizationMap h).continuous).comp
        continuous_subtypeVal).subtype_mk fun x ↦ stratum_e_realizationMap_le h x.val⟩
    fun x hx ↦ by
      obtain ⟨t, hts, hxt⟩ :=
        exists_lt_mem_space_stratumComplex h hL (mem_realizationPolyhedron.1 hx)
      rw [← coe_realizationMap_apply h, ← Homeomorph.symm_apply_apply X.triangulation.e
        (realizationMap h x.val), coe_e_symm_mem_space_stratumComplex_iff] at hxt
      exact hxt.trans_lt hts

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
    Homeomorph.symm_apply_apply, coe_realizationMap_apply]

end PLCell

end SymplecticGeometry

end

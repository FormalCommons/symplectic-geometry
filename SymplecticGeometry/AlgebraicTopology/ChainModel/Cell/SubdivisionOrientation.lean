/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumVertexMap
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.SubdivisionPair

/-!
# The orientation class of a relative top cycle of a subdivided stratum

Let `r` be a retriangulation of the triangulation of a cell `X`, `s` a stratum, and
`L = r.complex.restrictConvexHull (X.stratumComplex s).space` the finite subdivision of the
stratum complex of `s` formed by the simplices of `r` in the closed stratum. A relative top cycle
`z` of Tau Ceti's vertex scheme `L.vertexScheme`, in degree `X.dim s`, gives two classes in the
singular homology of the pair `X.closedStratumPair s`:

* its image `r.stratumOrientationMap s z` in the orientation module of `s` in the cell
  `(PLCell.PLTriangulation.ofRetriangulation r).toPLCell` that `r` triangulates, read in singular
  homology by `PLCell.orientationEquivSingularHomology`;
* the class of its affine singular chain in the pair of polyhedra of `L.vertexScheme` and its
  boundary subcomplex, pushed forward by the map of pairs `PLCell.subdivisionPairHom`, which reads
  a point through its coordinate vector and does not depend on `r`.

The main result,
`OrderedTriangulation.Retriangulation.orientationEquivSingularHomology_stratumOrientationMap`,
says that they agree. The proof follows that of
`SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap`: the map of pairs of
polyhedra of the relabelling `PLCell.stratumSimplicialMap r s`, followed by the triangulation
homeomorphism of the cell that `r` triangulates, is `PLCell.subdivisionPairHom`
(`OrderedTriangulation.Retriangulation.realizationPolyhedronPairMap_stratumSimplicialMap_comp`), and
`r.stratumOrientationMap s` is the map of relative top cycles of that relabelling
(`OrderedTriangulation.Retriangulation.stratumOrientationMap_apply`), whose singular class is the
pushforward of the affine singular class by that map of pairs, for any simplicial map into a cell
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_ofEq_relativeTopCyclesMap`).

## Main results

* `OrderedTriangulation.Retriangulation.realizationPolyhedronPairMap_stratumSimplicialMap_comp`:
  the map of pairs of the relabelling is `PLCell.subdivisionPairHom`.
* `OrderedTriangulation.Retriangulation.orientationEquivSingularHomology_stratumOrientationMap`:
  the comparison of the two classes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6).
-/

public section

noncomputable section

universe u

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti

namespace SymplecticGeometry

namespace OrderedTriangulation.Retriangulation

open PLCell
open PLCell.PLTriangulation (ofRetriangulation)

variable {X : PLCell.{u}} (r : X.triangulation.Retriangulation)
  (s : X.Idx)

/-- For a retriangulation `r`, the map of pairs of polyhedra of the relabelling
`PLCell.stratumSimplicialMap r s`, from the realization of Tau Ceti's vertex scheme of the
complex of the simplices of `r` in the closed stratum of `s` to that of the subcomplex of `s` in
`(ofRetriangulation r).toPLCell`, followed by the triangulation homeomorphism of that cell, is the
map of pairs `PLCell.subdivisionPairHom`. -/
theorem realizationPolyhedronPairMap_stratumSimplicialMap_comp :
    realizationPolyhedronPairMap (κ := (ofRetriangulation r).toPLCell.triangulation.ι)
        (K' := (ofRetriangulation r).toPLCell.triangulation.K) (stratumSimplicialMap r s)
        (pseudomanifoldBoundary_le _ (X.dim s))
        (((ofRetriangulation r).toPLCell.subcomplex s).pseudomanifoldBoundary_le
          (k := (ofRetriangulation r).toPLCell.dim s))
        (map_stratumSimplicialMap_vertexScheme r s).le
        (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le ≫
      ((ofRetriangulation r).toPLCell.realizationPolyhedronPairIso s).hom =
    subdivisionPairHom (restrictConvexHull_isSubdivision_stratumComplex r s)
      (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le) := by
  -- The closed stratum pairs of `(ofRetriangulation r).toPLCell` and of `X` agree by definition;
  -- the lemma is taken for `X`, whose triangulation the right side is computed in.
  refine closedStratumPair_hom_ext X fun x ↦ ?_
  refine Eq.trans ?_ (coord_subdivisionPairHom_fst_apply _ _ x).symm
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, realizationPolyhedronPairIso_hom_fst_apply]
  -- The vertex type and the triangulating complex of `(ofRetriangulation r).toPLCell` are those
  -- of `r.toOrderedTriangulation` only by definition, so `rw` does not see the map of pairs of
  -- polyhedra in this goal.
  erw [coe_realizationPolyhedronPairMap_fst_apply]
  exact (X.triangulation.coord_apply _).trans <|
    (r.coe_e_symm_toOrderedTriangulation_e_apply _).trans
      (realizationToAmbient_realizationHomeomorph_stratumSimplicialMap_realizationMap r s _)

variable [LinearOrder (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices]

/-- **The orientation class of a relative top cycle of a subdivided stratum.** Let `r` be a
retriangulation of the triangulation of a cell `X`, `s` a stratum, and `z` a relative top
cycle, in degree `X.dim s`, of Tau Ceti's vertex scheme of the complex `L` of the simplices of `r`
in the closed stratum of `s`. The singular class in `X.closedStratumPair s` of the image of `z` in
the orientation module of `s` in `(ofRetriangulation r).toPLCell` is the image, under the map of
pairs `PLCell.subdivisionPairHom`, of the relative singular class of the affine singular chain of
`z` (with coefficients moved from `ℤ` to `ULift ℤ`) in the pair of polyhedra of `L.vertexScheme`
and its boundary subcomplex. -/
theorem orientationEquivSingularHomology_stratumOrientationMap
    (z : relativeTopCycles (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s)) :
    (ofRetriangulation r).toPLCell.orientationEquivSingularHomology s
        (r.stratumOrientationMap s z) =
      (TopPair.singularHomologyMap
          (subdivisionPairHom (restrictConvexHull_isSubdivision_stratumComplex r s)
            (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (X.dim s))) (X.dim s)).hom
          (relativeTopCyclesEquivHomology le_rfl (fun _ hσ ↦ r.card_le_of_mem_vertexScheme s hσ)
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (X.dim s) z))) := by
  rw [r.stratumOrientationMap_apply s z]
  refine (orientationEquivSingularHomology_ofEq_relativeTopCyclesMap
    (Y := (ofRetriangulation r).toPLCell)
    (stratumSimplicialMap r s) (map_stratumSimplicialMap_vertexScheme r s).le
    (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le
    (fun _ hσ ↦ r.card_le_of_mem_vertexScheme s hσ) z).trans ?_
  exact congrArg (fun f ↦ ModuleCat.Hom.hom
    (TopPair.singularHomologyMap f (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)) _)
    (r.realizationPolyhedronPairMap_stratumSimplicialMap_comp s)

end OrderedTriangulation.Retriangulation

end SymplecticGeometry

end

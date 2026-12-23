/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StratumVertexMap
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.SubdivisionPair
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology

/-!
# The orientation class of a relative top cycle of a subdivided stratum

Let `r` be a retriangulation of the triangulation of a cell `X` that is compatible with the
strata (`hr : X.IsCompatible r`), `s` a stratum, and
`L = r.complex.restrictConvexHull (X.stratumComplex s).space` the finite subdivision of the
stratum complex of `s` formed by the simplices of `r` in the closed stratum. A relative top cycle
`z` of Tau Ceti's vertex scheme `L.vertexScheme`, in degree `X.dim s`, gives two classes in the
singular homology of the pair `X.closedStratumPair s`:

* its image `hr.stratumOrientationMap s z` in the orientation module of `s` in the cell
  `hr.toPLCell` that `r` triangulates, read in singular homology by
  `PLCell.orientationEquivSingularHomology`;
* the class of its affine singular chain in the pair of polyhedra of `L.vertexScheme` and its
  boundary subcomplex, pushed forward by the map of pairs `PLCell.subdivisionPairHom`, which reads
  a point through its coordinate vector and does not depend on `r`.

The main result,
`SymplecticGeometry.PLCell.IsCompatible.orientationEquivSingularHomology_stratumOrientationMap`,
says that they agree. The proof follows that of
`SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap`: the map of pairs
of polyhedra of the relabelling `PLCell.stratumSimplicialMap r s`, followed by the triangulation
homeomorphism of `hr.toPLCell`, is `PLCell.subdivisionPairHom`
(`PLCell.IsCompatible.realizationPolyhedronPairMap_stratumSimplicialMap_comp`),
and the relabelling passes through the identification of relative top cycles with relative
homology and through the simplicial–singular comparison by their naturality.

The second step holds for any simplicial map into the triangulating complex of a cell that maps a
complex into the subcomplex of a stratum and its boundary subcomplex into that of the stratum
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_ofEq_relativeTopCyclesMap`).

## Main results

* `SymplecticGeometry.PLCell.IsCompatible.card_le_of_mem_vertexScheme`: the faces of
  `L.vertexScheme` have at most `X.dim s + 1` vertices.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_ofEq_relativeTopCyclesMap`: the
  singular class of the image of a relative top cycle under a simplicial map into a cell.
* `SymplecticGeometry.PLCell.IsCompatible.realizationPolyhedronPairMap_stratumSimplicialMap_comp`:
  the map of pairs of the relabelling is `PLCell.subdivisionPairHom`.
* `SymplecticGeometry.PLCell.IsCompatible.orientationEquivSingularHomology_stratumOrientationMap`:
  the comparison of the two classes.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.4.
-/

public section

noncomputable section

universe u

open CategoryTheory AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti

namespace SymplecticGeometry

namespace PLCell

open OrderedTriangulation.Retriangulation

variable {X : PLCell.{u}} {r : X.triangulation.Retriangulation} (hr : X.IsCompatible r)
  (s : X.Idx)

include hr in
/-- For a compatible retriangulation `r`, a face of Tau Ceti's vertex scheme of the complex of the
simplices of `r` in the closed stratum of `s` has at most `X.dim s + 1` vertices. -/
theorem IsCompatible.card_le_of_mem_vertexScheme {σ : Finset
      (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices}
    (hσ : σ ∈ (r.complex.restrictConvexHull
      (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex) :
    σ.card ≤ X.dim s + 1 := by
  classical
  have hmem := (SimplicialMap.map_le_iff _).mp (map_stratumVertexMap_vertexScheme r s).le hσ
  rw [← Finset.card_image_of_injective σ (stratumVertexMap_injective r s)]
  exact (hr.toPLCell.isPseudomanifold s).isPure.card_le hmem

/-- The relabelling `PLCell.stratumSimplicialMap r s` keeps the points of the coordinate space:
the comparison map of the complex of the simplices of `r` in the closed stratum of `s` is that of
`r.complex` after the realization of the relabelling, read through
`Retriangulation.Vertex.realizationHomeomorph`. -/
theorem realizationToAmbient_realizationHomeomorph_stratumSimplicialMap_realizationMap
    (y : Realization (r.complex.restrictConvexHull (X.stratumComplex s).space).vertexScheme) :
    r.complex.realizationToAmbient
        (Vertex.realizationHomeomorph r.complex ((stratumSimplicialMap r s).realizationMap y)) =
      (r.complex.restrictConvexHull (X.stratumComplex s).space).realizationToAmbient y := by
  rw [Geometry.SimplicialComplex.realizationToAmbient_apply,
    Geometry.SimplicialComplex.realizationToAmbient_apply,
    Vertex.realizationHomeomorph_apply_val, SimplicialMap.realizationMap_val,
    coe_stratumSimplicialMap, ← Finsupp.mapDomain_comp, Finsupp.linearCombination_mapDomain]
  congr 2
  funext v
  rw [Function.comp_apply, Function.comp_apply, Vertex.coe_equivVertices_apply,
    stratumVertexMap_apply_val]

/-- For a compatible retriangulation `r`, the map of pairs of polyhedra of the relabelling
`PLCell.stratumSimplicialMap r s`, from the realization of Tau Ceti's vertex scheme of the
complex of the simplices of `r` in the closed stratum of `s` to that of the subcomplex of `s` in
`hr.toPLCell`, followed by the triangulation homeomorphism of `hr.toPLCell`, is the map of pairs
`PLCell.subdivisionPairHom`. -/
theorem IsCompatible.realizationPolyhedronPairMap_stratumSimplicialMap_comp :
    realizationPolyhedronPairMap (κ := hr.toPLCell.triangulation.ι)
        (K' := hr.toPLCell.triangulation.K) (stratumSimplicialMap r s)
        (pseudomanifoldBoundary_le _ (X.dim s))
        ((hr.toPLCell.subcomplex s).pseudomanifoldBoundary_le (k := hr.toPLCell.dim s))
        (map_stratumSimplicialMap_vertexScheme r s).le
        (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le ≫
      (hr.toPLCell.realizationPolyhedronPairIso s).hom =
    subdivisionPairHom ((isCompatible_iff r).mp hr s)
      (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le) := by
  refine TopPair.hom_ext_of_fst _ ?_
  ext x
  apply Subtype.ext
  apply X.triangulation.e.symm.injective
  apply Subtype.ext
  apply DFunLike.coe_injective
  refine Eq.trans ?_ (coe_e_symm_subdivisionPairHom_fst_apply _ _ x).symm
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, realizationPolyhedronPairIso_hom_fst_apply]
  -- The vertex type and the triangulating complex of `hr.toPLCell` are those of
  -- `r.toOrderedTriangulation` only by definition, so `rw` does not see the map of pairs of
  -- polyhedra in this goal.
  erw [coe_realizationPolyhedronPairMap_fst_apply]
  exact (coe_e_symm_toOrderedTriangulation_e_apply r _).trans
    (realizationToAmbient_realizationHomeomorph_stratumSimplicialMap_realizationMap s _)

section RelativeTopCyclesMap

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι} {Y : PLCell.{u}}
  {t : Y.Idx}

/-- **The singular class of the image of a relative top cycle in an orientation module.** Let
`g` be a simplicial map from an abstract simplicial complex `K` on an ordered vertex type to the
triangulating complex of a cell `Y`, mapping `K` into the subcomplex of a stratum `t` and the
boundary subcomplex of `K`, in degree `Y.dim t`, into that of the subcomplex of `t`. For a
relative top cycle `z` of `K` in degree `Y.dim t`, the singular class of its image in the
orientation module of `t` is the image of the relative singular class of the affine singular
chain of `z` (with coefficients moved from `ℤ` to `ULift ℤ`) under the map of pairs of polyhedra
of `g` followed by the triangulation homeomorphism of `Y`. -/
theorem orientationEquivSingularHomology_ofEq_relativeTopCyclesMap
    (g : SimplicialMap K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex)
    (hM : K.toPreAbstractSimplicialComplex.map g ≤ Y.subcomplex t)
    (hB : (K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary (Y.dim t)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t))
    (hk : ∀ σ ∈ K.toPreAbstractSimplicialComplex, σ.card ≤ Y.dim t + 1)
    (z : K.toPreAbstractSimplicialComplex.relativeTopCycles ℤ (Y.dim t)) :
    Y.orientationEquivSingularHomology t
        (LinearEquiv.ofEq _ _ (orientation_def t).symm (relativeTopCyclesMap ℤ hM hB z)) =
      (TopPair.singularHomologyMap
          (realizationPolyhedronPairMap g (pseudomanifoldBoundary_le _ (Y.dim t))
              ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t)) hM hB ≫
            (Y.realizationPolyhedronPairIso t).hom)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.dim t)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (Y.dim t))) (Y.dim t)).hom
          (relativeTopCyclesEquivHomology le_rfl hk
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (Y.dim t) z))) := by
  have hk' : ∀ σ ∈ Y.subcomplex t, σ.card ≤ Y.dim t + 1 :=
    fun _ hσ ↦ (Y.isPseudomanifold t).isPure.card_le hσ
  rw [orientationEquivSingularHomology_apply, ← LinearEquiv.ofEq_symm (orientation_def t),
    LinearEquiv.apply_symm_apply,
    relativeTopCyclesAddEquiv_relativeTopCyclesMap,
    relativeTopCyclesEquivHomology_relativeTopCyclesMap le_rfl (Y.subcomplex_le t) hk hk' (g := g)]
  -- Move the simplicial map through the simplicial–singular comparison by its naturality.
  have hnat := congrArg (fun f ↦ ModuleCat.Hom.hom f
      (relativeTopCyclesEquivHomology le_rfl hk
        (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (Y.dim t) z)))
    (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_naturality (ULift.{u} ℤ) g
      (pseudomanifoldBoundary_le _ (Y.dim t))
      ((Y.subcomplex t).pseudomanifoldBoundary_le (k := Y.dim t)) hM hB (Y.dim t))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
  rw [hnat, ← relativeOrderedSimplicialHomologyIsoSingularHomology_hom_eq_homologyMap,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end RelativeTopCyclesMap

variable [LinearOrder (r.complex.restrictConvexHull (X.stratumComplex s).space).vertices]

/-- **The orientation class of a relative top cycle of a subdivided stratum.** Let `r` be a
retriangulation compatible with the strata of a cell `X`, `s` a stratum, and `z` a relative top
cycle, in degree `X.dim s`, of Tau Ceti's vertex scheme of the complex `L` of the simplices of `r`
in the closed stratum of `s`. The singular class in `X.closedStratumPair s` of the image of `z` in
the orientation module of `s` in `hr.toPLCell` is the image, under the map of pairs
`PLCell.subdivisionPairHom`, of the relative singular class of the affine singular chain of `z`
(with coefficients moved from `ℤ` to `ULift ℤ`) in the pair of polyhedra of `L.vertexScheme` and
its boundary subcomplex. -/
theorem IsCompatible.orientationEquivSingularHomology_stratumOrientationMap
    (z : relativeTopCycles (r.complex.restrictConvexHull
        (X.stratumComplex s).space).vertexScheme.toPreAbstractSimplicialComplex ℤ (X.dim s)) :
    hr.toPLCell.orientationEquivSingularHomology s (hr.stratumOrientationMap s z) =
      (TopPair.singularHomologyMap
          (subdivisionPairHom ((isCompatible_iff r).mp hr s)
            (r.finite_faces.subset Geometry.SimplicialComplex.restrictConvexHull_le))
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        ((HomologicalComplex.homologyMap
            (relativeAffineSingularChainMap (ULift.{u} ℤ)
              (pseudomanifoldBoundary_le _ (X.dim s))) (X.dim s)).hom
          (relativeTopCyclesEquivHomology le_rfl (fun _ hσ ↦ hr.card_le_of_mem_vertexScheme s hσ)
            (relativeTopCyclesAddEquiv _ ULift.ringEquiv.symm (X.dim s) z))) := by
  -- The image of `z` in the orientation module is its image under the map of relative top
  -- cycles of the simplicial map `stratumSimplicialMap r s`.
  have hz : hr.stratumOrientationMap s z =
      LinearEquiv.ofEq _ _ (orientation_def (X := hr.toPLCell) s).symm
        (relativeTopCyclesMap ℤ (map_stratumSimplicialMap_vertexScheme r s).le
          (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le z) := by
    apply Subtype.ext
    rw [hr.coe_stratumOrientationMap_apply s z]
    refine Eq.trans ?_ (LinearEquiv.coe_ofEq_apply _ _).symm
    refine Eq.trans ?_ (coe_relativeTopCyclesMap_apply _ _ z).symm
    simp only [coe_stratumSimplicialMap]
    -- The two sides differ only in the vertex type, `Vertex r.complex`, which is that of
    -- `hr.toPLCell` by definition.
    rfl
  rw [hz]
  refine (orientationEquivSingularHomology_ofEq_relativeTopCyclesMap (Y := hr.toPLCell)
    (stratumSimplicialMap r s) (map_stratumSimplicialMap_vertexScheme r s).le
    (map_stratumSimplicialMap_pseudomanifoldBoundary r s _).le
    (fun _ hσ ↦ hr.card_le_of_mem_vertexScheme s hσ) z).trans ?_
  exact congrArg (fun f ↦ ModuleCat.Hom.hom
    (TopPair.singularHomologyMap f (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)) _)
    (hr.realizationPolyhedronPairMap_stratumSimplicialMap_comp s)

end PLCell

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Face.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoStratumDim
public import SymplecticGeometry.AlgebraicTopology.ChainModel.SingularIncidence
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import SymplecticGeometry.AlgebraicTopology.Singular.Triple

/-!
# Transport of orientation modules along isomorphisms of cells

An isomorphism of cells `e : X ⟶ Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
homeomorphism that keeps the strata, not a simplicial isomorphism of the triangulations, so it
does not act on the simplicial chains that define the orientation modules. It does act on
singular homology, and the orientation module of a stratum `s` is the singular homology of the
pair `X.closedStratumPair s` in degree `X.dim s`
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology`). This file transports orientation
modules along `e` through that identification: the transport from `X.orientation s` to
`Y.orientation t`, for `e.idxIso s = t`, is the composite of

* the identification of `X.orientation s` with singular homology;
* the map of singular homology induced by the isomorphism of pairs
  `SymplecticGeometry.PLCell.Iso.closedStratumPairIso`, followed by the change of degree from
  `X.dim s` to `Y.dim t` (`SymplecticGeometry.PLCell.Iso.dim_idxIso`);
* the inverse of the identification of `Y.orientation t` with singular homology.

The transport is a `ℤ`-linear isomorphism: an isomorphism of cells may reverse orientations, so it
need not send a chosen generator to a chosen generator.

The target stratum is given as `t` together with a proof of `e.idxIso s = t`, so that the
compatibility with the identities `𝟙 X`, the composites `e ≫ f` and the inverses `inv e` of the
groupoid of cells holds without casts, although `Iso.idxIso (𝟙 X) s` and `Iso.idxIso (e ≫ f) s`
are `s` and `f.idxIso (e.idxIso s)` only after unfolding.

The section on maps of vertices treats an isomorphism of cells that a map of vertices
`φ : X.triangulation.ι ↪ Y.triangulation.ι` realizes through the triangulations: the barycentric
coordinates of `e x` are those of `x` pushed forward along `φ`. Then the simplicial map of `φ`
(`SymplecticGeometry.OrderedTriangulation.Realizes.simplicialMap`) maps the subcomplex of each
stratum `s`, and its boundary subcomplex, into those of `e.idxIso s`, and the transport along `e`
is the map of relative top cycles of `φ`. The proof compares the two sides in singular homology:
under the identifications `SymplecticGeometry.PLCell.realizationPolyhedronPairIso` of the pairs of
closed strata with pairs of polyhedra, the map of pairs of `e` is the map of pairs of polyhedra of
`φ`. Under the identifications with singular homology, such a map of pairs of closed strata acts
as the map of relative top cycles of the simplicial map that realizes it
(`SymplecticGeometry.PLCell.orientationEquivSingularHomology_relativeTopCyclesMap_of_comp`). This
comparison needs of `φ` only that its map of pairs of
polyhedra agrees with the map of pairs of `e`, so it is stated for any simplicial map with that
property (`SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp`),
before the section on maps of vertices. Since the dimensions of `s` and of `e.idxIso s` agree only
propositionally, the steps that involve the orientation module of `Y` take a degree `n` and an
equality `Y.dim t = n`, which `subst` removes.

The isomorphisms of cells `SymplecticGeometry.PLCell.faceTopIso` and
`SymplecticGeometry.PLCell.faceFaceIso` are realized by the inclusions of vertices
`SymplecticGeometry.PLCell.faceVertexEmb` and `SymplecticGeometry.PLCell.faceFaceVertexEmb`,
which are strictly increasing. So the transport along them moves functions on finite sets of
vertices along these inclusions, as the isomorphisms
`SymplecticGeometry.PLCell.faceOrientationEquiv` of the orientation modules of faces do, and the
section on faces expresses the transport by those isomorphisms.

The isomorphism of cells `SymplecticGeometry.PLCell.faceProdIso` from the face of `X.prod Y` at
`(s, t)` to the product of the faces is realized by the splitting of vertices
`SymplecticGeometry.PLCell.faceProdVertexEmb`, which is strictly increasing for the
lexicographic orders. So the transport along it moves functions on finite sets of vertices along
that splitting; the isomorphisms of faces move them along the inclusions of vertices, and the
product isomorphisms `SymplecticGeometry.PLCell.orientationProd` are signed staircase products,
which commute with both relabellings (`SymplecticGeometry.staircaseProd_mapDomain_map`). Hence
the transport along `faceProdIso` commutes with the product isomorphisms, once both sides are
read in `X.prod Y`, `X` and `Y` by the isomorphisms of faces.

The last section shows that the transport commutes with the incidence maps
`SymplecticGeometry.PLCell.incidence`. For strata `t < s` of `X` of codimension one, the
incidence map from `s` to `t` is read off from the connecting morphism of the triple
`SymplecticGeometry.PLCell.lowerStrataTriple t s`
(`SymplecticGeometry.PLCell.lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology`).
The homeomorphism of `e` maps this triple to the triple of `e.idxIso t < e.idxIso s` in `Y`
(`SymplecticGeometry.PLCell.Iso.lowerStrataTripleHom`), compatibly with the maps of pairs of
closed strata and their inclusions, so the naturality of connecting morphisms of triples
(`TauCeti.TopTriple.singularHomologyδ_naturality`) carries the incidence map of `X` to that of
`Y`. The dimensions of the strata of `X` and of `Y` agree only propositionally: the changes of
degree pass the connecting morphism of the triple of `Y` by
`TauCeti.TopTriple.singularHomologyδ_comp_singularHomologyCongrDegreeIso_hom`.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.orientationEquiv`: the transport of the orientation module of a
  stratum along an isomorphism of cells.
* `SymplecticGeometry.PLCell.Iso.lowerStrataTripleHom`: the map of triples of strata induced by an
  isomorphism of cells.

## Main results

* `SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`: under the
  identifications with singular homology, in any degree equal to the dimensions of the strata,
  the transport is the map of singular homology induced by the isomorphism of pairs.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_id`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_id_apply`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_of_eq_id`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_of_eq_id`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_comp`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_inv`: the transport along the identity is the
  identity, along a composite it is the composite, and along the inverse it is the inverse.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp`: the
  transport along `e` is the map of relative top cycles of any simplicial map of the triangulating
  complexes whose map of pairs of polyhedra is the map of pairs of closed strata of `e`.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap`: the transport
  along `e` is the map of relative top cycles of a map of vertices that realizes `e`.
* `SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`: if moreover the map of
  vertices is strictly increasing on each face of the subcomplex of the stratum, the transport
  along `e` is
  `Finsupp.mapDomain (Finset.map φ)` on functions on finite sets of vertices.
* `PLCell.Iso.toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply`: for an
  isomorphism from a face of `X` realized by a strictly increasing map of vertices, the transport
  back along it, read in `X` through the face, is `Finsupp.mapDomain (Finset.map ψ)` for a map of
  vertices `ψ` that completes the map of vertices to the inclusion of the face.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_stdSimplexCongr_stdSimplexOrientation`:
  the transport along the isomorphism of standard simplices of an order isomorphism of vertices
  sends the standard generator of a stratum to the standard generator of its image.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_eqToHom_simplex_stdSimplexOrientation`: the
  transport along `eqToHom` between standard simplices of equal dimensions keeps the standard
  generator of the top stratum.
* `PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex`: at strata whose
  subcomplexes are single vertices, the transport along `e` keeps the coefficient of the vertex.
  No map of vertices needs to realize `e`: the closed strata are points
  (`SymplecticGeometry.PLCell.eq_of_stratum_le_of_subcomplex_eq_simplex`).
* `SymplecticGeometry.PLCell.orientationEquiv_faceTopIso`: the transport along `X.faceTopIso`
  is `X.faceOrientationEquiv ⊤`.
* `SymplecticGeometry.PLCell.orientationEquiv_faceFaceIso_trans_faceOrientationEquiv`: the
  transport along `X.faceFaceIso s t`, followed by the isomorphism of the face of `X` at `t.val`,
  is the composite of the isomorphisms of the face of the face and of the face of `X` at `s`.
* `PLCell.orientationProd_trans_faceProdIso_orientationEquiv_symm_trans_faceOrientationEquiv`,
  `PLCell.faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul`:
  the transport along `X.faceProdIso Y s t` commutes with the product isomorphisms, read in
  `X.prod Y`, `X` and `Y` through the isomorphisms of faces.
* `PLCell.orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul`:
  the same, followed by the transport along an isomorphism out of the product of the faces.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_incidence`,
  `SymplecticGeometry.PLCell.Iso.incidence_trans_orientationEquiv`: the transport along `e`
  commutes with the incidence maps of `X` and of `Y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (the long exact sequence of a
  triple and its naturality)
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace PLCell

open TauCeti

variable {X Y Z : PLCell.{u}}

namespace Iso

/-- The **transport of orientation modules** along an isomorphism of cells `e` with
`e.idxIso s = t`: the `ℤ`-linear isomorphism from `X.orientation s` to `Y.orientation t` that,
under the identifications of both with relative singular homology
(`PLCell.orientationEquivSingularHomology`), is the map induced by the isomorphism of pairs
`PLCell.Iso.closedStratumPairIso`, in the common dimension of the two strata. -/
def orientationEquiv (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    X.orientation s ≃ₗ[ℤ] Y.orientation t :=
  (X.orientationEquivSingularHomology s).trans <|
    (AddEquiv.toIntLinearEquiv
      (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso h) (X.dim s) ≪≫
        (Y.closedStratumPair t).singularHomologyCongrDegreeIso _
          (by rw [← h, dim_idxIso])).toLinearEquiv.toAddEquiv).trans
      (Y.orientationEquivSingularHomology t).symm

/-- `PLCell.Iso.orientationEquiv` unfolded: the composite of the identification with singular
homology for `X`, the map of the isomorphism of pairs and the change of degree, and the inverse
identification for `Y`. -/
theorem orientationEquiv_def (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    e.orientationEquiv h =
      (X.orientationEquivSingularHomology s).trans
        ((AddEquiv.toIntLinearEquiv
          (TopPair.singularHomologyMapIso _ (e.closedStratumPairIso h) (X.dim s) ≪≫
            (Y.closedStratumPair t).singularHomologyCongrDegreeIso _
              (by rw [← h, dim_idxIso])).toLinearEquiv.toAddEquiv).trans
          (Y.orientationEquivSingularHomology t).symm) :=
  (rfl)

/-- Under the identifications of the orientation modules with relative singular homology, moved
to any degree `n` equal to the dimensions of the strata, the transport of orientation modules
along an isomorphism of cells `e` is the map of singular homology induced by the map of pairs
`PLCell.Iso.closedStratumPairHom` of `e`. -/
theorem orientationEquivSingularHomology_orientationEquiv (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) {n : ℕ} (hs : X.dim s = n) (ht : Y.dim t = n) (z : X.orientation s) :
    Y.orientationEquivSingularHomology t (e.orientationEquiv h z) =
      ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).inv.hom
        ((TopPair.singularHomologyMap (e.closedStratumPairHom h)
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
          (((X.closedStratumPair s).singularHomologyCongrDegreeIso
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hs).hom.hom
            (X.orientationEquivSingularHomology s z))) := by
  subst hs
  simp [orientationEquiv_def]

/-- The transport of orientation modules along the identity of a cell is the identity. -/
@[simp]
theorem orientationEquiv_id (s : X.Idx) (h : Iso.idxIso (𝟙 X) s = s) :
    Iso.orientationEquiv (𝟙 X) h = LinearEquiv.refl ℤ (X.orientation s) := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (X.orientationEquivSingularHomology s).injective
  rw [orientationEquivSingularHomology_orientationEquiv _ h rfl rfl]
  simp

/-- The transport of an orientation along the identity of a cell is that orientation: the applied
form of `orientationEquiv_id`. -/
theorem orientationEquiv_id_apply (s : X.Idx) (h : Iso.idxIso (𝟙 X) s = s)
    (z : X.orientation s) : Iso.orientationEquiv (𝟙 X) h z = z := by
  rw [orientationEquiv_id, LinearEquiv.refl_apply]

/-- The transport of orientation modules along an isomorphism of cells `e : X ⟶ X` that equals the
identity is the identity. Unlike `orientationEquiv_id`, this applies where `e` is the identity
only up to a proof, such as an `eqToHom` or an isomorphism that is `𝟙 X` by definition. -/
theorem orientationEquiv_of_eq_id {e : X ⟶ X} (he : e = 𝟙 X) {s : X.Idx} (h : e.idxIso s = s) :
    e.orientationEquiv h = LinearEquiv.refl ℤ (X.orientation s) := by
  subst he
  exact orientationEquiv_id s h

/-- The transport of an orientation along an isomorphism of cells `e : X ⟶ X` that equals the
identity is that orientation: the applied form of `orientationEquiv_of_eq_id`. -/
theorem orientationEquiv_apply_of_eq_id {e : X ⟶ X} (he : e = 𝟙 X) {s : X.Idx}
    (h : e.idxIso s = s) (z : X.orientation s) : e.orientationEquiv h z = z := by
  subst he
  exact orientationEquiv_id_apply s h z

/-- The transports of orientation modules along equal isomorphisms of cells agree. -/
theorem orientationEquiv_congr {e e' : X ⟶ Y} (he : e = e') {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) (h' : e'.idxIso s = t) :
    e.orientationEquiv h = e'.orientationEquiv h' := by
  subst he
  rfl

/-- The transports of orientation modules to the greatest strata along isomorphisms of cells
`e : X ⟶ Y` and `e' : X ⟶ Y'` agree, as elements of heterogeneous types, when the targets are
equal and `e` and `e'` agree up to that equality. Unlike `orientationEquiv_congr`, the targets
need not be the same cell by definition. -/
theorem orientationEquiv_apply_heq {Y' : PLCell.{u}} (hY : Y = Y') {e : X ⟶ Y} {e' : X ⟶ Y'}
    (he : e ≍ e') {s : X.Idx} (h : e.idxIso s = ⊤) (h' : e'.idxIso s = ⊤) (z : X.orientation s) :
    e.orientationEquiv h z ≍ e'.orientationEquiv h' z := by
  subst hY
  obtain rfl := eq_of_heq he
  rfl

/-- The transport of orientation modules along a composite of isomorphisms of cells is the
composite of the transports. -/
theorem orientationEquiv_comp (e : X ⟶ Y) (f : Y ⟶ Z) {s : X.Idx} {t : Y.Idx} {r : Z.Idx}
    (h : e.idxIso s = t) (h' : f.idxIso t = r) (h'' : Iso.idxIso (e ≫ f) s = r) :
    Iso.orientationEquiv (e ≫ f) h'' = (e.orientationEquiv h).trans (f.orientationEquiv h') := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (Z.orientationEquivSingularHomology r).injective
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  have hr : Z.dim r = X.dim s := by rw [← h', dim_idxIso, ht]
  rw [LinearEquiv.trans_apply, orientationEquivSingularHomology_orientationEquiv _ h'' rfl hr,
    orientationEquivSingularHomology_orientationEquiv _ h' ht hr,
    orientationEquivSingularHomology_orientationEquiv _ h rfl ht,
    ← closedStratumPairHom_comp e f h h', TopPair.singularHomologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, Iso.inv_hom_id_apply]

/-- Transporting an orientation along `e` and then along `f` is transporting it along the
composite `e ≫ f`. This is the form of `orientationEquiv_comp` that `simp` uses. -/
@[simp]
theorem orientationEquiv_comp_apply (e : X ⟶ Y) (f : Y ⟶ Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) (z : X.orientation s) :
    f.orientationEquiv h' (e.orientationEquiv h z) =
      Iso.orientationEquiv (e ≫ f) (by rw [comp_idxIso, OrderIso.trans_apply, h, h']) z := by
  rw [orientationEquiv_comp e f h h', LinearEquiv.trans_apply]

/-- The transport of orientation modules along the inverse of an isomorphism of cells is the
inverse of the transport. -/
theorem orientationEquiv_inv (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t)
    (h' : Iso.idxIso (inv e) t = s) :
    Iso.orientationEquiv (inv e) h' = (e.orientationEquiv h).symm := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (e.orientationEquiv h).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply,
    ← orientationEquiv_comp (inv e) e h' h (by rw [comp_idxIso, OrderIso.trans_apply, h', h]),
    orientationEquiv_apply_of_eq_id (IsIso.inv_hom_id e)]

/-- The inverse of the transport along `e` is the transport along `inv e`. This is the form of
`orientationEquiv_inv` that `simp` uses. -/
@[simp]
theorem symm_orientationEquiv (e : X ⟶ Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.orientationEquiv h).symm =
      Iso.orientationEquiv (inv e) (by rw [inv_idxIso, OrderIso.symm_apply_eq, h]) :=
  (orientationEquiv_inv e h _).symm

section SimplicialMap

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-- **Transport of orientation modules along a simplicial map.** Let `e.idxIso s = t`, and let
`g` be a simplicial map of the triangulating complexes that maps the subcomplex of `s`, and its
boundary subcomplex, into those of `t`, and whose map of pairs of polyhedra is the map of pairs of
closed strata of `e` under the identifications of these pairs with pairs of polyhedra. Then the
transport of orientation modules along `e` is the map of relative top cycles of `g`, followed by
the change of degree from `X.dim s` to `Y.dim t`. -/
theorem orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp (e : X ⟶ Y)
    (g : SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex)
    {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) (ht : Y.dim t = X.dim s)
    (hM : (X.subcomplex s).map g ≤ Y.subcomplex t)
    (hB : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s))
    (hsq : (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ hM hB ≫
        (Y.realizationPolyhedronPairIsoOfDimEq t ht).hom)
    (z : X.orientation s) :
    e.orientationEquiv h z =
      LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht])
        (relativeTopCyclesMap ℤ hM hB (LinearEquiv.ofEq _ _ (orientation_def s) z))) := by
  -- Compare both sides in singular homology of the pair of closed strata of `t`, in degree
  -- `X.dim s`.
  apply (Y.orientationEquivSingularHomology t).injective
  apply (ModuleCat.mono_iff_injective ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).hom).mp inferInstance
  rw [orientationEquivSingularHomology_orientationEquiv e h rfl ht z, Iso.inv_hom_id_apply,
    orientationEquivSingularHomology_relativeTopCyclesMap_of_comp ht g hM hB _ hsq,
    TopPair.singularHomologyCongrDegreeIso_refl, Iso.refl_hom, ModuleCat.hom_id,
    LinearMap.id_apply]

end SimplicialMap

section VertexMap

open PreAbstractSimplicialComplex AbstractSimplicialComplex

variable (e : X ⟶ Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : X.triangulation.Realizes Y.triangulation φ e)

include hφ

/-- Under the identifications of the pairs of closed strata with pairs of polyhedra, the map of
pairs of `e` is the map of pairs of polyhedra of the simplicial map given by `φ`. -/
private theorem realizationPolyhedronPairIso_hom_comp_closedStratumPairHom {s : X.Idx}
    {t : Y.Idx} (h : e.idxIso s = t) (ht : Y.dim t = X.dim s) :
    (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ (map_subcomplex_le_subcomplex e hφ h)
          (map_pseudomanifoldBoundary_le_pseudomanifoldBoundary e hφ h rfl ht) ≫
        (Y.realizationPolyhedronPairIsoOfDimEq t ht).hom := by
  refine closedStratumPair_hom_ext Y fun x ↦ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    closedStratumPairHom_fst_apply, realizationPolyhedronPairIso_hom_fst_apply,
    realizationPolyhedronPairIsoOfDimEq_hom_fst_apply,
    coe_realizationPolyhedronPairMap_fst_apply, hφ.apply_e_eq_e_realizationMap]

/-- **Transport of orientation modules along a map of vertices.** If a map of vertices `φ`
realizes `e`, then for `e.idxIso s = t` the transport of orientation modules along `e` is the map
of relative top cycles of the simplicial map given by `φ`, from the subcomplex of `s` to that of
`t`, followed by the change of degree from `X.dim s` to `Y.dim t`. -/
theorem orientationEquiv_apply_eq_relativeTopCyclesMap {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) (ht : Y.dim t = X.dim s) (z : X.orientation s) :
    e.orientationEquiv h z =
      LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht])
        (relativeTopCyclesMap ℤ (map_subcomplex_le_subcomplex e hφ h)
          (map_pseudomanifoldBoundary_le_pseudomanifoldBoundary e hφ h rfl ht)
          (LinearEquiv.ofEq _ _ (orientation_def s) z))) :=
  orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp e _ h ht _ _
    (realizationPolyhedronPairIso_hom_comp_closedStratumPairHom e hφ h ht) z

/-- **Transport of orientation modules along a map of vertices increasing on each face.** Let
`φ` be a map of vertices that realizes `e` through the triangulations: the barycentric
coordinates of `e x` are those of `x` pushed forward along `φ`. Let `e.idxIso s = t`, and let `φ`
be strictly increasing on each face of the subcomplex of `s`. Then the transport of orientation
modules along `e` moves, on functions on finite sets of vertices, the coefficient of each face
`σ` of the subcomplex of `s` to the face `σ.map φ` of the subcomplex of `t`. -/
theorem toFinsetFinsupp_orientationEquiv_apply {s : X.Idx} {t : Y.Idx}
    (hmono : ∀ σ ∈ X.subcomplex s, StrictMonoOn φ (↑σ : Set X.triangulation.ι))
    (h : e.idxIso s = t) (z : X.orientation s) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t) (e.orientationEquiv h z).val =
      Finsupp.mapDomain (Finset.map φ)
        (OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val) := by
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  rw [orientationEquiv_apply_eq_relativeTopCyclesMap e hφ h ht, toFinsetFinsupp_val_ofEq_cast ht]
  refine (toFinsetFinsupp_relativeTopCyclesMap_apply (f := hφ.simplicialMap)
    (by rwa [OrderedTriangulation.Realizes.coe_simplicialMap]) _ _ _).trans ?_
  rw [OrderedTriangulation.Realizes.coe_simplicialMap,
    funext fun σ ↦ (Finset.map_eq_image φ σ).symm, LinearEquiv.coe_ofEq_apply]

end VertexMap

section StdSimplexCongr

variable {ι κ : Type u} [LinearOrder ι] [Fintype ι] [Nonempty ι] [LinearOrder κ] [Fintype κ]
  [Nonempty κ]

/-- The transport of orientation modules along the isomorphism of standard simplices
`PLCell.stdSimplexCongr e` of an order isomorphism `e` of vertex types sends the standard
generator of a stratum `V` to the standard generator of its image `W`. -/
theorem orientationEquiv_stdSimplexCongr_stdSimplexOrientation (e : ι ≃o κ)
    {V : (stdSimplex ι).Idx} {W : (stdSimplex κ).Idx}
    (h : (stdSimplexCongr e.toEquiv).idxIso V = W) :
    (stdSimplexCongr e.toEquiv).orientationEquiv h (stdSimplexOrientation V) =
      stdSimplexOrientation W := by
  subst h
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  refine (toFinsetFinsupp_orientationEquiv_apply _ (φ := e.toEquiv.toEmbedding)
    (realizes_stdSimplexCongr e.toEquiv)
    (fun _ _ ↦ e.strictMono.strictMonoOn _) _ _).trans ?_
  rw [toFinsetFinsupp_stdSimplexOrientation, toFinsetFinsupp_stdSimplexOrientation,
    Finsupp.mapDomain_single, coe_coe_stdSimplexCongr_idxIso_apply]

end StdSimplexCongr

/-- The transport of orientation modules along the isomorphism `eqToHom` between the standard
simplices `PLCell.simplex k` and `PLCell.simplex m`, for `k = m`, sends the standard generator of
the top stratum to the standard generator of the top stratum. -/
theorem orientationEquiv_eqToHom_simplex_stdSimplexOrientation {k m : ℕ} (e : k = m) :
    orientationEquiv (eqToHom (congrArg simplex.{u} e)) (OrderIso.map_top _)
        (stdSimplexOrientation (⊤ : (simplex.{u} k).Idx)) =
      stdSimplexOrientation (⊤ : (simplex.{u} m).Idx) := by
  subst e
  rw [eqToHom_refl, orientationEquiv_id_apply]

/-- **Transport from a face along a map of vertices.** Let `e` be an isomorphism from the face of
`X` at `r` to `Y`, realized by a strictly increasing map of vertices `φ`, and let `ψ` be a map of
vertices of `Y` into `X` such that `φ` followed by `ψ` is the inclusion of the vertices of the
face. For `e.idxIso u = t` and an orientation `y` of `t`, the transport of `y` back along `e`,
read in `X` by `PLCell.faceOrientationEquiv`, moves on functions on finite sets of vertices the
coefficient of each face `σ` to the face `σ.map ψ`. -/
theorem toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply {r : X.Idx}
    (e : X.face r ⟶ Y) {φ : (X.face r).triangulation.ι ↪ Y.triangulation.ι}
    (hφ : (X.face r).triangulation.Realizes Y.triangulation φ e)
    (hmono : StrictMono φ) {ψ : Y.triangulation.ι ↪ X.triangulation.ι}
    (hψ : φ.trans ψ = X.faceVertexEmb r) {u : (X.face r).Idx} {t : Y.Idx}
    (h : e.idxIso u = t) (y : Y.orientation t) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim u.val)
        (X.faceOrientationEquiv r u ((e.orientationEquiv h).symm y)).val =
      Finsupp.mapDomain (Finset.map ψ)
        (OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t) y.val) := by
  have he := toFinsetFinsupp_orientationEquiv_apply e hφ (fun _ _ ↦ hmono.strictMonoOn _) h
    ((e.orientationEquiv h).symm y)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [toFinsetFinsupp_faceOrientationEquiv, he, ← Finsupp.mapDomain_comp]
  refine congrArg (Finsupp.mapDomain · _) (funext fun σ ↦ ?_)
  rw [Function.comp_apply, Finset.map_map, hψ]

/-! ### Strata of dimension zero -/

section DimZero

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-- **Transport of orientation modules at a stratum of dimension zero.** Let `e.idxIso s = t`,
where the subcomplex of `s` is the single vertex `v` and that of `t` the single vertex `w`, so
that both strata have dimension `0` and both closed strata are points. Then the transport of
orientation modules along `e` keeps the coefficient of the vertex: on functions on finite sets of
vertices, it sends the function of `z` to the single function at `{w}` with the coefficient of
`{v}` in `z`. -/
theorem toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex (e : X ⟶ Y)
    {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) {v : X.triangulation.ι}
    {w : Y.triangulation.ι} (hv : X.subcomplex s = PreAbstractSimplicialComplex.simplex {v})
    (hw : Y.subcomplex t = PreAbstractSimplicialComplex.simplex {w}) (z : X.orientation s) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t) (e.orientationEquiv h z).val =
      Finsupp.single {w} (OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val {v}) := by
  have hs : X.dim s = 0 := by
    obtain ⟨σ, hσ, hσc⟩ := (X.isPseudomanifold s).exists_facet
    rw [hv, mem_simplex] at hσ
    have := Finset.card_le_card hσ.2
    rw [Finset.card_singleton] at this
    omega
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  -- The constant map of vertices to `w` is simplicial, maps the subcomplex of `s` onto that of
  -- `t`, and the boundary subcomplexes in dimension `0` are empty.
  have hwK : {w} ∈ Y.triangulation.K.toPreAbstractSimplicialComplex :=
    Y.subcomplex_le t (hw ▸ self_mem_simplex.mpr (Finset.singleton_nonempty w))
  let g : SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex :=
    ⟨fun _ ↦ w, fun σ hσ ↦ by
      rwa [Finset.image_const
        (X.triangulation.K.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσ).1]⟩
  have hM : (X.subcomplex s).map g ≤ Y.subcomplex t := by
    rintro _ ⟨σ, hσ, rfl⟩
    rw [hw]
    refine mem_simplex.mpr ⟨Finset.image_nonempty.mpr ((X.subcomplex s).isRelLowerSet_faces hσ).1,
      fun x hx ↦ ?_⟩
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_singleton_self w
  have hB : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s) := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨-, τ, hτ, hτc, -⟩ := mem_pseudomanifoldBoundary.mp hσ
    rw [hs, Finset.card_eq_zero] at hτc
    exact absurd ((X.subcomplex s).isRelLowerSet_faces hτ).1 (hτc ▸ Finset.not_nonempty_empty)
  -- Both maps of pairs land in the closed stratum of `t`, which is a point.
  have hpt (a b : (Y.closedStratumPair t).fst) : a = b :=
    Subtype.ext (Y.eq_of_stratum_le_of_subcomplex_eq_simplex hw a.property b.property)
  have hsq : (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ hM hB ≫ (Y.realizationPolyhedronPairIsoOfDimEq t ht).hom :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun _ ↦ hpt _ _)
  have hsupp : OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val =
      Finsupp.single {v} (OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val {v}) := by
    refine Finsupp.eq_single_iff.mpr ⟨fun σ hσ ↦ ?_, rfl⟩
    have hσs := (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).1
    rw [hv, mem_simplex] at hσs
    exact Finset.mem_singleton.mpr ((Finset.Nonempty.subset_singleton_iff hσs.1).mp hσs.2)
  rw [orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp e g h ht hM hB hsq,
    toFinsetFinsupp_val_ofEq_cast ht, toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun σ hσ ↦ Set.Subsingleton.strictMonoOn _ ?_)]
  · rw [LinearEquiv.coe_ofEq_apply, hsupp, Finsupp.mapDomain_single, Finset.image_singleton,
      Finsupp.single_eq_same]
    simp only [g, SimplicialMap.coe_mk]
  · rw [hv, mem_simplex] at hσ
    exact (Finset.coe_singleton v ▸ Set.subsingleton_singleton).anti (Finset.coe_subset.mpr hσ.2)

end DimZero

end Iso

/-! ### Transport along the isomorphisms of faces -/

/-- The transport of orientation modules along the isomorphism `X.faceTopIso` from the face of
`X` at `⊤` to `X` is, at each stratum `t` of the face, the isomorphism
`PLCell.faceOrientationEquiv` of the orientation module of `t` in the face with that of `t.val`
in `X`. -/
theorem orientationEquiv_faceTopIso (X : PLCell.{u}) (t : (X.face ⊤).Idx) :
    X.faceTopIso.orientationEquiv (X.faceTopIso_idxIso_apply t) = X.faceOrientationEquiv ⊤ t := by
  refine LinearEquiv.ext fun z ↦ Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  rw [toFinsetFinsupp_faceOrientationEquiv,
    Iso.toFinsetFinsupp_orientationEquiv_apply _ X.realizes_faceTopIso
      (fun _ _ ↦ strictMono_faceVertexEmb.strictMonoOn _)]

/-- The transport of orientation modules along the isomorphism `X.faceFaceIso s t` from the face
at `t` of the face of `X` at `s` to the face of `X` at `t.val`, at a stratum `u`, followed by the
isomorphism `PLCell.faceOrientationEquiv` of the face of `X` at `t.val`, is the isomorphism of
the face at `t` of the face of `X` at `s`, followed by that of the face of `X` at `s`: both are
isomorphisms from the orientation module of `u` to that of `u.val.val` in `X`. The image of `u`
under `X.faceFaceIso s t` is written as the stratum `u.val.val` of the face of `X` at `t.val`
(`PLCell.faceFaceIso_idxIso_apply_coe`), so that both sides have the same type. -/
theorem orientationEquiv_faceFaceIso_trans_faceOrientationEquiv (X : PLCell.{u}) (s : X.Idx)
    (t : (X.face s).Idx) (u : ((X.face s).face t).Idx) :
    ((X.faceFaceIso s t).orientationEquiv
          (t := ⟨u.val.val, Subtype.coe_le_coe.mpr u.property⟩)
          (Subtype.ext (X.faceFaceIso_idxIso_apply_coe s t u))).trans
        (X.faceOrientationEquiv t.val _) =
      ((X.face s).faceOrientationEquiv t u).trans (X.faceOrientationEquiv s u.val) := by
  refine LinearEquiv.ext fun z ↦ Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective ?_)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    toFinsetFinsupp_faceOrientationEquiv_faceOrientationEquiv_eq_mapDomain_faceFaceVertexEmb]
  exact (toFinsetFinsupp_faceOrientationEquiv _).trans <| congrArg (Finsupp.mapDomain _) <|
    Iso.toFinsetFinsupp_orientationEquiv_apply _ (realizes_faceFaceIso X s t)
      (fun _ _ ↦ (strictMono_faceFaceVertexEmb X s t).strictMonoOn _) _ z

/-! ### Transport along the faces of products -/

section FaceProd

open TensorProduct

variable (X Y : PLCell.{u}) (s : X.Idx) (t : Y.Idx)

/-- **Product orientations and the faces of products**, on pure tensors. Let `a` and `b` be
strata of the faces of `X` at `s` and of `Y` at `t`; the stratum `(a.val, b.val)` of the face of
`X.prod Y` at `(s, t)` is the one that `PLCell.faceProdIso X Y s t` maps to `(a, b)`. The product
`z ⊗ w` of orientations of `a` and `b` (`PLCell.orientationProd`), transported back along
`faceProdIso` to that stratum and read in `X.prod Y` by `PLCell.faceOrientationEquiv`, is the
product of `z` and `w` read in `X` and in `Y`. On functions on finite sets of vertices, the
transport back, read in `X.prod Y`, moves vertex sets along the inclusion of the vertices of
`(X.face s).prod (Y.face t)` into those of `X.prod Y` (by
`PLCell.Iso.toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply`), and the signed
staircase product commutes with the inclusions of vertices
(`SymplecticGeometry.staircaseProd_mapDomain_map`). -/
theorem faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul
    (a : (X.face s).Idx) (b : (Y.face t).Idx)
    (z : (X.face s).orientation a) (w : (Y.face t).orientation b) :
    (X.prod Y).faceOrientationEquiv ((s, t) : (X.prod Y).Idx) _
        (((faceProdIso X Y s t).orientationEquiv (faceProdIso_idxIso_apply_mk a b)).symm
          ((X.face s).orientationProd (Y.face t) a b (z ⊗ₜ w))) =
      X.orientationProd Y a.val b.val
        (X.faceOrientationEquiv s a z ⊗ₜ Y.faceOrientationEquiv t b w) := by
  -- The rewrites are done in the hypotheses: the goal mentions `a.val` with `a` in the indices of
  -- the face, a subtype only after unfolding `PLCell.face`, which `rw` does not do.
  have hz := toFinsetFinsupp_faceOrientationEquiv (X := X) (s := s) (t := a) z
  have hw := toFinsetFinsupp_faceOrientationEquiv (X := Y) (s := t) (t := b) w
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective
    ((Iso.toFinsetFinsupp_faceOrientationEquiv_orientationEquiv_symm_apply (faceProdIso X Y s t)
      (realizes_faceProdIso X Y s t) (strictMono_faceProdVertexEmb X Y s t)
      (faceProdVertexEmb_trans_faceVertexEmb X Y s t) _ _).trans (Eq.trans ?_
        (toFinsetFinsupp_orientationProd_tmul _ _).symm)))
  rw [toFinsetFinsupp_orientationProd_tmul, hz, hw]
  -- After a rewrite by this lemma, the two sides agree only up to unfolding in implicit
  -- arguments, which the closing `rfl` of `rw` does not do; `exact` does.
  exact (staircaseProd_mapDomain_map strictMono_faceVertexEmb strictMono_faceVertexEmb _ _).symm

/-- **Product orientations and the faces of products.** For strata `a` and `b` of the faces of
`X` at `s` and of `Y` at `t`, the product isomorphism `PLCell.orientationProd` of the faces at
`(a, b)`, followed by the inverse of the transport along `PLCell.faceProdIso X Y s t` to the
stratum `(a.val, b.val)` of the face of `X.prod Y` at `(s, t)` and by the isomorphism
`PLCell.faceOrientationEquiv` of that face, is the tensor product of the isomorphisms
`PLCell.faceOrientationEquiv` of the faces of `X` and of `Y`, followed by the product
isomorphism of `X` and `Y` at `(a.val, b.val)`. -/
theorem orientationProd_trans_faceProdIso_orientationEquiv_symm_trans_faceOrientationEquiv
    (a : (X.face s).Idx) (b : (Y.face t).Idx) :
    ((X.face s).orientationProd (Y.face t) a b).trans
        (((faceProdIso X Y s t).orientationEquiv
            (faceProdIso_idxIso_apply_mk a b)).symm.trans
          ((X.prod Y).faceOrientationEquiv ((s, t) : (X.prod Y).Idx) _)) =
      (TensorProduct.congr (X.faceOrientationEquiv s a) (Y.faceOrientationEquiv t b)).trans
        (X.orientationProd Y a.val b.val) :=
  LinearEquiv.toLinearMap_injective <| TensorProduct.ext' fun z w ↦
    faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul X Y s t a b z w

/-- **Product orientations along the faces of products, then an isomorphism.** Let
`g : (X.face s).prod (Y.face t) ⟶ Z` be an isomorphism of cells that maps the greatest stratum to
`r`. The product `z ⊗ w` of orientations of `s` in `X` and of `t` in `Y`
(`PLCell.orientationProd`), read on the greatest stratum of the face of `X.prod Y` at `(s, t)`
and transported along `PLCell.faceProdIso X Y s t ≫ g`, is the transport along `g` of the
product of `z` and `w` read on the greatest strata of the faces of `X` at `s` and of `Y` at `t`.
This is the first step in computing the transport of product orientations along an
identification of a face of a product, such as `MFSet.faceIso` of a product of MF-sets. -/
theorem orientationEquiv_faceProdIso_comp_faceOrientationEquiv_symm_orientationProd_tmul
    {Z : PLCell.{u}} (g : (X.face s).prod (Y.face t) ⟶ Z) {r : Z.Idx} (hg : g.idxIso ⊤ = r)
    (h : Iso.idxIso (faceProdIso X Y s t ≫ g) ⊤ = r) (z : X.orientation s)
    (w : Y.orientation t) :
    Iso.orientationEquiv (faceProdIso X Y s t ≫ g) h
        (((X.prod Y).faceOrientationEquiv ((s, t) : (X.prod Y).Idx) ⊤).symm
          (X.orientationProd Y s t (z ⊗ₜ w))) =
      g.orientationEquiv hg ((X.face s).orientationProd (Y.face t) ⊤ ⊤
        ((X.faceOrientationEquiv s ⊤).symm z ⊗ₜ (Y.faceOrientationEquiv t ⊤).symm w)) := by
  set z' := (X.faceOrientationEquiv s ⊤).symm z
  set w' := (Y.faceOrientationEquiv t ⊤).symm w
  -- The product orientation of `z'` and `w'`, read on the face of the product cell.
  have h' : (X.prod Y).faceOrientationEquiv ((s, t) : (X.prod Y).Idx) ⊤
        (((faceProdIso X Y s t).orientationEquiv (OrderIso.map_top _)).symm
          ((X.face s).orientationProd (Y.face t) ⊤ ⊤ (z' ⊗ₜ w'))) =
        X.orientationProd Y s t (z ⊗ₜ w) := by
    refine (faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul
      X Y s t ⊤ ⊤ z' w').trans ?_
    exact congrArg₂ (fun a b ↦ X.orientationProd Y s t (a ⊗ₜ b))
      (LinearEquiv.apply_symm_apply _ z) (LinearEquiv.apply_symm_apply _ w)
  rw [(LinearEquiv.symm_apply_eq _).mpr h'.symm,
    Iso.orientationEquiv_comp _ _ (OrderIso.map_top _) hg, LinearEquiv.trans_apply]
  -- `rw [LinearEquiv.apply_symm_apply]` fails here: the inverse is applied to a product
  -- orientation, which lies in the orientation module of `(⊤, ⊤)` rather than `⊤`. Both agree
  -- only by definition (`PLCell.prod_top`), so `rw` sees an ill-typed goal, and `congrArg`
  -- cancels the pair instead.
  exact congrArg (g.orientationEquiv hg) (LinearEquiv.apply_symm_apply _ _)

end FaceProd

/-! ### Transport and incidence -/

namespace Iso

/-- The map of triples `X.lowerStrataTriple t s ⟶ Y.lowerStrataTriple t' s'` induced by an
isomorphism of cells `e` with `e.idxIso t = t'` and `e.idxIso s = s'`: on each of the three
subsets of the triple, the homeomorphism of `e`, restricted. -/
def lowerStrataTripleHom (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx} (ht : e.idxIso t = t')
    (hs : e.idxIso s = s') : X.lowerStrataTriple t s ⟶ Y.lowerStrataTriple t' s' :=
  TopTriple.homMk
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff,
        stratum_apply, ← hs, ← ht, OrderIso.lt_iff_lt, EmbeddingLike.apply_eq_iff_eq]
        using x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_preimage, Set.mem_Iio, stratum_apply, ← hs,
        OrderIso.lt_iff_lt]
        using x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_preimage, Set.mem_Iic, stratum_apply, ← hs,
        OrderIso.le_iff_le]
        using x.property⟩, by fun_prop⟩)

/-- On the middle subsets, `PLCell.Iso.lowerStrataTripleHom` is the homeomorphism of `e`. -/
@[simp]
theorem coe_homSnd_lowerStrataTripleHom_apply (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (x : (X.lowerStrataTriple t s).snd) :
    (TopTriple.homSnd (e.lowerStrataTripleHom ht hs) x).val = e x.val :=
  (rfl)

/-- On the closed strata, `PLCell.Iso.lowerStrataTripleHom` is the homeomorphism of `e`. -/
@[simp]
theorem coe_homFst_lowerStrataTripleHom_apply (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (x : (X.lowerStrataTriple t s).fst) :
    (TopTriple.homFst (e.lowerStrataTripleHom ht hs) x).val = e x.val :=
  (rfl)

/-- On outer pairs, `PLCell.Iso.lowerStrataTripleHom` is the map of pairs
`PLCell.Iso.closedStratumPairHom` of the closed strata of `s` and `s'`. -/
theorem outerPair_map_lowerStrataTripleHom (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') :
    TopTriple.outerPair.map (e.lowerStrataTripleHom ht hs) = e.closedStratumPairHom hs :=
  TopPair.ofInclusion_hom_ext fun x ↦ by
    rw [TopTriple.outerPair_map_fst]
    exact (coe_homFst_lowerStrataTripleHom_apply e ht hs x).trans
      (closedStratumPairHom_fst_apply e hs x).symm

/-- The map of pairs that `PLCell.Iso.lowerStrataTripleHom` induces on inner pairs commutes with
the inclusions `PLCell.closedStratumPairToLowerStrataPair` of the pairs of the closed strata of
`t` and `t'`. -/
theorem closedStratumPairToLowerStrataPair_comp_innerPair_map (e : X ⟶ Y) {t s : X.Idx}
    {t' s' : Y.Idx} (ht : e.idxIso t = t') (hs : e.idxIso s = s') (hts : t < s)
    (hts' : t' < s') :
    X.closedStratumPairToLowerStrataPair hts ≫
        TopTriple.innerPair.map (e.lowerStrataTripleHom ht hs) =
      e.closedStratumPairHom ht ≫ Y.closedStratumPairToLowerStrataPair hts' :=
  TopPair.ofInclusion_hom_ext fun x ↦ by
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
      TopTriple.innerPair_map_fst, coe_homSnd_lowerStrataTripleHom_apply,
      coe_closedStratumPairToLowerStrataPair_fst_apply,
      coe_closedStratumPairToLowerStrataPair_fst_apply, closedStratumPairHom_fst_apply]

/-- **Transport of orientation modules commutes with incidence.** Let `e : X ⟶ Y` be an
isomorphism of cells, `t < s` strata of `X` with `X.dim s = X.dim t + 1`, and `t' = e.idxIso t`,
`s' = e.idxIso s`, so that `t' < s'` and `Y.dim s' = Y.dim t' + 1`. Then transporting the
incidence of `z : X.orientation s` along `e` gives the incidence of the transport of `z`. -/
theorem orientationEquiv_incidence (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    (hts' : t' < s') (hdim' : Y.dim s' = Y.dim t' + 1) (z : X.orientation s) :
    e.orientationEquiv ht (X.incidence hts hdim z) =
      Y.incidence hts' hdim' (e.orientationEquiv hs z) := by
  have hsd : X.dim s = Y.dim s' := by rw [← hs, dim_idxIso]
  have htd : X.dim t = Y.dim t' := by rw [← ht, dim_idxIso]
  -- Compare both sides in `H_{Y.dim t'}(Y.lowerStrataPair t' s')`, where the right side is the
  -- connecting morphism of the triple of `Y`.
  apply (Y.orientationEquivSingularHomology t').injective
  apply injective_singularHomologyMap_closedStratumPairToLowerStrataPair (ULift.{u} ℤ) hts' hdim'
  rw [← lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology hts' hdim',
    orientationEquivSingularHomology_orientationEquiv e ht htd rfl,
    orientationEquivSingularHomology_orientationEquiv e hs hsd rfl,
    TopPair.singularHomologyCongrDegreeIso_refl, TopPair.singularHomologyCongrDegreeIso_refl,
    Iso.refl_inv, Iso.refl_inv, ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply,
    LinearMap.id_apply]
  -- The degrees of `X` and of `Y` agree only propositionally: move the changes of degree of both
  -- sides past the maps of pairs and the connecting morphism, then move the connecting morphism of
  -- `X` to that of `Y` by naturality along `e.lowerStrataTripleHom`.
  rw [← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
    ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply,
    ← TopPair.singularHomologyMap_comp_singularHomologyCongrDegreeIso_hom_apply]
  -- The pairs of `Y.lowerStrataTriple t' s'` are `Y.closedStratumPair s'` and
  -- `Y.lowerStrataPair t' s'` only up to unfolding, so `rw` does not find the changes of degree
  -- of the connecting morphism: `Eq.trans` and `congrArg` match them up to definitional equality.
  refine Eq.trans (congrArg _ ?_)
    (TopTriple.singularHomologyδ_comp_singularHomologyCongrDegreeIso_hom_apply
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (Y.lowerStrataTriple t' s') hdim.symm
      hdim'.symm hsd htd ((TopPair.singularHomologyMap (e.closedStratumPairHom hs)
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s)).hom
        (X.orientationEquivSingularHomology s z)))
  have hnat := TopTriple.singularHomologyδ_naturality (e.lowerStrataTripleHom ht hs)
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (X.dim t) hdim.symm
  rw [outerPair_map_lowerStrataTripleHom] at hnat
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← TopPair.singularHomologyMap_comp,
    ← closedStratumPairToLowerStrataPair_comp_innerPair_map e ht hs hts hts',
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    ← lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology hts hdim z,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hnat, ModuleCat.hom_comp,
    LinearMap.comp_apply]

/-- **Transport of orientation modules commutes with incidence**, as an equality of linear
isomorphisms `X.orientation s ≃ₗ[ℤ] Y.orientation t'`: the incidence map of `X` from `s` to `t`
followed by the transport along `e` is the transport along `e` followed by the incidence map of
`Y` from `s' = e.idxIso s` to `t' = e.idxIso t`. -/
theorem incidence_trans_orientationEquiv (e : X ⟶ Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    (hts' : t' < s') (hdim' : Y.dim s' = Y.dim t' + 1) :
    (X.incidence hts hdim).trans (e.orientationEquiv ht) =
      (e.orientationEquiv hs).trans (Y.incidence hts' hdim') :=
  LinearEquiv.ext (orientationEquiv_incidence e ht hs hts hdim hts' hdim')

end Iso

end PLCell

end SymplecticGeometry

end

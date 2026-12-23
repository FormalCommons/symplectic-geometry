/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FaceOrientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoStratumDim
public import SymplecticGeometry.AlgebraicTopology.ChainModel.SingularIncidence
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffinePairHomology

/-!
# Transport of orientation modules along isomorphisms of cells

An isomorphism of cells `e : X.Iso Y` (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear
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
compatibility with `Iso.refl`, `Iso.trans` and `Iso.symm` holds without casts, although
`(Iso.refl X).idxIso s` and `(e.trans f).idxIso s` are `s` and `f.idxIso (e.idxIso s)` only after
unfolding.

The section on maps of vertices treats an isomorphism of cells that a map of vertices
`φ : X.triangulation.ι ↪ Y.triangulation.ι` realizes through the triangulations: the barycentric
coordinates of `e x` are those of `x` pushed forward along `φ`. Then `φ` is a simplicial map
(`SymplecticGeometry.PLCell.Iso.vertexSimplicialMap`) that maps the subcomplex of each stratum
`s`, and its boundary subcomplex, into those of `e.idxIso s`, and the transport along `e` is the
map of relative top cycles of `φ`. The proof compares the two sides in singular homology: under
the identifications `SymplecticGeometry.PLCell.realizationPolyhedronPairIso` of the pairs of
closed strata with pairs of polyhedra, the map of pairs of `e` is the map of pairs of polyhedra of
`φ`. On the singular classes of relative top cycles, the map of pairs of polyhedra of `φ` acts as
the map of relative top cycles of `φ`
(`relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap` in the namespace
`PreAbstractSimplicialComplex`). Since the dimensions of `s` and of `e.idxIso s` agree only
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
`Y`.

## Main definitions

* `SymplecticGeometry.PLCell.Iso.orientationEquiv`: the transport of the orientation module of a
  stratum along an isomorphism of cells.
* `SymplecticGeometry.PLCell.Iso.vertexSimplicialMap`: a map of vertices that realizes an
  isomorphism of cells, as a simplicial map of the triangulating complexes.
* `SymplecticGeometry.PLCell.Iso.lowerStrataTripleHom`: the map of triples of strata induced by an
  isomorphism of cells.

## Main results

* `SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`: under the
  identifications with singular homology, in any degree equal to the dimensions of the strata,
  the transport is the map of singular homology induced by the isomorphism of pairs.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_refl`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_trans`,
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_symm`: the transport along the identity is the
  identity, along a composite it is the composite, and along the inverse it is the inverse.
* `SymplecticGeometry.PLCell.Iso.map_mem_subcomplex_iff`,
  `SymplecticGeometry.PLCell.Iso.map_mem_pseudomanifoldBoundary_iff`: a map of vertices that
  realizes `e` maps a finite set of vertices into the subcomplex of `e.idxIso s`, respectively its
  boundary subcomplex, exactly when the set lies in the subcomplex of `s`, respectively its
  boundary subcomplex.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_apply_eq_relativeTopCyclesMap`: the transport
  along `e` is the map of relative top cycles of a map of vertices that realizes `e`.
* `SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`: if moreover the map of
  vertices is strictly increasing on each face of the subcomplex of the stratum, the transport
  along `e` is
  `Finsupp.mapDomain (Finset.map φ)` on functions on finite sets of vertices.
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
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_incidence`,
  `SymplecticGeometry.PLCell.Iso.incidence_trans_orientationEquiv`: the transport along `e`
  commutes with the incidence maps of `X` and of `Y`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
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

/-- If the subcomplex of a stratum `s` of a cell is a single vertex, the closed stratum of `s` is a
point. -/
theorem eq_of_stratum_le_of_subcomplex_eq_simplex {s : X.Idx} {v : X.triangulation.ι}
    (hv : X.subcomplex s = PreAbstractSimplicialComplex.simplex {v}) {x y : X}
    (hx : X.stratum x ≤ s) (hy : X.stratum y ≤ s) : x = y := by
  have key {x : X} (hx : X.stratum x ≤ s) :
      X.triangulation.e.symm x = AbstractSimplicialComplex.vertex _ v := by
    rw [X.stratum_le_iff_support_mem, hv, PreAbstractSimplicialComplex.mem_simplex] at hx
    exact AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq _ _
      ((Finset.Nonempty.subset_singleton_iff hx.1).mp hx.2)
  exact X.triangulation.e.symm.injective ((key hx).trans (key hy).symm)

namespace Iso

/-- The **transport of orientation modules** along an isomorphism of cells `e` with
`e.idxIso s = t`: the `ℤ`-linear isomorphism from `X.orientation s` to `Y.orientation t` that,
under the identifications of both with relative singular homology
(`PLCell.orientationEquivSingularHomology`), is the map induced by the isomorphism of pairs
`PLCell.Iso.closedStratumPairIso`, in the common dimension of the two strata. -/
def orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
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
theorem orientationEquiv_def (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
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
theorem orientationEquivSingularHomology_orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx}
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
theorem orientationEquiv_refl (s : X.Idx) (h : (Iso.refl X).idxIso s = s) :
    (Iso.refl X).orientationEquiv h = LinearEquiv.refl ℤ (X.orientation s) := by
  refine LinearEquiv.ext fun z ↦ ?_
  apply (X.orientationEquivSingularHomology s).injective
  rw [orientationEquivSingularHomology_orientationEquiv _ h rfl rfl]
  simp

/-- The transport of orientation modules along a composite of isomorphisms of cells is the
composite of the transports. -/
theorem orientationEquiv_trans (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx} {r : Z.Idx}
    (h : e.idxIso s = t) (h' : f.idxIso t = r) (h'' : (e.trans f).idxIso s = r) :
    (e.trans f).orientationEquiv h'' = (e.orientationEquiv h).trans (f.orientationEquiv h') := by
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
composite `e.trans f`. This is the form of `orientationEquiv_trans` that `simp` uses. -/
@[simp]
theorem orientationEquiv_trans_apply (e : X.Iso Y) (f : Y.Iso Z) {s : X.Idx} {t : Y.Idx}
    {r : Z.Idx} (h : e.idxIso s = t) (h' : f.idxIso t = r) (z : X.orientation s) :
    f.orientationEquiv h' (e.orientationEquiv h z) =
      (e.trans f).orientationEquiv (by rw [trans_idxIso, OrderIso.trans_apply, h, h']) z := by
  rw [orientationEquiv_trans e f h h', LinearEquiv.trans_apply]

/-- The transport of orientation modules along the inverse of an isomorphism of cells is the
inverse of the transport. -/
theorem orientationEquiv_symm (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t)
    (h' : e.symm.idxIso t = s) :
    e.symm.orientationEquiv h' = (e.orientationEquiv h).symm := by
  have hrefl : ∀ (g : Y.Iso Y), g = Iso.refl Y → ∀ hg : g.idxIso t = t,
      g.orientationEquiv hg = LinearEquiv.refl ℤ (Y.orientation t) := by
    rintro _ rfl hg
    exact orientationEquiv_refl t hg
  refine LinearEquiv.ext fun z ↦ ?_
  apply (e.orientationEquiv h).injective
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.trans_apply,
    ← orientationEquiv_trans e.symm e h' h (by rw [trans_idxIso, OrderIso.trans_apply, h', h]),
    hrefl _ (symm_trans_self e), LinearEquiv.refl_apply]

/-- The inverse of the transport along `e` is the transport along `e.symm`. This is the form of
`orientationEquiv_symm` that `simp` uses. -/
@[simp]
theorem symm_orientationEquiv (e : X.Iso Y) {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (e.orientationEquiv h).symm =
      e.symm.orientationEquiv (by rw [symm_idxIso, OrderIso.symm_apply_eq, h]) :=
  (orientationEquiv_symm e h _).symm

section VertexMap

open PreAbstractSimplicialComplex AbstractSimplicialComplex

variable (e : X.Iso Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : ∀ x, (Y.triangulation.e.symm (e x)).val =
    Finsupp.mapDomain φ (X.triangulation.e.symm x).val)

include hφ

/-- If a map of vertices `φ` realizes `e`, the barycentric support of `e x` is the image under
`φ` of the barycentric support of `x`. -/
theorem support_e_symm_apply_eq_map (x : X) :
    (Y.triangulation.e.symm (e x)).val.support =
      (X.triangulation.e.symm x).val.support.map φ := by
  rw [hφ, Finsupp.mapDomain_support_of_injective φ.injective, Finset.map_eq_image]

/-- If a map of vertices `φ` realizes `e`, a finite set of vertices `σ` of `X` is a face of the
triangulating complex of `X` when its image `σ.map φ` is a face of that of `Y`. -/
theorem mem_of_map_mem {σ : Finset X.triangulation.ι}
    (hσ : σ.map φ ∈ Y.triangulation.K.toPreAbstractSimplicialComplex) :
    σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex := by
  obtain ⟨y, hy, -⟩ := Y.exists_support_eq hσ
  have hmap := support_e_symm_apply_eq_map e hφ (e.symm y)
  rw [apply_symm_apply, hy, Finset.map_inj] at hmap
  rw [hmap]
  exact support_mem _ _

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` into the
subcomplex of `t = e.idxIso s` exactly when `σ` lies in the subcomplex of `s`. -/
theorem map_mem_subcomplex_iff {σ : Finset X.triangulation.ι} {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) :
    σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
  have key (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) :
      σ.map φ ∈ Y.subcomplex t ↔ σ ∈ X.subcomplex s := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, ← support_e_symm_apply_eq_map e hφ,
      ← Y.stratum_le_iff_support_mem, ← X.stratum_le_iff_support_mem,
      stratum_apply, ← h, OrderIso.le_iff_le]
  exact ⟨fun hm ↦ (key (mem_of_map_mem e hφ (Y.subcomplex_le t hm))).mp hm,
    fun hm ↦ (key (X.subcomplex_le s hm)).mpr hm⟩

/-- If a map of vertices `φ` realizes `e`, it maps a finite set of vertices `σ` of `X` into the
boundary subcomplex of the subcomplex of `t = e.idxIso s` exactly when `σ` lies in the boundary
subcomplex of the subcomplex of `s`. -/
theorem map_mem_pseudomanifoldBoundary_iff {σ : Finset X.triangulation.ι} {s : X.Idx}
    {t : Y.Idx} (h : e.idxIso s = t) :
    σ.map φ ∈ (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t) ↔
      σ ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
  have key (hσ : σ ∈ X.triangulation.K.toPreAbstractSimplicialComplex) :
      σ.map φ ∈ (Y.subcomplex t).pseudomanifoldBoundary (Y.dim t) ↔
        σ ∈ (X.subcomplex s).pseudomanifoldBoundary (X.dim s) := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, ← support_e_symm_apply_eq_map e hφ,
      ← AbstractSimplicialComplex.mem_realizationPolyhedron, ← Y.stratum_lt_iff,
      ← AbstractSimplicialComplex.mem_realizationPolyhedron, ← X.stratum_lt_iff,
      stratum_apply, ← h, OrderIso.lt_iff_lt]
  refine ⟨fun hm ↦ (key (mem_of_map_mem e hφ (Y.subcomplex_le t ?_))).mp hm,
    fun hm ↦ (key (X.subcomplex_le s ?_)).mpr hm⟩
  · exact (Y.subcomplex t).pseudomanifoldBoundary_le (k := _) hm
  · exact (X.subcomplex s).pseudomanifoldBoundary_le (k := _) hm

/-- A map of vertices that realizes `e`, as a simplicial map of the triangulating complexes. -/
def vertexSimplicialMap :
    SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' σ hσ := by
    obtain ⟨x, hx, -⟩ := X.exists_support_eq hσ
    rw [← hx, ← Finset.map_eq_image, ← support_e_symm_apply_eq_map e hφ]
    exact support_mem _ _

/-- The simplicial map `vertexSimplicialMap e hφ` acts on vertices as `φ`. -/
@[simp]
theorem coe_vertexSimplicialMap : ⇑(vertexSimplicialMap e hφ) = φ :=
  (rfl)

/-- The simplicial map of a map of vertices that realizes `e` maps the subcomplex of `s` into the
subcomplex of `t = e.idxIso s`. -/
theorem map_subcomplex_le_subcomplex {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) :
    (X.subcomplex s).map (vertexSimplicialMap e hφ) ≤ Y.subcomplex t := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [coe_vertexSimplicialMap, ← Finset.map_eq_image]
  exact (map_mem_subcomplex_iff e hφ h).mpr hσ

/-- The simplicial map of a map of vertices that realizes `e` maps the boundary subcomplex of the
subcomplex of `s` into that of `t = e.idxIso s`, both taken in a degree `n` equal to the
dimensions of the strata. -/
theorem map_pseudomanifoldBoundary_le_pseudomanifoldBoundary {s : X.Idx} {t : Y.Idx}
    (h : e.idxIso s = t) {n : ℕ} (hs : X.dim s = n) (ht : Y.dim t = n) :
    ((X.subcomplex s).pseudomanifoldBoundary n).map (vertexSimplicialMap e hφ) ≤
      (Y.subcomplex t).pseudomanifoldBoundary n := by
  rintro _ ⟨σ, hσ, rfl⟩
  dsimp only
  rw [coe_vertexSimplicialMap, ← Finset.map_eq_image]
  have hiff := map_mem_pseudomanifoldBoundary_iff e hφ (σ := σ) h
  rw [hs, ht] at hiff
  exact hiff.mpr hσ

omit hφ in
/-- The pair of polyhedra of the subcomplex of `t` and of its boundary subcomplex in a degree
`n = Y.dim t` is the pair of the closed stratum of `t` and of the lower closed strata. -/
private def polyhedronPairIsoOfDimEq (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n) :
    Y.triangulation.K.realizationPolyhedronPair
        ((Y.subcomplex t).pseudomanifoldBoundary_le (k := n)) ≅
      Y.closedStratumPair t :=
  polyhedronPairIso _ _ (Y.preimage_Iic t) (ht ▸ Y.preimage_Iio t)

/-- Under the identifications of the pairs of closed strata with pairs of polyhedra, the map of
pairs of `e` is the map of pairs of polyhedra of the simplicial map given by `φ`. -/
private theorem realizationPolyhedronPairIso_hom_comp_closedStratumPairHom {s : X.Idx}
    {t : Y.Idx} (h : e.idxIso s = t) (ht : Y.dim t = X.dim s) :
    (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ (map_subcomplex_le_subcomplex e hφ h)
          (map_pseudomanifoldBoundary_le_pseudomanifoldBoundary e hφ h rfl ht) ≫
        (polyhedronPairIsoOfDimEq t ht).hom := by
  refine closedStratumPair_hom_ext Y fun x ↦ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    closedStratumPairHom_fst_apply, realizationPolyhedronPairIso_hom_fst_apply,
    polyhedronPairIsoOfDimEq, polyhedronPairIso_hom_fst_apply,
    coe_realizationPolyhedronPairMap_fst_apply, hφ, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply, SimplicialMap.realizationMap_val, coe_vertexSimplicialMap]

omit hφ in
/-- The identification of the orientation module of `t` with singular homology, read in a degree
`n = Y.dim t`, on a relative top cycle of degree `n` moved to degree `Y.dim t`. -/
private theorem orientationEquivSingularHomology_cast (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n)
    (w : (Y.subcomplex t).relativeTopCycles ℤ n) :
    ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).hom.hom
      (Y.orientationEquivSingularHomology t
        (LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht]) w))) =
      (TopPair.singularHomologyMap (polyhedronPairIsoOfDimEq t ht).hom
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
        ((relativeOrderedSimplicialHomologyIsoSingularHomology Y.triangulation.K (ULift.{u} ℤ)
            ((Y.subcomplex t).pseudomanifoldBoundary_le (k := n)) n).hom.hom
          (relativeTopCyclesEquivHomology (Y.subcomplex_le t)
            (fun _ hσ ↦ ht ▸ (Y.isPseudomanifold t).isPure.card_le hσ)
            ((Y.subcomplex t).relativeTopCyclesAddEquiv ULift.ringEquiv.symm n w))) := by
  subst ht
  have hP : polyhedronPairIsoOfDimEq t rfl = Y.realizationPolyhedronPairIso t := by
    refine CategoryTheory.Iso.ext (TopPair.hom_ext_of_fst _ ?_)
    ext x
    apply Subtype.ext
    rw [polyhedronPairIsoOfDimEq, polyhedronPairIso_hom_fst_apply,
      realizationPolyhedronPairIso_hom_fst_apply]
  rw [TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl, ModuleCat.hom_id,
    LinearMap.id_apply, orientationEquivSingularHomology_apply, cast_eq, hP]
  -- The two `LinearEquiv.ofEq` between `Y.orientation t` and its defining module cancel.
  rfl

omit hφ in
/-- Moving a relative top cycle of `t` from a degree `n = Y.dim t` to degree `Y.dim t` keeps its
function on finite sets of vertices. -/
private theorem toFinsetFinsupp_cast (t : Y.Idx) {n : ℕ} (ht : Y.dim t = n)
    (w : (Y.subcomplex t).relativeTopCycles ℤ n) :
    OrderedSimplicialChain.toFinsetFinsupp ℤ (Y.dim t)
        (LinearEquiv.ofEq _ _ (orientation_def t).symm
          (cast (by rw [ht]) w) : Y.orientation t).val =
      OrderedSimplicialChain.toFinsetFinsupp ℤ n w.val := by
  subst ht
  rfl

omit hφ in
/-- The transport of orientation modules along `e`, for `e.idxIso s = t`, is the map of relative
top cycles of any simplicial map `g` of the triangulating complexes that maps the subcomplex of
`s`, and its boundary subcomplex, into those of `t`, and whose map of pairs of polyhedra is the
map of pairs of closed strata of `e` under the identifications of these pairs. -/
private theorem orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp
    (g : SimplicialMap X.triangulation.K.toPreAbstractSimplicialComplex
      Y.triangulation.K.toPreAbstractSimplicialComplex)
    {s : X.Idx} {t : Y.Idx} (h : e.idxIso s = t) (ht : Y.dim t = X.dim s)
    (hM : (X.subcomplex s).map g ≤ Y.subcomplex t)
    (hB : ((X.subcomplex s).pseudomanifoldBoundary (X.dim s)).map g ≤
      (Y.subcomplex t).pseudomanifoldBoundary (X.dim s))
    (hsq : (X.realizationPolyhedronPairIso s).hom ≫ e.closedStratumPairHom h =
      realizationPolyhedronPairMap _ _ _ hM hB ≫ (polyhedronPairIsoOfDimEq t ht).hom)
    (z : X.orientation s) :
    e.orientationEquiv h z =
      LinearEquiv.ofEq _ _ (orientation_def t).symm (cast (by rw [ht])
        (relativeTopCyclesMap ℤ hM hB (LinearEquiv.ofEq _ _ (orientation_def s) z))) := by
  have hk : ∀ σ ∈ X.subcomplex s, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ (X.isPseudomanifold s).isPure.card_le hσ
  have hk' : ∀ σ ∈ Y.subcomplex t, σ.card ≤ X.dim s + 1 :=
    fun _ hσ ↦ ht ▸ (Y.isPseudomanifold t).isPure.card_le hσ
  set z₀ := LinearEquiv.ofEq _ _ (orientation_def s) z
  -- Compare both sides in singular homology of the pair of closed strata of `t`, in degree
  -- `X.dim s`.
  apply (Y.orientationEquivSingularHomology t).injective
  apply (ModuleCat.mono_iff_injective ((Y.closedStratumPair t).singularHomologyCongrDegreeIso
    (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ht).hom).mp inferInstance
  -- The left side is the map of singular homology of `closedStratumPairHom e h`, which under the
  -- identifications with pairs of polyhedra is the map of pairs of polyhedra of `g`.
  rw [orientationEquivSingularHomology_orientationEquiv e h rfl ht z, Iso.inv_hom_id_apply,
    orientationEquivSingularHomology_cast t ht, TopPair.singularHomologyCongrDegreeIso_hom,
    eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply, orientationEquivSingularHomology_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopPair.singularHomologyMap_comp, hsq,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  refine congrArg (ModuleCat.Hom.hom _) ?_
  exact (relativeOrderedSimplicialHomologyIsoSingularHomology_hom_relativeTopCyclesMap
    (X.subcomplex_le s) (Y.subcomplex_le t) hk hk' _ _ _ z₀).symm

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
  rw [orientationEquiv_apply_eq_relativeTopCyclesMap e hφ h ht, toFinsetFinsupp_cast t ht]
  refine (toFinsetFinsupp_relativeTopCyclesMap_apply hmono _ _ _).trans ?_
  rw [funext fun σ ↦ (Finset.map_eq_image φ σ).symm,
    LinearEquiv.coe_ofEq_apply]

end VertexMap

/-! ### Strata of dimension zero -/

section DimZero

open PreAbstractSimplicialComplex AbstractSimplicialComplex

/-- **Transport of orientation modules at a stratum of dimension zero.** Let `e.idxIso s = t`,
where the subcomplex of `s` is the single vertex `v` and that of `t` the single vertex `w`, so
that both strata have dimension `0` and both closed strata are points. Then the transport of
orientation modules along `e` keeps the coefficient of the vertex: on functions on finite sets of
vertices, it sends the function of `z` to the single function at `{w}` with the coefficient of
`{v}` in `z`. -/
theorem toFinsetFinsupp_orientationEquiv_apply_of_subcomplex_eq_simplex (e : X.Iso Y)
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
      realizationPolyhedronPairMap _ _ _ hM hB ≫ (polyhedronPairIsoOfDimEq t ht).hom :=
    TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ fun _ ↦ hpt _ _)
  have hsupp : OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val =
      Finsupp.single {v} (OrderedSimplicialChain.toFinsetFinsupp ℤ (X.dim s) z.val {v}) := by
    refine Finsupp.eq_single_iff.mpr ⟨fun σ hσ ↦ ?_, rfl⟩
    have hσs := (mem_and_card_of_mem_support_toFinsetFinsupp_orientation z hσ).1
    rw [hv, mem_simplex] at hσs
    exact Finset.mem_singleton.mpr ((Finset.Nonempty.subset_singleton_iff hσs.1).mp hσs.2)
  rw [orientationEquiv_apply_eq_relativeTopCyclesMap_of_comp e g h ht hM hB hsq,
    toFinsetFinsupp_cast t ht, toFinsetFinsupp_relativeTopCyclesMap_apply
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
    Iso.toFinsetFinsupp_orientationEquiv_apply _ (φ := X.faceVertexEmb ⊤)
      (fun x ↦ by rw [coe_faceTopIso, face_e_symm_val])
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
    Iso.toFinsetFinsupp_orientationEquiv_apply _ (face_e_symm_faceFaceIso_val X s t)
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
transport moves vertex sets along `PLCell.faceProdVertexEmb`
(`PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`), and the signed staircase product commutes
with the inclusions of vertices (`SymplecticGeometry.staircaseProd_mapDomain_map`). -/
theorem faceOrientationEquiv_faceProdIso_orientationEquiv_symm_orientationProd_tmul
    (a : (X.face s).Idx) (b : (Y.face t).Idx)
    (z : (X.face s).orientation a) (w : (Y.face t).orientation b) :
    (X.prod Y).faceOrientationEquiv ((s, t) : (X.prod Y).Idx) _
        (((faceProdIso X Y s t).orientationEquiv (faceProdIso_idxIso_apply_mk a b)).symm
          ((X.face s).orientationProd (Y.face t) a b (z ⊗ₜ w))) =
      X.orientationProd Y a.val b.val
        (X.faceOrientationEquiv s a z ⊗ₜ Y.faceOrientationEquiv t b w) := by
  set y := (X.face s).orientationProd (Y.face t) a b (z ⊗ₜ w)
  have he := Iso.toFinsetFinsupp_orientationEquiv_apply _ prod_e_symm_faceProdIso_val
    (fun _ _ ↦ (strictMono_faceProdVertexEmb X Y s t).strictMonoOn _)
    (faceProdIso_idxIso_apply_mk a b)
    (((faceProdIso X Y s t).orientationEquiv (faceProdIso_idxIso_apply_mk a b)).symm y)
  rw [LinearEquiv.apply_symm_apply, toFinsetFinsupp_orientationProd_tmul] at he
  -- The rewrites are done in the hypotheses: the goal mentions `a.val` with `a` in the indices of
  -- the face, a subtype only after unfolding `PLCell.face`, which `rw` does not do.
  have hz := toFinsetFinsupp_faceOrientationEquiv (X := X) (s := s) (t := a) z
  have hw := toFinsetFinsupp_faceOrientationEquiv (X := Y) (s := t) (t := b) w
  refine Subtype.ext (OrderedSimplicialChain.toFinsetFinsupp_injective
    ((toFinsetFinsupp_faceOrientationEquiv _).trans (Eq.trans ?_
      (toFinsetFinsupp_orientationProd_tmul _ _).symm)))
  rw [hz, hw, staircaseProd_mapDomain_map strictMono_faceVertexEmb strictMono_faceVertexEmb, he,
    ← Finsupp.mapDomain_comp]
  refine congrArg (Finsupp.mapDomain · _) (funext fun σ ↦ ?_)
  rw [Function.comp_apply, Finset.map_map]
  exact congrArg (Finset.map · σ) (faceProdVertexEmb_trans_faceVertexEmb X Y s t).symm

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

end FaceProd

/-! ### Transport and incidence -/

namespace Iso

/-- The map of triples `X.lowerStrataTriple t s ⟶ Y.lowerStrataTriple t' s'` induced by an
isomorphism of cells `e` with `e.idxIso t = t'` and `e.idxIso s = s'`: on each of the three
subsets of the triple, the homeomorphism of `e`, restricted. -/
def lowerStrataTripleHom (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx} (ht : e.idxIso t = t')
    (hs : e.idxIso s = s') : X.lowerStrataTriple t s ⟶ Y.lowerStrataTriple t' s' :=
  TopTriple.homMk
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff,
        stratum_apply, ← hs, ← ht, OrderIso.lt_iff_lt, EmbeddingLike.apply_eq_iff_eq]
        using x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_preimage, Set.mem_Iio, stratum_apply, ← hs, OrderIso.lt_iff_lt]
        using x.property⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x ↦ ⟨e x.val, by
      simpa only [Set.mem_preimage, Set.mem_Iic, stratum_apply, ← hs, OrderIso.le_iff_le]
        using x.property⟩, by fun_prop⟩)

/-- On the middle subsets, `PLCell.Iso.lowerStrataTripleHom` is the homeomorphism of `e`. -/
@[simp]
theorem coe_homSnd_lowerStrataTripleHom_apply (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (x : (X.lowerStrataTriple t s).snd) :
    (TopTriple.homSnd (e.lowerStrataTripleHom ht hs) x).val = e x.val :=
  (rfl)

/-- On the closed strata, `PLCell.Iso.lowerStrataTripleHom` is the homeomorphism of `e`. -/
@[simp]
theorem coe_homFst_lowerStrataTripleHom_apply (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (x : (X.lowerStrataTriple t s).fst) :
    (TopTriple.homFst (e.lowerStrataTripleHom ht hs) x).val = e x.val :=
  (rfl)

/-- On outer pairs, `PLCell.Iso.lowerStrataTripleHom` is the map of pairs
`PLCell.Iso.closedStratumPairHom` of the closed strata of `s` and `s'`. -/
theorem outerPair_map_lowerStrataTripleHom (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') :
    TopTriple.outerPair.map (e.lowerStrataTripleHom ht hs) = e.closedStratumPairHom hs :=
  TopPair.hom_ext_of_fst _ <| by
    ext x
    rw [TopTriple.outerPair_map_fst]
    exact Subtype.ext ((coe_homFst_lowerStrataTripleHom_apply e ht hs x).trans
      (closedStratumPairHom_fst_apply e hs x).symm)

/-- The map of pairs that `PLCell.Iso.lowerStrataTripleHom` induces on inner pairs commutes with
the inclusions `PLCell.closedStratumPairToLowerStrataPair` of the pairs of the closed strata of
`t` and `t'`. -/
theorem closedStratumPairToLowerStrataPair_comp_innerPair_map (e : X.Iso Y) {t s : X.Idx}
    {t' s' : Y.Idx} (ht : e.idxIso t = t') (hs : e.idxIso s = s') (hts : t < s)
    (hts' : t' < s') :
    X.closedStratumPairToLowerStrataPair hts ≫
        TopTriple.innerPair.map (e.lowerStrataTripleHom ht hs) =
      e.closedStratumPairHom ht ≫ Y.closedStratumPairToLowerStrataPair hts' :=
  TopPair.hom_ext_of_fst _ <| by
    ext x
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
      TopTriple.innerPair_map_fst, coe_homSnd_lowerStrataTripleHom_apply,
      coe_closedStratumPairToLowerStrataPair_fst_apply,
      coe_closedStratumPairToLowerStrataPair_fst_apply, closedStratumPairHom_fst_apply]

/-- **Transport of orientation modules commutes with incidence.** Let `e : X.Iso Y` be an
isomorphism of cells, `t < s` strata of `X` with `X.dim s = X.dim t + 1`, and `t' = e.idxIso t`,
`s' = e.idxIso s`, so that `t' < s'` and `Y.dim s' = Y.dim t' + 1`. Then transporting the
incidence of `z : X.orientation s` along `e` gives the incidence of the transport of `z`. -/
theorem orientationEquiv_incidence (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx}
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
    TopPair.singularHomologyCongrDegreeIso_inv, TopPair.singularHomologyCongrDegreeIso_inv,
    eqToHom_refl, eqToHom_refl, ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply,
    LinearMap.id_apply]
  -- The degrees of `X` and of `Y` agree only propositionally: generalize them, then move the
  -- connecting morphism of `X` to that of `Y` by naturality along `e.lowerStrataTripleHom`.
  have key : ∀ (a b : ℕ) (ha : X.dim s = a) (hb : X.dim t = b) (hab : b + 1 = a),
      (TopPair.singularHomologyMap (Y.closedStratumPairToLowerStrataPair hts')
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) b).hom
        ((TopPair.singularHomologyMap (e.closedStratumPairHom ht)
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) b).hom
          (((X.closedStratumPair t).singularHomologyCongrDegreeIso
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hb).hom.hom
            (X.orientationEquivSingularHomology t (X.incidence hts hdim z)))) =
      ((Y.lowerStrataTriple t' s').singularHomologyδ (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
          a b hab).hom
        ((TopPair.singularHomologyMap (e.closedStratumPairHom hs)
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) a).hom
          (((X.closedStratumPair s).singularHomologyCongrDegreeIso
              (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) ha).hom.hom
            (X.orientationEquivSingularHomology s z))) := by
    rintro _ _ rfl rfl hab
    have hnat := TopTriple.singularHomologyδ_naturality (e.lowerStrataTripleHom ht hs)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (X.dim s) (X.dim t) hab
    rw [outerPair_map_lowerStrataTripleHom] at hnat
    rw [TopPair.singularHomologyCongrDegreeIso_hom, TopPair.singularHomologyCongrDegreeIso_hom,
      eqToHom_refl, eqToHom_refl, ModuleCat.hom_id, ModuleCat.hom_id, LinearMap.id_apply,
      LinearMap.id_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      ← TopPair.singularHomologyMap_comp,
      ← closedStratumPairToLowerStrataPair_comp_innerPair_map e ht hs hts hts',
      TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← lowerStrataTriple_singularHomologyδ_orientationEquivSingularHomology hts hdim z,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hnat, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  exact key _ _ hsd htd hdim'.symm

/-- **Transport of orientation modules commutes with incidence**, as an equality of linear
isomorphisms `X.orientation s ≃ₗ[ℤ] Y.orientation t'`: the incidence map of `X` from `s` to `t`
followed by the transport along `e` is the transport along `e` followed by the incidence map of
`Y` from `s' = e.idxIso s` to `t' = e.idxIso t`. -/
theorem incidence_trans_orientationEquiv (e : X.Iso Y) {t s : X.Idx} {t' s' : Y.Idx}
    (ht : e.idxIso t = t') (hs : e.idxIso s = s') (hts : t < s) (hdim : X.dim s = X.dim t + 1)
    (hts' : t' < s') (hdim' : Y.dim s' = Y.dim t' + 1) :
    (X.incidence hts hdim).trans (e.orientationEquiv ht) =
      (e.orientationEquiv hs).trans (Y.incidence hts' hdim') :=
  LinearEquiv.ext (orientationEquiv_incidence e ht hs hts hdim hts' hdim')

end Iso

end PLCell

end SymplecticGeometry

end

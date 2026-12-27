/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoVertex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell

/-!
# Transporting PL triangulations of a cell along isomorphisms of cells

An isomorphism of cells `f : X ⟶ Y` carries each PL triangulation `T` of `X` to one of `Y`,
`T.map f` (`SymplecticGeometry.PLCell.PLTriangulation.map`): the transport of the stratified PL
triangulation `T` along `f.toPLHomeomorph` and `f.idxIso`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`, in
`SymplecticGeometry/Topology/PL/Triangulation/Stratified.lean`). Transport along the identity is
the identity, transport along a composite is the composite of the transports, and `f` and `inv f`
give inverse bijections (`SymplecticGeometry.PLCell.PLTriangulation.mapEquiv`). The transport of
PL triangulations of the boundary
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`) has the same form and the same lemmas.

The homeomorphism of `f`, with the bijection `f.idxIso` of strata, is also an isomorphism of
cells from the cell triangulated by `T` to the cell triangulated by `T.map f`
(`SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`): it is piecewise linear, from a
triangulation to its push-forward, by `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofMap`.

Transport commutes with restriction to the boundary
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_map`): restricting `T.map f` to the
boundary of `Y` gives the restriction of `T` to the boundary of `X`, carried along `f` as a map
of boundaries (`SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`). Both sides have the
vertices and the complex of the boundary subcomplex of `T`, so it comes down to restriction of
an ordered triangulation commuting with its push-forward
(`SymplecticGeometry.OrderedTriangulation.map_restrict`).

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.map`: the transport of a PL triangulation of a cell
  along an isomorphism of cells.
* `SymplecticGeometry.PLCell.PLTriangulation.mapEquiv`: the bijection of PL triangulations that
  an isomorphism of cells gives.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`: the isomorphism of the triangulated
  cells, with the map of `f`.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.map_id`: transport along `𝟙 X` is the identity.
* `SymplecticGeometry.PLCell.PLTriangulation.map_comp`: transport along `f ≫ g` is transport
  along `f` and then `g`.
* `SymplecticGeometry.PLCell.PLTriangulation.map_inv_map`,
  `SymplecticGeometry.PLCell.PLTriangulation.map_map_inv`: transport along `f` and along `inv f`
  are inverse to each other.
* `SymplecticGeometry.PLCell.PLTriangulation.e_symm_map_apply_val`: the barycentric coordinates of
  `f x` in the transport are those of `x` in `T`.
* `SymplecticGeometry.PLCell.PLTriangulation.isVertexRealized_map`: `f` is realized by an
  equivalence of vertices from the triangulation of `T` to that of its transport.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso_apply`: the isomorphism of the
  triangulated cells maps a point as `f` does.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso_idxIso`: it acts on strata by
  `f.idxIso`.
* `SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell_comp_toPLCellMapIso`: it is the
  isomorphism that makes the square with `isoToPLCell` and `f` commute.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_map`: transport commutes with
  restriction to the boundary.
* `SymplecticGeometry.PLCell.PLTriangulation.vertexStratum_map`,
  `SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_map_iff`: transport carries the
  stratum of a vertex along `f.idxIso`, and keeps chain-stratified triangulations
  chain-stratified.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation (PLHomeomorph StratifiedPLTriangulation)

namespace PLCell

namespace PLTriangulation

universe u

variable {X Y Z : PLCell.{u}}

/-- The **transport of a PL triangulation** `T` of a cell `X` along an isomorphism of cells
`f : X ⟶ Y`: the transport of the stratified PL triangulation `T` along the piecewise-linear
homeomorphism `f.toPLHomeomorph` and the order isomorphism `f.idxIso` of the strata. The body is
exposed so that its triangulation is the push-forward of that of `T` by definition, as the target
of `toPLCellMapIso` needs. -/
@[expose]
def map (T : X.PLTriangulation) (f : X ⟶ Y) : Y.PLTriangulation :=
  StratifiedPLTriangulation.map T f.toPLHomeomorph f.idxIso f.stratum_apply'

variable (T : X.PLTriangulation)

theorem map_def (f : X ⟶ Y) :
    T.map f = StratifiedPLTriangulation.map T f.toPLHomeomorph f.idxIso f.stratum_apply' :=
  (rfl)

/-- The triangulation of the transport of `T` along `f` is that of `T`, pushed forward along the
homeomorphism of `f`. -/
@[simp]
theorem map_triangulation (f : X ⟶ Y) :
    (T.map f).triangulation = T.triangulation.map f.toPLHomeomorph.toHomeomorph := by
  rw [map_def, StratifiedPLTriangulation.map_triangulation]

/-- The barycentric coordinates of `f x` in the transport of `T` along `f` are those of `x` in
`T`, on the same vertices. -/
theorem e_symm_map_apply_val (f : X ⟶ Y) (x : X) :
    ((T.map f).triangulation.e.symm (f x)).val = (T.triangulation.e.symm x).val := by
  -- The triangulation of `T.map f` is that of `T` pushed forward along the homeomorphism of `f`
  -- (`map_triangulation`); the push-forward keeps the vertex type, which a rewrite with
  -- `map_triangulation` would not see, as the right side is typed over the vertices of `T`.
  change (T.triangulation.e.symm (f.toPLHomeomorph.toHomeomorph.symm (f x))).val = _
  congr 2
  exact f.toPLHomeomorph.toHomeomorph.symm_apply_eq.mpr (congrFun f.coe_toPLHomeomorph x).symm

/-- The transport of `T` along `f` keeps the vertices of `T`, so `f` is realized by an
equivalence of vertices (`OrderedTriangulation.IsVertexRealized`) from the triangulation of `T`
to that of `T.map f`. -/
theorem isVertexRealized_map (f : X ⟶ Y) :
    T.triangulation.IsVertexRealized (T.map f).triangulation f :=
  .of_realizes (Equiv.refl _) <| OrderedTriangulation.realizes_iff.mpr fun x =>
    (T.e_symm_map_apply_val f x).trans Finsupp.mapDomain_id.symm

/-- The subcomplex of a stratum `t` in the transport of `T` along `f` is the subcomplex of
`f.idxIso.symm t` in `T`. -/
theorem map_subcomplex (f : X ⟶ Y) (t : Y.Idx) :
    (T.map f).subcomplex t = T.subcomplex (f.idxIso.symm t) :=
  (rfl)

/-- A simplex lies in the subcomplex of a stratum `t` in the transport of a PL triangulation `T`
along `f` exactly when it lies in the subcomplex of `f.idxIso.symm t` in `T`. -/
@[simp]
theorem mem_map_subcomplex_iff (f : X ⟶ Y) (t : Y.Idx) (σ : Finset (T.map f).triangulation.ι) :
    σ ∈ (T.map f).subcomplex t ↔ σ ∈ T.subcomplex (f.idxIso.symm t) :=
  Iff.rfl

/-- `mem_map_subcomplex_iff` for a simplex typed over the vertex type of `T` rather than over
that of its transport. -/
@[simp]
theorem mem_map_subcomplex_iff' (f : X ⟶ Y) (t : Y.Idx) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.map f).subcomplex t ↔ σ ∈ T.subcomplex (f.idxIso.symm t) :=
  Iff.rfl

/-- The stratum of a vertex in the transport of `T` along `f` is the image under `f.idxIso` of its
stratum in `T`. -/
@[simp]
theorem vertexStratum_map (f : X ⟶ Y) (v : T.triangulation.ι) :
    (T.map f).vertexStratum v = f.idxIso (T.vertexStratum v) := by
  -- `T.map f` is `StratifiedPLTriangulation.map` by definition (`map_def`), and the statement
  -- already needs this to read `v` as a vertex of `T.map f`, so `rw [map_def]` cannot apply.
  exact StratifiedPLTriangulation.vertexStratum_map T f.toPLHomeomorph f.idxIso _ v

/-- The transport of `T` along an isomorphism of cells is chain-stratified exactly when `T` is. -/
@[simp]
theorem isChainStratified_map_iff (f : X ⟶ Y) :
    (T.map f).IsChainStratified ↔ T.IsChainStratified := by
  rw [map_def, StratifiedPLTriangulation.isChainStratified_map_iff]

/-- Transport along the identity of `X` is the identity. -/
@[simp]
theorem map_id : T.map (𝟙 X) = T := by
  simp only [map_def, id_toPLHomeomorph, id_idxIso, StratifiedPLTriangulation.map_refl]

/-- Transport along a composite `f ≫ g` is the transport along `f`, followed by the transport
along `g`. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : T.map (f ≫ g) = (T.map f).map g := by
  simp only [map_def, comp_toPLHomeomorph, comp_idxIso, StratifiedPLTriangulation.map_map]

/-- Transport along `f` and then along `inv f` is the identity. -/
@[simp]
theorem map_inv_map (f : X ⟶ Y) : (T.map f).map (inv f) = T := by
  rw [← map_comp, IsIso.hom_inv_id, map_id]

/-- Transport along `inv f` and then along `f` is the identity. -/
@[simp]
theorem map_map_inv (f : X ⟶ Y) (T : Y.PLTriangulation) : (T.map (inv f)).map f = T := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

/-- The **bijection of PL triangulations** that an isomorphism of cells `f : X ⟶ Y` gives: the
transport along `f`, with the transport along `inv f` as inverse. -/
def mapEquiv (f : X ⟶ Y) : X.PLTriangulation ≃ Y.PLTriangulation where
  toFun T := T.map f
  invFun T := T.map (inv f)
  left_inv T := T.map_inv_map f
  right_inv T := T.map_map_inv f

@[simp]
theorem mapEquiv_apply (f : X ⟶ Y) : mapEquiv f T = T.map f :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (f : X ⟶ Y) (T : Y.PLTriangulation) :
    (mapEquiv f).symm T = T.map (inv f) :=
  (rfl)

/-- The bijection of PL triangulations that an isomorphism of cells `f` gives is the bijection of
stratified PL triangulations that `f.toPLHomeomorph` and `f.idxIso` give. -/
theorem mapEquiv_eq (f : X ⟶ Y) :
    mapEquiv f = StratifiedPLTriangulation.mapEquiv f.toPLHomeomorph f.idxIso f.stratum_apply' :=
  Equiv.ext fun T => by
    rw [mapEquiv_apply, StratifiedPLTriangulation.mapEquiv_apply, map_def]

/-- The **isomorphism of the triangulated cells** that an isomorphism of cells `f : X ⟶ Y` gives,
from the cell triangulated by `T` to the cell triangulated by the transport of `T` along `f`: the
homeomorphism of `f`, piecewise linear from the triangulation of `T` to its push-forward, with the
bijection `f.idxIso` of strata. -/
def toPLCellMapIso (f : X ⟶ Y) : T.toPLCell ⟶ (T.map f).toPLCell where
  toPLHomeomorph := PLHomeomorph.ofMap T.triangulation f.toPLHomeomorph.toHomeomorph
  idxIso := f.idxIso
  stratum_apply' x :=
    (congrArg Y.stratum ((congrFun (PLHomeomorph.coe_ofMap _ _) x).trans
      (congrFun f.toPLHomeomorph.coe_toHomeomorph x))).trans (f.stratum_apply' x)

/-- The piecewise-linear homeomorphism underlying the isomorphism of the cells triangulated by
`T` and by its transport along `f` is the homeomorphism of `f`, from the triangulation of `T` to
its push-forward. -/
@[simp]
theorem toPLCellMapIso_toPLHomeomorph (f : X ⟶ Y) :
    (T.toPLCellMapIso f).toPLHomeomorph =
      PLHomeomorph.ofMap T.triangulation f.toPLHomeomorph.toHomeomorph :=
  (rfl)

/-- The isomorphism of the cells triangulated by `T` and by its transport along `f` maps a point
as `f` does. -/
@[simp]
theorem toPLCellMapIso_apply (f : X ⟶ Y) (x : X) :
    -- The domain of the coercion is the carrier of `X`, not that of `T.toPLCell`: `simp` reduces
    -- the latter to the former before it rewrites, so only this form matches its goals.
    @DFunLike.coe _ X _ _ (ConcreteCategory.hom (T.toPLCellMapIso f)) x = f x := by
  simp only [← Iso.coe_toPLHomeomorph, toPLCellMapIso_toPLHomeomorph]
  -- `PLHomeomorph.coe_ofMap` is used through `congrFun`: `rw` and `simp` do not see the target
  -- triangulation of `PLHomeomorph.ofMap` as that of `(T.map f).toPLCell` at reducible
  -- transparency.
  exact (congrFun (PLHomeomorph.coe_ofMap _ _) x).trans
    (congrFun f.toPLHomeomorph.coe_toHomeomorph x)

/-- The isomorphism of the cells triangulated by `T` and by its transport along `f` maps the
stratum of index `s` to that of index `f.idxIso s`. -/
@[simp]
theorem toPLCellMapIso_idxIso (f : X ⟶ Y) : (T.toPLCellMapIso f).idxIso = f.idxIso :=
  (rfl)

/-- The isomorphism of the triangulated cells completes the square with `f` and the isomorphisms
`isoToPLCell` from `X` and `Y` to the cells triangulated by `T` and by its transport along `f`;
since these are isomorphisms, the square determines it. -/
@[reassoc]
theorem isoToPLCell_comp_toPLCellMapIso (f : X ⟶ Y) :
    T.isoToPLCell ≫ T.toPLCellMapIso f = f ≫ (T.map f).isoToPLCell := by
  ext x
  simp

/-- **Transport commutes with restriction to the boundary.** The restriction to the boundary of
`Y` of the transport of `T` along `f` is the transport, along the restriction of `f` to the
boundaries, of the restriction of `T` to the boundary of `X`. -/
theorem restrictBoundary_map (f : X ⟶ Y) :
    (T.map f).restrictBoundary ((T.map f).lowerSetSubcomplex_le (LowerSet.Iio ⊤))
        (T.map f).boundary_eq_image_lowerSetSubcomplex =
      (T.restrictBoundary (T.lowerSetSubcomplex_le (LowerSet.Iio ⊤))
        T.boundary_eq_image_lowerSetSubcomplex).map f := by
  -- The subcomplex of `T` over the strata below the greatest one is a subcomplex of the
  -- transport of `T` with the boundary of `Y` as polyhedron, since the transport has the complex
  -- of `T` and the triangulation of `T` followed by `f`, by the exposed definition of `map`, which
  -- unfolds when `hY` is passed to `restrictBoundary_eq` below.
  have hY : Y.boundary = (T.triangulation.e.trans f.toPLHomeomorph.toHomeomorph) ''
      AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K
        (T.lowerSetSubcomplex (LowerSet.Iio ⊤)) := by
    rw [← Iso.image_boundary f,
      T.boundary_eq_image_lowerSetSubcomplex, Set.image_image]
    exact congrArg (· '' _) (funext fun x => by simp)
  refine ((T.map f).restrictBoundary_eq (T.lowerSetSubcomplex_le _) hY).symm.trans <|
    StratifiedPLTriangulation.ext ?_
  -- The two triangulations are a restriction and a push-forward by the exposed definitions of
  -- `restrictBoundary` and `BoundaryPLTriangulation.map`. Rewriting with
  -- `restrictBoundary_triangulation` fails, since the vertex type of `T.map f` is that of `T`
  -- only after `map` is unfolded.
  exact (T.triangulation.map_restrict (T.lowerSetSubcomplex_le _)
    T.boundary_eq_image_lowerSetSubcomplex _ hY _
    fun x => Iso.coe_boundaryPLHomeomorph_apply f x).symm

end PLTriangulation

end PLCell

end SymplecticGeometry

end

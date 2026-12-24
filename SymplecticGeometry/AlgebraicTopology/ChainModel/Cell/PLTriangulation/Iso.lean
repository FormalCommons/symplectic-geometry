/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell

/-!
# Transporting a PL triangulation of a cell along an isomorphism of cells

An isomorphism of cells `f : X ⟶ Y` carries each PL triangulation `T` of `X`
(`SymplecticGeometry.PLCell.PLTriangulation`) to a PL triangulation `T.map f` of `Y`
(`SymplecticGeometry.PLCell.PLTriangulation.map`). Its triangulation is that of `T` pushed forward
along the homeomorphism of `f` (`SymplecticGeometry.OrderedTriangulation.map`), so it has the
vertices and the complex of `T`, and its subcomplex at a stratum `t` of `Y` is that of `T` at
`f.idxIso.symm t`. The identity of `Y` is piecewise linear from the triangulation of `Y` to it,
since read back in `X` it is the inverse of `f`, followed by the identity of `X` from the
triangulation of `X` to that of `T`.

Transport along the identity is the identity and transport along a composite is the composite of
the transports (`SymplecticGeometry.PLCell.PLTriangulation.map_id`,
`SymplecticGeometry.PLCell.PLTriangulation.map_comp`), so that `f` and `inv f` give inverse
bijections (`SymplecticGeometry.PLCell.PLTriangulation.mapEquiv`).

The homeomorphism of `f`, with the bijection `f.idxIso` of strata, is also an isomorphism of
cells from the cell triangulated by `T` to the cell triangulated by `T.map f`
(`SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`): it is piecewise linear, from a
triangulation to its push-forward, by `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofMap`.

## Main definitions

* `SymplecticGeometry.PLCell.PLTriangulation.map`: the transport of a PL triangulation along an
  isomorphism of cells.
* `SymplecticGeometry.PLCell.PLTriangulation.mapEquiv`: the bijection of PL triangulations that
  an isomorphism of cells gives.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`: the isomorphism of the triangulated
  cells, with the map of `f`.

## Main results

* `SymplecticGeometry.PLCell.PLTriangulation.map_id`,
  and the push-forward along `f`.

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

open OrderedTriangulation (PLHomeomorph)

namespace PLCell

namespace PLTriangulation

universe u

variable {X Y Z : PLCell.{u}}

/-- The **transport of a PL triangulation** `T` of a cell `X` along an isomorphism of cells
`f : X ⟶ Y`: the triangulation of `T` pushed forward along the homeomorphism of `f`, with the
subcomplex of `T` at `f.idxIso.symm t` as the subcomplex of a stratum `t` of `Y`. The body is
exposed so that its triangulation and subcomplexes are these by definition. -/
@[expose]
def map (T : X.PLTriangulation) (f : X ⟶ Y) : Y.PLTriangulation where
  triangulation := T.triangulation.map f.toPLHomeomorph.toHomeomorph
  isPLMap_id := by
    rw [OrderedTriangulation.isPLMap_map_right_iff, Function.comp_id,
      PLHomeomorph.coe_toHomeomorph_symm]
    exact T.isPLMap_id.comp f.toPLHomeomorph.symm.isPLMap
  subcomplex t := T.subcomplex (f.idxIso.symm t)
  subcomplex_le _ := T.subcomplex_le _
  stratum_le_iff y t := by
    have := T.stratum_le_iff (f.toPLHomeomorph.symm y) (f.idxIso.symm t)
    rw [OrderIso.le_symm_apply, ← f.stratum_apply', PLHomeomorph.apply_symm_apply] at this
    rw [OrderedTriangulation.map_e, Homeomorph.symm_trans_apply,
      PLHomeomorph.coe_toHomeomorph_symm]
    -- The complex of the push-forward is that of `T` by the definition of
    -- `OrderedTriangulation.map`, which states it in no lemma.
    exact this

variable (T : X.PLTriangulation)

/-- The triangulation of the transport of `T` along `f` is that of `T`, pushed forward along the
homeomorphism of `f`. -/
@[simp]
theorem map_triangulation (f : X ⟶ Y) :
    (T.map f).triangulation = T.triangulation.map f.toPLHomeomorph.toHomeomorph :=
  (rfl)

/-- The subcomplex of a stratum `t` in the transport of `T` along `f` is the subcomplex of
`f.idxIso.symm t` in `T`. -/
@[simp]
theorem map_subcomplex (f : X ⟶ Y) (t : Y.Idx) :
    (T.map f).subcomplex t = T.subcomplex (f.idxIso.symm t) :=
  (rfl)

/-- Transport along the identity of `X` is the identity. -/
@[simp]
theorem map_id : T.map (𝟙 X) = T :=
  ext <| by
    rw [map_triangulation, id_toPLHomeomorph, PLHomeomorph.refl_toHomeomorph,
      OrderedTriangulation.map_refl]

/-- Transport along a composite `f ≫ g` is the transport along `f`, followed by the transport
along `g`. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : T.map (f ≫ g) = (T.map f).map g :=
  ext <| by
    rw [map_triangulation, map_triangulation, map_triangulation, comp_toPLHomeomorph,
      PLHomeomorph.trans_toHomeomorph, OrderedTriangulation.map_map]

/-- Transport along `f` and then along `inv f` is the identity. -/
@[simp]
theorem map_map_inv (f : X ⟶ Y) : (T.map f).map (inv f) = T := by
  rw [← map_comp, IsIso.hom_inv_id, map_id]

/-- Transport along `inv f` and then along `f` is the identity. -/
@[simp]
theorem map_inv_map (f : X ⟶ Y) (T : Y.PLTriangulation) : (T.map (inv f)).map f = T := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

/-- The **bijection of PL triangulations** that an isomorphism of cells `f : X ⟶ Y` gives: the
transport along `f`, with the transport along `inv f` as inverse. -/
def mapEquiv (f : X ⟶ Y) : X.PLTriangulation ≃ Y.PLTriangulation where
  toFun T := T.map f
  invFun T := T.map (inv f)
  left_inv T := T.map_map_inv f
  right_inv T := T.map_inv_map f

@[simp]
theorem mapEquiv_apply (f : X ⟶ Y) : mapEquiv f T = T.map f :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (f : X ⟶ Y) (T : Y.PLTriangulation) :
    (mapEquiv f).symm T = T.map (inv f) :=
  (rfl)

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
theorem toPLCellMapIso_apply (f : X ⟶ Y) (x : X) : T.toPLCellMapIso f x = f x :=
  -- Stated through `congrFun`, since `rw` does not see the target triangulation of
  -- `PLHomeomorph.ofMap` as that of `T.map f` at reducible transparency.
  (congrFun (Iso.coe_toPLHomeomorph (T.toPLCellMapIso f)) x).symm.trans <|
    (congrArg (· x) (congrArg DFunLike.coe (T.toPLCellMapIso_toPLHomeomorph f))).trans <|
      (congrFun (PLHomeomorph.coe_ofMap _ _) x).trans <|
        (congrFun f.toPLHomeomorph.coe_toHomeomorph x).trans (congrFun (Iso.coe_toPLHomeomorph f) x)

/-- The isomorphism of the cells triangulated by `T` and by its transport along `f` maps the
stratum of index `s` to that of index `f.idxIso s`. -/
@[simp]
theorem toPLCellMapIso_idxIso (f : X ⟶ Y) : (T.toPLCellMapIso f).idxIso = f.idxIso :=
  (rfl)

end PLTriangulation

end PLCell

end SymplecticGeometry

end

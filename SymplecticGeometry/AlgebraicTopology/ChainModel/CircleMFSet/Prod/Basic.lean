/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Cell

/-!
# Products of circle cells

This file builds the products of circle cells (`SymplecticGeometry.CircleCell`) and the circle
shears that relate them.

* The **circle shear** `SymplecticGeometry.PLCell.circleProdShear` is the isomorphism
  `(u, v) ↦ (u + v, v)` of the product `S¹ × S¹` of the model circle with itself. It is built from
  the shear `SymplecticGeometry.PLCell.circleShear` of `CircleMFSet/Cell.lean` and the symmetry
  of products of cells.
* The **product of a circle cell with a cell** `M`
  (`SymplecticGeometry.CircleCell.prodCell`) is the circle cell over `N × M` with the map
  `(n, m) ↦ g n`. Its total cell is isomorphic to the product of the total cell of the circle cell
  with `M`, by `((n, m), u) ↦ ((n, u), m)` (`SymplecticGeometry.CircleCell.prodCellTotalIso`),
  compatibly with the equivariant maps.
* The **product of two circle cells** `X` over `N` into `Y` and `X'` over `N'` into `Y'`
  (`SymplecticGeometry.CircleCell.prod`) is the circle cell into `Y × Y'` over the cell
  `N × N' × S¹`, with the map `(n, n', u) ↦ (u • g n, g' n')`. With the diagonal action of the
  circle on `Y × Y'`, its total cell is equivariantly isomorphic to the product of the total cells
  of `X` and `X'`, by `(n, n', u, w) ↦ ((n, u + w), (n', w))`
  (`SymplecticGeometry.CircleCell.prodTotalIso`). This isomorphism is the circle shear on the two
  circle coordinates, followed by a reordering of the factors.
* The product of three circle cells is **associative up to a shear**: after the circle cell
  `(X × X') × X''` is composed with the associator `(Y × Y') × Y'' ≃ Y × (Y' × Y'')`
  (`SymplecticGeometry.CircleCell.postcomp`, in `CircleMFSet/Cell.lean`), the map
  `((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)` of bases, with shift `0`, is a morphism of
  circle cells to `X × (X' × X'')` (`SymplecticGeometry.CircleCell.prodAssoc`). Its isomorphism of
  total cells is compatible with the isomorphisms `prodTotalIso` and the associator of products
  of cells (`SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`).

These are the products of circle bundles over cells that the products of $S^1$-MF-sets use in
[Pardon2016, §8.7]; Pardon's circle bundles need not be trivial (`ERRATA.md`, *Circle cells of
$S^1$-MF-sets are trivial circle bundles*), and here the product of two trivial bundles with the
diagonal action is again written as a trivial bundle, over a base with one more circle factor.

## Main definitions

* `SymplecticGeometry.PLCell.circleProdShear`: the circle shear `(u, v) ↦ (u + v, v)`.
* `SymplecticGeometry.CircleCell.prodCell`, `SymplecticGeometry.CircleCell.prodCellTotalIso`: the
  product of a circle cell with a cell, and the isomorphism of its total cell.
* `SymplecticGeometry.CircleCell.prod`, `SymplecticGeometry.CircleCell.prodTotalIso`: the product
  of two circle cells, and the isomorphism from its total cell to the product of the total cells.
* `SymplecticGeometry.CircleCell.prodAssoc`: the associator of products of circle cells.

## Main results

* `SymplecticGeometry.CircleCell.totalMap_prodCellTotalIso_apply`,
  `SymplecticGeometry.CircleCell.totalMap_prodTotalIso_apply`: the isomorphisms of total cells
  commute with the equivariant maps.
* `SymplecticGeometry.CircleCell.prodCellTotalIso_face_comp_faceProdIso`,
  `SymplecticGeometry.CircleCell.prod_prod_comp_prodCellTotalIso`,
  `SymplecticGeometry.CircleCell.circleShear_comp_prodCellTotalIso`: the faces of
  `prodCellTotalIso`, its naturality in isomorphisms of the factors, and its compatibility with
  shears, from those of `PLCell.prodRightComm`.
* `SymplecticGeometry.CircleCell.prodTotalIso_face_comp_faceProdIso`: the faces of
  `prodTotalIso`, read through `PLCell.faceProdIso` and `PLCell.faceProdCircleIso`, are the
  isomorphisms `prodTotalIso` of the faces.
* `SymplecticGeometry.CircleCell.prod_prod_comp_prodTotalIso`,
  `SymplecticGeometry.CircleCell.circleShear_comp_circleShear_comp_prodTotalIso`: the naturality
  of `prodTotalIso` in isomorphisms of the bases, and its compatibility with shears.
* `SymplecticGeometry.CircleCell.prodAssocBaseIso_face_comp_faceProdIso`: the faces of
  `prodAssocBaseIso`, read through `PLCell.faceProdIso` and `PLCell.faceProdCircleIso`, are the
  isomorphisms `prodAssocBaseIso` of the faces.
* `SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`: the associator of circle
  cells is compatible with the isomorphisms of total cells and the associator of cells;
  `SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso_apply` gives the image of a
  point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation

universe v v' v''

namespace PLCell

/-! ### The circle shear -/

/-- The **circle shear** `(u, v) ↦ (u + v, v)` of the product of the model circle with itself,
as an isomorphism of cells: the shear `PLCell.circleShear` of the second factor by the first,
`(u, v) ↦ (u, u + v)`, conjugated by the symmetry. -/
def circleProdShear : circle.prod circle ⟶ circle.prod circle :=
  prodComm circle circle ≫ circleShear circle (h := id) (isPLMap_id _) ≫
    prodComm circle circle

/-- The circle shear `circleProdShear` is the shear `PLCell.circleShear` of the second factor by
the first, conjugated by the symmetry. -/
theorem circleProdShear_def :
    circleProdShear =
      prodComm circle circle ≫ circleShear circle (h := id) (isPLMap_id _) ≫
        prodComm circle circle :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
@[simp]
theorem circleProdShear_apply (p : circle.prod circle) :
    circleProdShear p =
      (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.1 p.2, p.2) := by
  simp only [circleProdShear, CategoryTheory.comp_apply, coe_prodComm, circleShear_apply]
  exact Prod.ext (@add_comm (AddCircle (1 : ℝ)) _ _ _) rfl

end PLCell

namespace CircleCell

variable {Y : Type v} [TopologicalSpace Y] {Y' : Type v'} [TopologicalSpace Y']
  {Y'' : Type v''} [TopologicalSpace Y'']

section ProdCell

variable (X : CircleCell Y) (M : PLCell.{0})

/-- The **product of a circle cell with a cell** `M`: the circle cell over `N × M`, with the map
`(n, m) ↦ g n`. The body is exposed, and `implicit_reducible`, so that points of its base are
pairs. -/
@[expose, implicit_reducible]
def prodCell : CircleCell Y where
  base := X.base.prod M
  map := X.map.comp ContinuousMap.fst

@[simp]
theorem prodCell_base : (X.prodCell M).base = X.base.prod M :=
  (rfl)

@[simp]
theorem prodCell_map_apply (p : (X.prodCell M).base) : (X.prodCell M).map p = X.map p.1 :=
  (rfl)

/-- The isomorphism from the total cell of the product of a circle cell with a cell `M` to the
product of its total cell with `M`, `((n, m), u) ↦ ((n, u), m)`. -/
def prodCellTotalIso : (X.prodCell M).total ⟶ X.total.prod M :=
  PLCell.prodRightComm X.base M PLCell.circle

theorem prodCellTotalIso_def :
    X.prodCellTotalIso M = PLCell.prodRightComm X.base M PLCell.circle :=
  (rfl)

@[simp]
theorem prodCellTotalIso_apply (p : (X.prodCell M).total) :
    X.prodCellTotalIso M p = (((p.1.1, p.2) : X.total), p.1.2) :=
  PLCell.prodRightComm_apply X.base M PLCell.circle p

/-- The order isomorphism of the indices of `prodCellTotalIso` maps the stratum `((s, t), r)` to
`((s, r), t)`. -/
@[simp]
theorem prodCellTotalIso_idxIso_apply_mk (s : X.base.Idx) (t : M.Idx) (r : PLCell.circle.Idx) :
    (X.prodCellTotalIso M).idxIso ((((s, t) : (X.base.prod M).Idx), r) : (X.prodCell M).total.Idx) =
      ((((s, r) : X.total.Idx), t) : (X.total.prod M).Idx) :=
  PLCell.prodRightComm_idxIso_apply_mk s t r

/-- The face of `prodCellTotalIso` at `((s, t), r)`, read through `PLCell.faceProdIso` twice on
both sides, is the interchange `PLCell.prodRightComm` of the faces. -/
@[reassoc]
theorem prodCellTotalIso_face_comp_faceProdIso (s : X.base.Idx) (t : M.Idx)
    (r : PLCell.circle.Idx) :
    (X.prodCellTotalIso M).face ((((s, t) : (X.base.prod M).Idx), r) : (X.prodCell M).total.Idx) ≫
        eqToHom (congrArg (X.total.prod M).face (prodCellTotalIso_idxIso_apply_mk X M s t r)) ≫
        PLCell.faceProdIso X.total M ((s, r) : X.total.Idx) t ≫
        PLCell.Iso.prod (PLCell.faceProdIso X.base PLCell.circle s r) (𝟙 (M.face t)) =
      PLCell.faceProdIso (X.base.prod M) PLCell.circle ((s, t) : (X.base.prod M).Idx) r ≫
        PLCell.Iso.prod (PLCell.faceProdIso X.base M s t) (𝟙 (PLCell.circle.face r)) ≫
        PLCell.prodRightComm (X.base.face s) (M.face t) (PLCell.circle.face r) :=
  PLCell.prodRightComm_face_comp_faceProdIso X.base M PLCell.circle s t r

variable {X M} in
/-- Naturality of `prodCellTotalIso` in isomorphisms of the factors: for `f : N ⟶ N'` between
the bases of circle cells `X` and `X'`, `g : M ⟶ M'` and `h : S¹ ⟶ S¹`,
`((f × g) × h) ≫ prodCellTotalIso X' M' = prodCellTotalIso X M ≫ ((f × h) × g)`. -/
@[reassoc]
theorem prod_prod_comp_prodCellTotalIso {X' : CircleCell Y'} {M' : PLCell.{0}}
    (f : X.base ⟶ X'.base) (g : M ⟶ M') (h : PLCell.circle ⟶ PLCell.circle) :
    PLCell.Iso.prod (PLCell.Iso.prod f g) h ≫ X'.prodCellTotalIso M' =
      X.prodCellTotalIso M ≫ PLCell.Iso.prod (PLCell.Iso.prod f h) g :=
  PLCell.prod_prod_comp_prodRightComm f g h

variable {X} in
/-- The isomorphism `prodCellTotalIso` carries the shear of the total cell of `X.prodCell M` by a
map `h` of the first factor of its base to the shear of the total cell of `X` by `h`, times the
identity of `M`. -/
@[reassoc]
theorem circleShear_comp_prodCellTotalIso {h : X.base → AddCircle (1 : ℝ)}
    (hh : X.base.triangulation.IsPLMap OrderedTriangulation.addCircle h) :
    PLCell.circleShear (X.prodCell M).base (hh.comp PLCell.isPLMap_prod_fst) ≫
        X.prodCellTotalIso M =
      X.prodCellTotalIso M ≫ PLCell.Iso.prod (PLCell.circleShear X.base hh) (𝟙 M) :=
  PLCell.circleShear_comp_prodRightComm hh M

/-- The isomorphism `prodCellTotalIso` commutes with the equivariant maps: the map of the product
is that of the circle cell on the first factor. -/
theorem totalMap_prodCellTotalIso_apply [MulAction Circle Y] [ContinuousSMul Circle Y]
    (p : (X.prodCell M).total) :
    X.totalMap (X.prodCellTotalIso M p).1 = (X.prodCell M).totalMap p := by
  rw [prodCellTotalIso_apply, totalMap_apply, totalMap_apply, prodCell_map_apply]

end ProdCell

/-! ### The isomorphism of bases of the associator -/

section ProdAssocBase

variable (X : CircleCell Y) (X' : CircleCell Y') (X'' : CircleCell Y'')

/-- The isomorphism of bases of the associator of circle cells,
`((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)`: a reordering of the factors followed by the
shear `PLCell.circleShear` of the last circle coordinate by the circle coordinate of the middle
factor. Its source and target are written as the products of cells that are the bases of
`(X × X') × X''` and of `X × (X' × X'')`. -/
def prodAssocBaseIso :
    (((X.base.prod X'.base).prod PLCell.circle).prod X''.base).prod PLCell.circle ⟶
      (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle)).prod PLCell.circle :=
  PLCell.prodAssoc _ X''.base PLCell.circle ≫
      PLCell.prodRightComm _ PLCell.circle (X''.base.prod PLCell.circle) ≫
      PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base (X''.base.prod PLCell.circle) ≫
        PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base PLCell.circle)))
        (𝟙 PLCell.circle) ≫
    PLCell.circleShear _ (h := fun p => p.2.2)
      (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_snd)

/-- `prodAssocBaseIso` unfolded: the associator, the interchange `PLCell.prodRightComm`, the
associators of the factors, and the shear `PLCell.circleShear`. -/
theorem prodAssocBaseIso_def :
    prodAssocBaseIso X X' X'' =
      PLCell.prodAssoc _ X''.base PLCell.circle ≫
        PLCell.prodRightComm _ PLCell.circle (X''.base.prod PLCell.circle) ≫
        PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base (X''.base.prod PLCell.circle) ≫
          PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base PLCell.circle)))
          (𝟙 PLCell.circle) ≫
      PLCell.circleShear _ (h := fun p => p.2.2)
        (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_snd) :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
@[simp]
theorem prodAssocBaseIso_apply
    (p : (((X.base.prod X'.base).prod PLCell.circle).prod X''.base).prod PLCell.circle) :
    prodAssocBaseIso X X' X'' p =
      ((p.1.1.1.1, ((p.1.1.1.2, p.1.2), p.2)),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2 p.1.1.2) := by
  simp [prodAssocBaseIso]

/-- The inverse of `prodAssocBaseIso` is `((n, (n', n'', v)), w) ↦ ((n, n', w - v), n'', v)`. -/
-- The difference is written with its type, as the sum in `prodAssocBaseIso_apply`.
@[simp]
theorem inv_prodAssocBaseIso_apply
    (q : (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle)).prod PLCell.circle) :
    inv (prodAssocBaseIso X X' X'') q =
      ((((q.1.1, q.1.2.1.1),
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.2 q.1.2.2), q.1.2.1.2),
        q.1.2.2) := by
  simp [prodAssocBaseIso, sub_eq_neg_add]

/-- The order isomorphism of the indices of `prodAssocBaseIso` maps the stratum
`((((s, s'), r), s''), r')` to `((s, ((s', s''), r')), r)`: the strata of the two circle factors
trade places, as the coordinates `u` and `v` do. -/
@[simp]
theorem prodAssocBaseIso_idxIso_apply_mk (s : X.base.Idx) (s' : X'.base.Idx)
    (s'' : X''.base.Idx) (r r' : PLCell.circle.Idx) :
    (prodAssocBaseIso X X' X'').idxIso
        ((((((((s, s') : (X.base.prod X'.base).Idx), r) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), s'') :
          (((X.base.prod X'.base).prod PLCell.circle).prod X''.base).Idx), r') :
          ((((X.base.prod X'.base).prod PLCell.circle).prod X''.base).prod PLCell.circle).Idx) =
      (((s, ((((s', s'') : (X'.base.prod X''.base).Idx), r') :
          ((X'.base.prod X''.base).prod PLCell.circle).Idx)) :
          (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle)).Idx), r) := by
  simp [prodAssocBaseIso, PLCell.comp_idxIso, PLCell.Iso.prod_idxIso_apply_mk,
    PLCell.circleShear_idxIso]

/-- The face of `prodAssocBaseIso` at `((((s, s'), ⊤), s''), ⊤)`, read through
`PLCell.faceProdCircleIso` and `PLCell.faceProdIso` on both sides (and the isomorphism `eqToHom`
between the faces of the target at the image of this stratum and at `((s, ((s', s''), ⊤)), ⊤)`),
is the isomorphism `prodAssocBaseIso` of the faces `X.face s`, `X'.face s'` and `X''.face s''`. -/
@[reassoc]
theorem prodAssocBaseIso_face_comp_faceProdIso (s : X.base.Idx) (s' : X'.base.Idx)
    (s'' : X''.base.Idx) :
    (prodAssocBaseIso X X' X'').face
        ((((((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), s'') :
          (((X.base.prod X'.base).prod PLCell.circle).prod X''.base).Idx), ⊤) :
          ((((X.base.prod X'.base).prod PLCell.circle).prod X''.base).prod PLCell.circle).Idx) ≫
        eqToHom (congrArg
          ((X.base.prod ((X'.base.prod X''.base).prod PLCell.circle)).prod PLCell.circle).face
          (prodAssocBaseIso_idxIso_apply_mk X X' X'' s s' s'' ⊤ ⊤)) ≫
        PLCell.faceProdCircleIso (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle))
          ((s, ((((s', s'') : (X'.base.prod X''.base).Idx), ⊤) :
            ((X'.base.prod X''.base).prod PLCell.circle).Idx)) :
            (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle)).Idx) ≫
        PLCell.Iso.prod
          (PLCell.faceProdIso X.base ((X'.base.prod X''.base).prod PLCell.circle) s
              ((((s', s'') : (X'.base.prod X''.base).Idx), ⊤) :
                ((X'.base.prod X''.base).prod PLCell.circle).Idx) ≫
            PLCell.Iso.prod (𝟙 (X.base.face s))
              (PLCell.faceProdCircleIso (X'.base.prod X''.base) (s', s'') ≫
                PLCell.Iso.prod (PLCell.faceProdIso X'.base X''.base s' s'')
                  (𝟙 PLCell.circle)))
          (𝟙 PLCell.circle) =
      PLCell.faceProdCircleIso (((X.base.prod X'.base).prod PLCell.circle).prod X''.base)
          (((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
            ((X.base.prod X'.base).prod PLCell.circle).Idx), s'') ≫
        PLCell.Iso.prod
          (PLCell.faceProdIso ((X.base.prod X'.base).prod PLCell.circle) X''.base
              ((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
                ((X.base.prod X'.base).prod PLCell.circle).Idx) s'' ≫
            PLCell.Iso.prod
              (PLCell.faceProdCircleIso (X.base.prod X'.base) (s, s') ≫
                PLCell.Iso.prod (PLCell.faceProdIso X.base X'.base s s') (𝟙 PLCell.circle))
              (𝟙 (X''.base.face s'')))
          (𝟙 PLCell.circle) ≫
        prodAssocBaseIso (X.face s) (X'.face s') (X''.face s'') := by
  -- `simp` does not match the faces of the target at `(s, ((s', s''), ⊤))` in the statements of
  -- `faceProdCircleIso_apply_fst_coe` and `faceProdCircleIso_apply_snd` unless the cell and the
  -- stratum are given, nor the points of the faces of the bases with the points of the bases of
  -- the faces in `prodAssocBaseIso_apply` unless the circle cells are given.
  have hfst := PLCell.faceProdCircleIso_apply_fst_coe
    (N := X.base.prod ((X'.base.prod X''.base).prod PLCell.circle))
    (s := (s, (((s', s'') : (X'.base.prod X''.base).Idx), ⊤)))
  have hsnd := PLCell.faceProdCircleIso_apply_snd
    (N := X.base.prod ((X'.base.prod X''.base).prod PLCell.circle))
    (s := (s, (((s', s'') : (X'.base.prod X''.base).Idx), ⊤)))
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp only [CategoryTheory.comp_apply]
  rw [prodAssocBaseIso_apply (X.face s) (X'.face s') (X''.face s'')]
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (Prod.ext (Subtype.ext ?_)
    (Subtype.ext ?_)) ?_)) ?_ <;>
    simp [hfst, hsnd,
      PLCell.eqToHom_face_apply_coe (prodAssocBaseIso_idxIso_apply_mk X X' X'' s s' s'' ⊤ ⊤)]

end ProdAssocBase

/-! ### The product of two circle cells -/

section Prod

variable [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The **product of two circle cells** `X` over `N` into `Y` and `X'` over `N'` into `Y'`: the
circle cell into `Y × Y'` over `N × N' × S¹`, with the map `(n, n', u) ↦ (u • g n, g' n')`:
the equivariant map of `X` on `(n, u)` and the map of `X'` on `n'`. The body is exposed, and
`implicit_reducible`, so that points of its base are pairs. -/
@[expose, implicit_reducible]
def prod (X : CircleCell Y) (X' : CircleCell Y') : CircleCell (Y × Y') where
  base := (X.base.prod X'.base).prod PLCell.circle
  map := (X.totalMap.prodMap X'.map).comp
    { toFun := fun p => (((p.1.1, p.2) : X.total), p.1.2)
      continuous_toFun :=
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_snd.comp continuous_fst) }

variable (X : CircleCell Y) (X' : CircleCell Y') (X'' : CircleCell Y'')

@[simp]
theorem prod_base : (X.prod X').base = (X.base.prod X'.base).prod PLCell.circle :=
  (rfl)

@[simp]
theorem prod_map_apply (p : (X.prod X').base) :
    (X.prod X').map p = (AddCircle.toCircle p.2 • X.map p.1.1, X'.map p.1.2) :=
  Prod.ext (X.totalMap_apply _) rfl

/-- The isomorphism from the total cell of the product of two circle cells to the product of
their total cells, `(n, n', u, w) ↦ ((n, u + w), (n', w))`: the circle shear
`PLCell.circleProdShear` on the two circle coordinates, between associators and the interchange
of the middle factors. -/
def prodTotalIso : (X.prod X').total ⟶ X.total.prod X'.total :=
  PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
    PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
    PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle

theorem prodTotalIso_def :
    X.prodTotalIso X' =
      PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
        PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
        PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle :=
  (rfl)

-- The sum is written as in `PLCell.circleShear_apply`.
@[simp]
theorem prodTotalIso_apply (p : (X.prod X').total) :
    X.prodTotalIso X' p =
      ((((p.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.1.2 p.2) :
        X.total), ((p.1.1.2, p.2) : X'.total))) :=
  -- The points of `(X.prod X').total` are seen by `simp` as those of a product of cells only once
  -- `CircleCell.total` and `CircleCell.prod` are unfolded, so the formula is proved for the
  -- composite of isomorphisms of products of cells that defines `prodTotalIso`, and applied to `p`.
  (show ∀ q : ((X.base.prod X'.base).prod PLCell.circle).prod PLCell.circle,
      (PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
        PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
        PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle) q =
        ((q.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.2 q.2),
          (q.1.1.2, q.2)) from fun q => by simp) p

-- The difference is written with its type, as the sum in `prodTotalIso_apply`.
/-- The inverse of `prodTotalIso` is `((n, v), (n', w)) ↦ (n, n', v - w, w)`. -/
@[simp]
theorem inv_prodTotalIso_apply (q : X.total.prod X'.total) :
    inv (X.prodTotalIso X') q =
      (((((q.1.1, q.2.1) : X.base.prod X'.base),
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.2 q.2.2) :
          (X.prod X').base), q.2.2) := by
  conv_lhs => rw [← show X.prodTotalIso X' (((((q.1.1, q.2.1) : X.base.prod X'.base),
      HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.2 q.2.2) :
        (X.prod X').base), q.2.2) = q from (prodTotalIso_apply X X' _).trans
      (Prod.ext (Prod.ext rfl (sub_add_cancel (G := AddCircle (1 : ℝ)) _ _)) rfl)]
  exact IsIso.hom_inv_id_apply _ _

/-- The order isomorphism of the indices of `prodTotalIso` maps the stratum `(((s, s'), r), r')`
to `((s, r), (s', r'))`. -/
@[simp]
theorem prodTotalIso_idxIso_apply_mk (s : X.base.Idx) (s' : X'.base.Idx)
    (r r' : PLCell.circle.Idx) :
    (X.prodTotalIso X').idxIso
        ((((((s, s') : (X.base.prod X'.base).Idx), r) : (X.prod X').base.Idx), r') :
          (X.prod X').total.Idx) =
      ((((s, r) : X.total.Idx), ((s', r') : X'.total.Idx)) : (X.total.prod X'.total).Idx) := by
  -- The strata are written as those of the products of cells that define `prodTotalIso`.
  have h : (PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
      PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
      PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle).idxIso
        ((((((s, s') : (X.base.prod X'.base).Idx), r) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), r') :
          (((X.base.prod X'.base).prod PLCell.circle).prod PLCell.circle).Idx) =
      ((((s, r) : (X.base.prod PLCell.circle).Idx),
        ((s', r') : (X'.base.prod PLCell.circle).Idx)) :
        ((X.base.prod PLCell.circle).prod (X'.base.prod PLCell.circle)).Idx) := by
    simp [PLCell.comp_idxIso, PLCell.Iso.prod_idxIso_apply_mk, Subsingleton.elim _ (r, r')]
  rw [prodTotalIso_def]
  exact h

/-- The face of `prodTotalIso` at `(((s, s'), ⊤), ⊤)`, read through `PLCell.faceProdIso` and
`PLCell.faceProdCircleIso` on both sides, is the isomorphism `prodTotalIso` of the faces
`X.face s` and `X'.face s'`. -/
@[reassoc]
theorem prodTotalIso_face_comp_faceProdIso (s : X.base.Idx) (s' : X'.base.Idx) :
    (X.prodTotalIso X').face
        ((((((s, s') : (X.base.prod X'.base).Idx), ⊤) : (X.prod X').base.Idx), ⊤) :
          (X.prod X').total.Idx) ≫
        eqToHom (congrArg (X.total.prod X'.total).face
          (prodTotalIso_idxIso_apply_mk X X' s s' ⊤ ⊤)) ≫
        PLCell.faceProdIso X.total X'.total ((s, ⊤) : X.total.Idx) ((s', ⊤) : X'.total.Idx) ≫
        PLCell.Iso.prod (PLCell.faceProdCircleIso X.base s) (PLCell.faceProdCircleIso X'.base s') =
      PLCell.faceProdCircleIso (X.prod X').base (((s, s') : (X.base.prod X'.base).Idx), ⊤) ≫
        PLCell.Iso.prod (PLCell.faceProdCircleIso (X.base.prod X'.base) (s, s') ≫
          PLCell.Iso.prod (PLCell.faceProdIso X.base X'.base s s') (𝟙 PLCell.circle))
          (𝟙 PLCell.circle) ≫
        (X.face s).prodTotalIso (X'.face s') := by
  -- The cells `X.total` and `X'.total` are seen by `simp` as products of cells only once
  -- `CircleCell.total` is unfolded, so the identity is proved for any two cells in place of the
  -- bases, with `prodTotalIso` unfolded, and applied to the bases.
  have key : ∀ (N N' : PLCell.{0}) (s : N.Idx) (s' : N'.Idx)
      (h : (PLCell.prodAssoc (N.prod N') PLCell.circle PLCell.circle ≫
          PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
          PLCell.prodProdProdComm N N' PLCell.circle PLCell.circle).idxIso
            ((((((s, s') : (N.prod N').Idx), ⊤) : ((N.prod N').prod PLCell.circle).Idx), ⊤) :
              (((N.prod N').prod PLCell.circle).prod PLCell.circle).Idx) =
          ((((s, ⊤) : (N.prod PLCell.circle).Idx), ((s', ⊤) : (N'.prod PLCell.circle).Idx)) :
            ((N.prod PLCell.circle).prod (N'.prod PLCell.circle)).Idx)),
      PLCell.Iso.face (PLCell.prodAssoc (N.prod N') PLCell.circle PLCell.circle ≫
          PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
          PLCell.prodProdProdComm N N' PLCell.circle PLCell.circle)
          ((((((s, s') : (N.prod N').Idx), ⊤) : ((N.prod N').prod PLCell.circle).Idx), ⊤) :
            (((N.prod N').prod PLCell.circle).prod PLCell.circle).Idx) ≫
        eqToHom (congrArg ((N.prod PLCell.circle).prod (N'.prod PLCell.circle)).face h) ≫
        PLCell.faceProdIso (N.prod PLCell.circle) (N'.prod PLCell.circle)
          ((s, ⊤) : (N.prod PLCell.circle).Idx) ((s', ⊤) : (N'.prod PLCell.circle).Idx) ≫
        PLCell.Iso.prod (PLCell.faceProdCircleIso N s) (PLCell.faceProdCircleIso N' s') =
      PLCell.faceProdCircleIso ((N.prod N').prod PLCell.circle)
          (((s, s') : (N.prod N').Idx), ⊤) ≫
        PLCell.Iso.prod (PLCell.faceProdCircleIso (N.prod N') (s, s') ≫
          PLCell.Iso.prod (PLCell.faceProdIso N N' s s') (𝟙 PLCell.circle))
          (𝟙 PLCell.circle) ≫
        PLCell.prodAssoc ((N.face s).prod (N'.face s')) PLCell.circle PLCell.circle ≫
        PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
        PLCell.prodProdProdComm (N.face s) (N'.face s') PLCell.circle PLCell.circle :=
    fun N N' s s' h => ConcreteCategory.hom_ext _ _ fun p => by
      refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) (Prod.ext (Subtype.ext ?_) ?_) <;>
        simp [PLCell.eqToHom_face_apply_coe h]
  exact key X.base X'.base s s' (prodTotalIso_idxIso_apply_mk X X' s s' ⊤ ⊤)

variable {X X'} in
/-- Naturality of `prodTotalIso` in isomorphisms of the bases: for `f : N ⟶ M` and `f' : N' ⟶ M'`
between the bases of circle cells `X`, `Z` and `X'`, `Z'`,
`((f × f') × id) × id ≫ prodTotalIso Z Z' = prodTotalIso X X' ≫ (f × id) × (f' × id)`. -/
@[reassoc]
theorem prod_prod_comp_prodTotalIso {Z : CircleCell Y} {Z' : CircleCell Y'}
    (f : X.base ⟶ Z.base) (f' : X'.base ⟶ Z'.base) :
    PLCell.Iso.prod (PLCell.Iso.prod (PLCell.Iso.prod f f') (𝟙 PLCell.circle))
        (𝟙 PLCell.circle) ≫ Z.prodTotalIso Z' =
      X.prodTotalIso X' ≫
        PLCell.Iso.prod (PLCell.Iso.prod f (𝟙 PLCell.circle))
          (PLCell.Iso.prod f' (𝟙 PLCell.circle)) :=
  ConcreteCategory.hom_ext _ _ fun p => by
    simp only [CategoryTheory.comp_apply]
    -- The point `p` is taken as a point of the total cell of `X.prod X'`, the source of
    -- `prodTotalIso`, so that `prodTotalIso_apply` applies to it.
    exact (show ∀ q : (X.prod X').total,
        Z.prodTotalIso Z' (PLCell.Iso.prod (PLCell.Iso.prod (PLCell.Iso.prod f f')
            (𝟙 PLCell.circle)) (𝟙 PLCell.circle) q) =
          PLCell.Iso.prod (PLCell.Iso.prod f (𝟙 PLCell.circle))
            (PLCell.Iso.prod f' (𝟙 PLCell.circle)) (X.prodTotalIso X' q)
      from fun q => by simp) p

variable {X X'} in
/-- The isomorphism `prodTotalIso` carries the shear of the outer circle coordinate of the total
cell of `X.prod X'` by `h'` on the base of `X'`, followed by the shear of the inner circle
coordinate by `(n, n') ↦ h n - h' n'`, to the product of the shears of the total cells of `X` and
`X'` by `h` and `h'`: both send `(n, n', u, w)` to `((n, h n + u + w), (n', h' n' + w))`. -/
@[reassoc]
theorem circleShear_comp_circleShear_comp_prodTotalIso {h : X.base → AddCircle (1 : ℝ)}
    (hh : X.base.triangulation.IsPLMap OrderedTriangulation.addCircle h)
    {h' : X'.base → AddCircle (1 : ℝ)}
    (hh' : X'.base.triangulation.IsPLMap OrderedTriangulation.addCircle h') :
    PLCell.circleShear (X.prod X').base
        (hh'.comp (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_fst)) ≫
        PLCell.Iso.prod (PLCell.circleShear (X.base.prod X'.base)
          ((hh.comp PLCell.isPLMap_prod_fst).addCircle_sub (hh'.comp PLCell.isPLMap_prod_snd)))
          (𝟙 PLCell.circle) ≫ X.prodTotalIso X' =
      X.prodTotalIso X' ≫ PLCell.Iso.prod (PLCell.circleShear X.base hh)
        (PLCell.circleShear X'.base hh') :=
  ConcreteCategory.hom_ext _ _ fun p => by
    simp only [CategoryTheory.comp_apply]
    have key : ∀ a a' u w : AddCircle (1 : ℝ), a - a' + u + (a' + w) = a + (u + w) :=
      fun _ _ _ _ => by abel
    -- The point `p` is taken as a point of the total cell of `X.prod X'`, as above.
    exact (show ∀ q : (X.prod X').total,
        X.prodTotalIso X' (PLCell.Iso.prod (PLCell.circleShear (X.base.prod X'.base)
          ((hh.comp PLCell.isPLMap_prod_fst).addCircle_sub (hh'.comp PLCell.isPLMap_prod_snd)))
          (𝟙 PLCell.circle) (PLCell.circleShear (X.prod X').base
            (hh'.comp (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_fst)) q)) =
          PLCell.Iso.prod (PLCell.circleShear X.base hh) (PLCell.circleShear X'.base hh')
            (X.prodTotalIso X' q)
      from fun q => by simp [key]) p

variable [MulAction Circle Y'] [ContinuousSMul Circle Y']

/-- The isomorphism `prodTotalIso` is equivariant: the pair of the equivariant maps of the two
total cells, into `Y × Y'` with the diagonal action, is the equivariant map of the product. -/
theorem totalMap_prodTotalIso_apply (p : (X.prod X').total) :
    (X.totalMap (X.prodTotalIso X' p).1, X'.totalMap (X.prodTotalIso X' p).2) =
      (X.prod X').totalMap p := by
  rw [prodTotalIso_apply, totalMap_apply, totalMap_apply, totalMap_apply, prod_map_apply,
    Prod.smul_mk, AddCircle.toCircle_add, mul_comm, mul_smul]

variable [MulAction Circle Y'']

/-- The **associator** of products of circle cells: the morphism of circle cells from
`(X × X') × X''`, composed with the associator of the spaces, to `X × (X' × X'')`, with
the isomorphism of bases `((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)` and shift `0`. So the
product of circle cells is associative up to the circle shear `(u, v) ↦ (u + v, v)`. -/
def prodAssoc :
    ((X.prod X').prod X'').postcomp (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap ⟶
      X.prod (X'.prod X'') :=
  Hom.ofBaseIso (prodAssocBaseIso X X' X'') fun p => by
    rw [prodAssocBaseIso_apply X X' X'' p, postcomp_map_apply, prod_map_apply, prod_map_apply,
      prod_map_apply, prod_map_apply]
    simp [AddCircle.toCircle_add, mul_smul, ← Homeomorph.coe_toEquiv, Homeomorph.prodAssoc_toEquiv]

@[simp]
theorem prodAssoc_baseIso : Hom.baseIso (prodAssoc X X' X'') = prodAssocBaseIso X X' X'' :=
  Hom.ofBaseIso_baseIso _ _

@[simp]
theorem prodAssoc_shift_apply
    (p : (((X.prod X').prod X'').postcomp (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap).base) :
    Hom.shift (prodAssoc X X' X'') p = 0 :=
  Hom.ofBaseIso_shift_apply _ _ p

-- The sum is written as in `PLCell.circleShear_apply`.
omit [MulAction Circle Y''] in
/-- `prodAssocBaseIso_apply` at the bases of the circle cells, which is how `simp` leaves
`Hom.baseIso (prodAssoc X X' X'') p` after `prodAssoc_baseIso`. The index of `simp` keeps the type
of the point, so `prodAssocBaseIso_apply` does not apply there. -/
@[simp]
theorem prodAssocBaseIso_apply'
    (p : (((X.prod X').prod X'').postcomp (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap).base) :
    ConcreteCategory.hom
        (X := (((X.prod X').prod X'').postcomp
          (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap).base)
        (Y := (X.prod (X'.prod X'')).base) (prodAssocBaseIso X X' X'') p =
      (((p.1.1.1.1, ((p.1.1.1.2, p.1.2), p.2)),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2 p.1.1.2) :
        (X.prod (X'.prod X'')).base) :=
  prodAssocBaseIso_apply X X' X'' p

-- The difference is written as in `inv_prodAssocBaseIso_apply`.
omit [MulAction Circle Y''] in
/-- `inv_prodAssocBaseIso_apply` at the bases of the circle cells, which is how `simp` leaves
`Hom.baseIso (inv (prodAssoc X X' X'')) q`, as for `prodAssocBaseIso_apply'`. -/
@[simp]
theorem inv_prodAssocBaseIso_apply' (q : (X.prod (X'.prod X'')).base) :
    ConcreteCategory.hom (X := (X.prod (X'.prod X'')).base)
        (Y := (((X.prod X').prod X'').postcomp
          (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap).base)
        (inv (prodAssocBaseIso X X' X'')) q =
      (((((q.1.1, q.1.2.1.1),
        HSub.hSub (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.2 q.1.2.2), q.1.2.1.2),
        q.1.2.2) :
        (((X.prod X').prod X'').postcomp (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap).base) :=
  inv_prodAssocBaseIso_apply X X' X'' q

/-- The associator of circle cells is compatible with the isomorphisms `prodTotalIso` and the
associator of products of cells: on total cells, both ways from the total cell of
`(X × X') × X''` to `X.total × (X'.total × X''.total)` send `(n, n', u, n'', v, w)` to
`((n, u + v + w), ((n', v + w), (n'', w)))`. -/
@[reassoc]
theorem prodAssoc_totalIso_comp_prodTotalIso :
    Hom.totalIso (prodAssoc X X' X'') ≫ X.prodTotalIso (X'.prod X'') ≫
        PLCell.Iso.prod (𝟙 X.total) (X'.prodTotalIso X'') =
      (X.prod X').prodTotalIso X'' ≫ PLCell.Iso.prod (X.prodTotalIso X') (𝟙 X''.total) ≫
        PLCell.prodAssoc X.total X'.total X''.total :=
  ConcreteCategory.hom_ext _ _ fun (q : ((X.prod X').prod X'').total) => by
    simp only [CategoryTheory.comp_apply]
    -- The coercions of the statement are taken at the total cell of the composition of
    -- `(X × X') × X''` with the associator of the spaces, where `simp` does not apply
    -- `prodTotalIso_apply`, so it is rewritten at `q` by `rw`.
    rw [prodTotalIso_apply (X.prod X') X'' q]
    simp [Hom.totalIso_apply, add_left_comm, add_comm]

-- The sums are written with their type, as in `prodTotalIso_apply`.
/-- `prodAssoc_totalIso_comp_prodTotalIso` at a point `q = (n, n', u, n'', v, w)` of the total cell
of `(X × X') × X''`: the isomorphism of total cells of the associator of circle cells, followed by
`prodTotalIso` twice, sends `q` to `((n, u + v + w), ((n', v + w), (n'', w)))`. -/
theorem prodAssoc_totalIso_comp_prodTotalIso_apply (q : ((X.prod X').prod X'').total) :
    PLCell.Iso.prod (𝟙 X.total) (X'.prodTotalIso X'')
        (X.prodTotalIso (X'.prod X'') (Hom.totalIso (prodAssoc X X' X'') q)) =
      (((q.1.1.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ))
          (HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.1.1.2 q.1.2) q.2) :
          X.total),
        (((q.1.1.1.1.2, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.2 q.2) :
          X'.total), ((q.1.1.2, q.2) : X''.total))) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    prodAssoc_totalIso_comp_prodTotalIso, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
    prodTotalIso_apply (X.prod X') X'' q]
  simp [add_assoc]

end Prod

end CircleCell

end SymplecticGeometry

end

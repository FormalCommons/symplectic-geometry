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
  the shear `SymplecticGeometry.PLCell.circleShear` of `Cell.lean` and the symmetry of products of
  cells.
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
  `(X × X') × X''` is pushed forward along the associator `(Y × Y') × Y'' ≃ Y × (Y' × Y'')`
  (`SymplecticGeometry.CircleCell.pushforward`), the map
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
* `SymplecticGeometry.CircleCell.pushforward`: a circle cell pushed forward along a map of spaces.
* `SymplecticGeometry.CircleCell.prodCell`, `SymplecticGeometry.CircleCell.prodCellTotalIso`: the
  product of a circle cell with a cell, and the isomorphism of its total cell.
* `SymplecticGeometry.CircleCell.prod`, `SymplecticGeometry.CircleCell.prodTotalIso`: the product
  of two circle cells, and the isomorphism from its total cell to the product of the total cells.
* `SymplecticGeometry.CircleCell.prodAssoc`: the associator of products of circle cells.

## Main results

* `SymplecticGeometry.CircleCell.totalMap_prodCellTotalIso_apply`,
  `SymplecticGeometry.CircleCell.totalMap_prodTotalIso_apply`: the isomorphisms of total cells
  commute with the equivariant maps.
* `SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`: the associator of circle
  cells is compatible with the isomorphisms of total cells and the associator of cells.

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

/-! ### Pushforward along a map of spaces -/

/-- The **pushforward** of a circle cell into `Y` along a continuous map `e : Y → Z`: the circle
cell over the same base, with the map composed with `e`. -/
abbrev pushforward {Z : Type*} [TopologicalSpace Z] (X : CircleCell Y) (e : C(Y, Z)) :
    CircleCell Z where
  base := X.base
  map := e.comp X.map

@[simp]
theorem pushforward_base {Z : Type*} [TopologicalSpace Z] (X : CircleCell Y) (e : C(Y, Z)) :
    (X.pushforward e).base = X.base :=
  (rfl)

@[simp]
theorem pushforward_map_apply {Z : Type*} [TopologicalSpace Z] (X : CircleCell Y) (e : C(Y, Z))
    (n : X.base) : (X.pushforward e).map n = e (X.map n) :=
  (rfl)

/-- The total cell of a pushforward is the total cell of the circle cell. -/
@[simp]
theorem pushforward_total {Z : Type*} [TopologicalSpace Z] (X : CircleCell Y) (e : C(Y, Z)) :
    (X.pushforward e).total = X.total :=
  (rfl)

/-- The equivariant map of the pushforward along an equivariant map `e` is the equivariant map of
the circle cell followed by `e`. -/
theorem totalMap_pushforward_apply {Z : Type*} [TopologicalSpace Z] [MulAction Circle Y]
    [ContinuousSMul Circle Y] [MulAction Circle Z] [ContinuousSMul Circle Z] (X : CircleCell Y)
    {e : C(Y, Z)} (he : ∀ (c : Circle) (y : Y), e (c • y) = c • e y) (p : X.total) :
    (X.pushforward e).totalMap p = e (X.totalMap p) := by
  rw [totalMap_apply, totalMap_apply, pushforward_map_apply, he]

/-! ### The product with a cell -/

section ProdCell

variable (X : CircleCell Y) (M : PLCell.{0})

/-- The **product of a circle cell with a cell** `M`: the circle cell over `N × M`, with the map
`(n, m) ↦ g n`. -/
abbrev prodCell : CircleCell Y where
  base := X.base.prod M
  map := X.map.comp ⟨Prod.fst, continuous_fst⟩

@[simp]
theorem prodCell_base : (X.prodCell M).base = X.base.prod M :=
  (rfl)

@[simp]
theorem prodCell_map_apply (p : (X.prodCell M).base) : (X.prodCell M).map p = X.map p.1 :=
  (rfl)

/-- The isomorphism from the total cell of the product of a circle cell with a cell `M` to the
product of its total cell with `M`, `((n, m), u) ↦ ((n, u), m)`. -/
def prodCellTotalIso : (X.prodCell M).total ⟶ X.total.prod M :=
  PLCell.prodAssoc X.base M PLCell.circle ≫ PLCell.Iso.prod (𝟙 X.base)
    (PLCell.prodComm M PLCell.circle) ≫ inv (PLCell.prodAssoc X.base PLCell.circle M)

@[simp]
theorem prodCellTotalIso_apply (p : (X.prodCell M).total) :
    X.prodCellTotalIso M p = (((p.1.1, p.2) : X.total), p.1.2) :=
  -- The points of `(X.prodCell M).total` are seen by `simp` as those of a product of cells only
  -- once `CircleCell.total` is unfolded, so the formula is proved for the composite of
  -- isomorphisms of products of cells that defines `prodCellTotalIso`, and applied to `p`.
  (show ∀ q : (X.base.prod M).prod PLCell.circle,
      (PLCell.prodAssoc X.base M PLCell.circle ≫ PLCell.Iso.prod (𝟙 X.base)
        (PLCell.prodComm M PLCell.circle) ≫ inv (PLCell.prodAssoc X.base PLCell.circle M)) q =
        ((q.1.1, q.2), q.1.2) from fun q => by simp) p

/-- The isomorphism `prodCellTotalIso` commutes with the equivariant maps: the map of the product
is that of the circle cell on the first factor. -/
theorem totalMap_prodCellTotalIso_apply [MulAction Circle Y] [ContinuousSMul Circle Y]
    (p : (X.prodCell M).total) :
    X.totalMap (X.prodCellTotalIso M p).1 = (X.prodCell M).totalMap p := by
  rw [prodCellTotalIso_apply, totalMap_apply, totalMap_apply, prodCell_map_apply]

end ProdCell

/-! ### The product of two circle cells -/

section Prod

variable [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The **product of two circle cells** `X` over `N` into `Y` and `X'` over `N'` into `Y'`: the
circle cell into `Y × Y'` over `N × N' × S¹`, with the map `(n, n', u) ↦ (u • g n, g' n')`. -/
abbrev prod (X : CircleCell Y) (X' : CircleCell Y') : CircleCell (Y × Y') where
  base := (X.base.prod X'.base).prod PLCell.circle
  map :=
    { toFun := fun p => (AddCircle.toCircle p.2 • X.map p.1.1, X'.map p.1.2)
      continuous_toFun :=
        ((AddCircle.continuous_toCircle.comp continuous_snd).smul
          (X.map.continuous.comp (continuous_fst.comp continuous_fst))).prodMk
          (X'.map.continuous.comp (continuous_snd.comp continuous_fst)) }

variable (X : CircleCell Y) (X' : CircleCell Y') (X'' : CircleCell Y'')

@[simp]
theorem prod_base : (X.prod X').base = (X.base.prod X'.base).prod PLCell.circle :=
  (rfl)

@[simp]
theorem prod_map_apply (p : (X.prod X').base) :
    (X.prod X').map p = (AddCircle.toCircle p.2 • X.map p.1.1, X'.map p.1.2) :=
  (rfl)

/-- The isomorphism from the total cell of the product of two circle cells to the product of
their total cells, `(n, n', u, w) ↦ ((n, u + w), (n', w))`: the circle shear
`PLCell.circleProdShear` on the two circle coordinates, between associators and the interchange
of the middle factors. -/
def prodTotalIso : (X.prod X').total ⟶ X.total.prod X'.total :=
  PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
    PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
    PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle

-- The sum is written as in `PLCell.circleShear_apply`.
@[simp]
theorem prodTotalIso_apply (p : (X.prod X').total) :
    X.prodTotalIso X' p =
      ((((p.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.1.2 p.2) :
        X.total), ((p.1.1.2, p.2) : X'.total))) :=
  -- As in `prodCellTotalIso_apply`.
  (show ∀ q : ((X.base.prod X'.base).prod PLCell.circle).prod PLCell.circle,
      (PLCell.prodAssoc (X.base.prod X'.base) PLCell.circle PLCell.circle ≫
        PLCell.Iso.prod (𝟙 _) PLCell.circleProdShear ≫
        PLCell.prodProdProdComm X.base X'.base PLCell.circle PLCell.circle) q =
        ((q.1.1.1, HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.1.2 q.2),
          (q.1.1.2, q.2)) from fun q => by simp) p

variable [MulAction Circle Y'] [ContinuousSMul Circle Y']

/-- The isomorphism `prodTotalIso` is equivariant: the pair of the equivariant maps of the two
total cells, into `Y × Y'` with the diagonal action, is the equivariant map of the product. -/
theorem totalMap_prodTotalIso_apply (p : (X.prod X').total) :
    (X.totalMap (X.prodTotalIso X' p).1, X'.totalMap (X.prodTotalIso X' p).2) =
      (X.prod X').totalMap p := by
  rw [prodTotalIso_apply, totalMap_apply, totalMap_apply, totalMap_apply, prod_map_apply,
    Prod.smul_mk, AddCircle.toCircle_add, mul_comm, mul_smul]

omit [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction Circle Y']
  [ContinuousSMul Circle Y'] in
/-- The associator of the spaces `(Y × Y') × Y'' ≃ Y × (Y' × Y'')`, as a continuous map. -/
abbrev assocMap : C((Y × Y') × Y'', Y × (Y' × Y'')) :=
  (Homeomorph.prodAssoc Y Y' Y'').toContinuousMap

omit [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction Circle Y']
  [ContinuousSMul Circle Y'] in
theorem assocMap_apply (p : (Y × Y') × Y'') : assocMap p = (p.1.1, (p.1.2, p.2)) := by
  rw [assocMap, Homeomorph.coe_toContinuousMap, ← Homeomorph.coe_toEquiv,
    Homeomorph.prodAssoc_toEquiv, Equiv.prodAssoc_apply]

/-- The isomorphism of bases of the associator of circle cells,
`((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)`: a reordering of the factors followed by the
shear `PLCell.circleShear` of the last circle coordinate by the circle coordinate of the middle
factor. Its source is written as the base of the pushforward of `(X × X') × X''` along the
associator of the spaces, which is the base of `(X × X') × X''`. -/
def prodAssocBaseIso :
    (((X.prod X').prod X'').pushforward assocMap).base ⟶ (X.prod (X'.prod X'')).base :=
  PLCell.prodAssoc _ X''.base PLCell.circle ≫
      PLCell.prodAssoc _ PLCell.circle (X''.base.prod PLCell.circle) ≫
      PLCell.Iso.prod (𝟙 _) (PLCell.prodComm PLCell.circle (X''.base.prod PLCell.circle)) ≫
      inv (PLCell.prodAssoc _ (X''.base.prod PLCell.circle) PLCell.circle) ≫
      PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base (X''.base.prod PLCell.circle) ≫
        PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base PLCell.circle)))
        (𝟙 PLCell.circle) ≫
    PLCell.circleShear _ (h := fun p => p.2.2)
      (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_snd)

-- The sum is written as in `PLCell.circleShear_apply`.
@[simp]
theorem prodAssocBaseIso_apply (p : ((X.prod X').prod X'').base) :
    prodAssocBaseIso X X' X'' p =
      (((p.1.1.1.1, ((p.1.1.1.2, p.1.2), p.2)) : X.base.prod (X'.prod X'').base),
        HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) p.2 p.1.1.2) :=
  -- As in `prodCellTotalIso_apply`, the formula is proved for the composite of isomorphisms of
  -- products of cells that defines `prodAssocBaseIso`.
  (show ∀ q : (((X.base.prod X'.base).prod PLCell.circle).prod X''.base).prod PLCell.circle,
      (PLCell.prodAssoc _ X''.base PLCell.circle ≫
        PLCell.prodAssoc _ PLCell.circle (X''.base.prod PLCell.circle) ≫
        PLCell.Iso.prod (𝟙 _) (PLCell.prodComm PLCell.circle (X''.base.prod PLCell.circle)) ≫
        inv (PLCell.prodAssoc _ (X''.base.prod PLCell.circle) PLCell.circle) ≫
        PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base (X''.base.prod PLCell.circle) ≫
          PLCell.Iso.prod (𝟙 X.base) (inv (PLCell.prodAssoc X'.base X''.base PLCell.circle)))
          (𝟙 PLCell.circle) ≫
        PLCell.circleShear (X.base.prod ((X'.base.prod X''.base).prod PLCell.circle))
          (h := fun p => p.2.2) (PLCell.isPLMap_prod_snd.comp PLCell.isPLMap_prod_snd)) q =
        ((q.1.1.1.1, ((q.1.1.1.2, q.1.2), q.2)),
          HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) q.2 q.1.1.2) from
    fun q => by simp) p

variable [MulAction Circle Y'']

/-- The **associator** of products of circle cells: the morphism of circle cells from
`(X × X') × X''`, pushed forward along the associator of the spaces, to `X × (X' × X'')`, with
the isomorphism of bases `((n, n', u), n'', v) ↦ ((n, (n', n'', v)), u + v)` and shift `0`. So the
product of circle cells is associative up to the circle shear `(u, v) ↦ (u + v, v)`. -/
def prodAssoc : ((X.prod X').prod X'').pushforward assocMap ⟶ X.prod (X'.prod X'') where
  baseIso := prodAssocBaseIso X X' X''
  shift _ := 0
  isPLMap_shift := isPLMap_const _ _ 0
  smul_map_baseIso p := by
    rw [AddCircle.toCircle_zero, one_smul, prodAssocBaseIso_apply X X' X'' p, pushforward_map_apply,
      prod_map_apply, prod_map_apply, prod_map_apply, prod_map_apply, assocMap_apply]
    simp [AddCircle.toCircle_add, mul_smul]

@[simp]
theorem prodAssoc_baseIso : Hom.baseIso (prodAssoc X X' X'') = prodAssocBaseIso X X' X'' :=
  (rfl)

@[simp]
theorem prodAssoc_shift_apply (p : (((X.prod X').prod X'').pushforward assocMap).base) :
    Hom.shift (prodAssoc X X' X'') p = 0 :=
  (rfl)

/-- The associator of circle cells is compatible with the isomorphisms `prodTotalIso` and the
associator of products of cells: on total cells, both ways from the total cell of
`(X × X') × X''` to `X.total × (X'.total × X''.total)` send `(n, n', u, n'', v, w)` to
`((n, u + v + w), ((n', v + w), (n'', w)))`. -/
theorem prodAssoc_totalIso_comp_prodTotalIso :
    Hom.totalIso (prodAssoc X X' X'') ≫ X.prodTotalIso (X'.prod X'') ≫
        PLCell.Iso.prod (𝟙 X.total) (X'.prodTotalIso X'') =
      (X.prod X').prodTotalIso X'' ≫ PLCell.Iso.prod (X.prodTotalIso X') (𝟙 X''.total) ≫
        PLCell.prodAssoc X.total X'.total X''.total :=
  ConcreteCategory.hom_ext _ _ fun p => by
    simp only [CategoryTheory.comp_apply]
    -- The point `p` is taken as a point of the total cell of `(X × X') × X''`, the source of
    -- `prodTotalIso`, rather than of its pushforward, so that `prodTotalIso_apply` applies to it;
    -- the formula of `prodAssocBaseIso` is given at `q.1` for the same reason.
    exact (show ∀ q : ((X.prod X').prod X'').total,
        PLCell.Iso.prod (𝟙 X.total) (X'.prodTotalIso X'')
            (X.prodTotalIso (X'.prod X'') (Hom.totalIso (prodAssoc X X' X'') q)) =
          PLCell.prodAssoc X.total X'.total X''.total
            (PLCell.Iso.prod (X.prodTotalIso X') (𝟙 X''.total) ((X.prod X').prodTotalIso X'' q))
      from fun q => by
        simp [Hom.totalIso_apply, prodAssocBaseIso_apply X X' X'' q.1, add_left_comm,
          add_comm]) p

end Prod

end CircleCell

end SymplecticGeometry

end

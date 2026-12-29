/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Prod.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Basic
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# The mixed associators of products of circle cells with cells

For circle cells `X` and `X'` into `Y` and `Y'` and a cell `P`, this file compares the two ways
of forming a circle cell into `Y × Y'` out of `X`, `X'` and `P`, with the products
`SymplecticGeometry.CircleCell.prod` of two circle cells and
`SymplecticGeometry.CircleCell.prodCell` of a circle cell with a cell, both in
`CircleMFSet/Prod/Basic.lean`.

* `SymplecticGeometry.CircleCell.prodCellAssoc X X' P : (X.prod X').prodCell P ⟶
  X.prod (X'.prodCell P)` has the isomorphism of bases
  `((n, n', u), p) ↦ ((n, (n', p)), u)` (`SymplecticGeometry.CircleCell.prodCellAssocBaseIso`)
  and shift `0`.
* `SymplecticGeometry.CircleCell.prodCellRightComm X X' P : (X.prodCell P).prod X' ⟶
  (X.prod X').prodCell P` has the isomorphism of bases
  `(((n, p), n'), u) ↦ (((n, n'), u), p)`
  (`SymplecticGeometry.CircleCell.prodCellRightCommBaseIso`) and shift `0`.

Unlike the associator `SymplecticGeometry.CircleCell.prodAssoc` of three circle cells, these
morphisms need no circle shear, since `P` carries no circle coordinate: their bases only reorder
the factors. On total cells, they are compatible with the isomorphisms
`SymplecticGeometry.CircleCell.prodTotalIso` and `SymplecticGeometry.CircleCell.prodCellTotalIso`
and with the associator `PLCell.prodAssoc`, respectively the interchange `PLCell.prodRightComm`,
of products of cells (`SymplecticGeometry.CircleCell.prodCellAssoc_totalIso_comp_prodTotalIso`,
`SymplecticGeometry.CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso`), in the same
way as `SymplecticGeometry.CircleCell.prodAssoc_totalIso_comp_prodTotalIso`.

The faces of the two isomorphisms of bases, at a stratum whose circle coordinate is the whole
circle, are the same isomorphisms of the faces of `X.base`, `X'.base` and `P`, once the faces of
the products are written as products of faces with `PLCell.faceProdIso` and
`PLCell.faceProdCircleIso`
(`SymplecticGeometry.CircleCell.prodCellAssocBaseIso_face_comp_faceProdIso`,
`SymplecticGeometry.CircleCell.prodCellRightCommBaseIso_face_comp_faceProdIso`), as for
`SymplecticGeometry.CircleCell.prodAssocBaseIso_face_comp_faceProdIso`.

At each index, the associators that mix the product of two $S^1$-MF-sets with the product of an
$S^1$-MF-set and an MF-set, in the products of Pardon [Pardon2016, §8.7], are these morphisms,
for the trivial circle cells of `CircleMFSet/Basic.lean`.

The transports of product orientations (`PLCell.orientationProd`) along the two isomorphisms of
bases are composites of the transports along `PLCell.prodAssoc`, `PLCell.prodRightComm` and
products of isomorphisms (`IsoOrientation/Prod.lean`), with the Koszul signs of the factors that
change places.

## Main definitions

* `SymplecticGeometry.CircleCell.prodCellAssocBaseIso`,
  `SymplecticGeometry.CircleCell.prodCellAssoc`: the isomorphism of bases, and the morphism of
  circle cells `(X × X') × P ⟶ X × (X' × P)`.
* `SymplecticGeometry.CircleCell.prodCellRightCommBaseIso`,
  `SymplecticGeometry.CircleCell.prodCellRightComm`: the isomorphism of bases, and the morphism of
  circle cells `(X × P) × X' ⟶ (X × X') × P`.

## Main results

* `SymplecticGeometry.CircleCell.prodCellAssocBaseIso_face_comp_faceProdIso`,
  `SymplecticGeometry.CircleCell.prodCellRightCommBaseIso_face_comp_faceProdIso`: the faces of the
  two isomorphisms of bases, read through `PLCell.faceProdIso` and `PLCell.faceProdCircleIso`,
  are the isomorphisms of the faces.
* `SymplecticGeometry.CircleCell.prodCellAssoc_totalIso_comp_prodTotalIso`,
  `SymplecticGeometry.CircleCell.prodCellRightComm_totalIso_comp_prodCellTotalIso`: the two
  morphisms are compatible with the isomorphisms of total cells.
* `SymplecticGeometry.CircleCell.orientationEquiv_prodCellAssocBaseIso_orientationProd_tmul`:
  the transport of `((z ⊗ z') ⊗ w) ⊗ v` along `prodCellAssocBaseIso X X' P` is
  `(-1) ^ P.dim t • (z ⊗ (z' ⊗ v)) ⊗ w`.
* `SymplecticGeometry.CircleCell.orientationEquiv_prodCellRightCommBaseIso_orientationProd_tmul`:
  the transport of `((z ⊗ v) ⊗ z') ⊗ w` along `prodCellRightCommBaseIso X X' P` is
  `(-1) ^ (P.dim t * (X'.base.dim s' + 1)) • ((z ⊗ z') ⊗ w) ⊗ v`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation

universe v v'

namespace CircleCell

variable {Y : Type v} [TopologicalSpace Y] {Y' : Type v'} [TopologicalSpace Y']

/-! ### The isomorphisms of bases -/

section BaseIso

variable (X : CircleCell Y) (X' : CircleCell Y') (P : PLCell.{0})

/-- The isomorphism of bases of the mixed associator `prodCellAssoc`,
`((n, n', u), p) ↦ ((n, (n', p)), u)`: the interchange of `P` with the circle factor, followed by
the associator of `N × N' × P`. Its source and target are written as the products of cells that
are the bases of `(X × X') × P` and of `X × (X' × P)`. -/
def prodCellAssocBaseIso :
    ((X.base.prod X'.base).prod PLCell.circle).prod P ⟶
      (X.base.prod (X'.base.prod P)).prod PLCell.circle :=
  PLCell.prodRightComm (X.base.prod X'.base) PLCell.circle P ≫
    PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base P) (𝟙 PLCell.circle)

/-- `prodCellAssocBaseIso` unfolded: the interchange `PLCell.prodRightComm`, then the associator of
the bases times the identity of the circle. -/
theorem prodCellAssocBaseIso_def :
    prodCellAssocBaseIso X X' P =
      PLCell.prodRightComm (X.base.prod X'.base) PLCell.circle P ≫
        PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base P) (𝟙 PLCell.circle) :=
  (rfl)

@[simp]
theorem prodCellAssocBaseIso_apply (p : ((X.base.prod X'.base).prod PLCell.circle).prod P) :
    prodCellAssocBaseIso X X' P p = ((p.1.1.1, (p.1.1.2, p.2)), p.1.2) := by
  simp [prodCellAssocBaseIso]

/-- The inverse of `prodCellAssocBaseIso` is `((n, (n', p)), u) ↦ ((n, n', u), p)`. -/
@[simp]
theorem inv_prodCellAssocBaseIso_apply
    (q : (X.base.prod (X'.base.prod P)).prod PLCell.circle) :
    inv (prodCellAssocBaseIso X X' P) q = (((q.1.1, q.1.2.1), q.2), q.1.2.2) := by
  simp [prodCellAssocBaseIso]

/-- The order isomorphism of the indices of `prodCellAssocBaseIso` maps the stratum
`(((s, s'), r), t)` to `((s, (s', t)), r)`. -/
@[simp]
theorem prodCellAssocBaseIso_idxIso_apply_mk (s : X.base.Idx) (s' : X'.base.Idx)
    (r : PLCell.circle.Idx) (t : P.Idx) :
    (prodCellAssocBaseIso X X' P).idxIso
        ((((((s, s') : (X.base.prod X'.base).Idx), r) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), t) :
          (((X.base.prod X'.base).prod PLCell.circle).prod P).Idx) =
      (((s, ((s', t) : (X'.base.prod P).Idx)) : (X.base.prod (X'.base.prod P)).Idx), r) := by
  simp [prodCellAssocBaseIso, PLCell.comp_idxIso, PLCell.Iso.prod_idxIso_apply_mk]

/-- The face of `prodCellAssocBaseIso` at `(((s, s'), ⊤), t)`, read through
`PLCell.faceProdIso` and `PLCell.faceProdCircleIso` on both sides (and the isomorphism `eqToHom`
between the faces of the target at the image of this stratum and at `((s, (s', t)), ⊤)`), is the
isomorphism `prodCellAssocBaseIso` of the faces `X.face s`, `X'.face s'` and `P.face t`. -/
@[reassoc]
theorem prodCellAssocBaseIso_face_comp_faceProdIso (s : X.base.Idx) (s' : X'.base.Idx)
    (t : P.Idx) :
    (prodCellAssocBaseIso X X' P).face
        ((((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), t) :
          (((X.base.prod X'.base).prod PLCell.circle).prod P).Idx) ≫
        eqToHom (congrArg ((X.base.prod (X'.base.prod P)).prod PLCell.circle).face
          (prodCellAssocBaseIso_idxIso_apply_mk X X' P s s' ⊤ t)) ≫
        PLCell.faceProdCircleIso (X.base.prod (X'.base.prod P))
          ((s, ((s', t) : (X'.base.prod P).Idx)) : (X.base.prod (X'.base.prod P)).Idx) ≫
        PLCell.Iso.prod
          (PLCell.faceProdIso X.base (X'.base.prod P) s ((s', t) : (X'.base.prod P).Idx) ≫
            PLCell.Iso.prod (𝟙 (X.base.face s)) (PLCell.faceProdIso X'.base P s' t))
          (𝟙 PLCell.circle) =
      PLCell.faceProdIso ((X.base.prod X'.base).prod PLCell.circle) P
          ((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
            ((X.base.prod X'.base).prod PLCell.circle).Idx) t ≫
        PLCell.Iso.prod
          (PLCell.faceProdCircleIso (X.base.prod X'.base) (s, s') ≫
            PLCell.Iso.prod (PLCell.faceProdIso X.base X'.base s s') (𝟙 PLCell.circle))
          (𝟙 (P.face t)) ≫
        prodCellAssocBaseIso (X.face s) (X'.face s') (P.face t) := by
  -- As in `prodAssocBaseIso_face_comp_faceProdIso`, `simp` needs the cell and the stratum of
  -- `faceProdCircleIso` to be given.
  have hfst := PLCell.faceProdCircleIso_apply_fst_coe (N := X.base.prod (X'.base.prod P))
    (s := (s, ((s', t) : (X'.base.prod P).Idx)))
  have hsnd := PLCell.faceProdCircleIso_apply_snd (N := X.base.prod (X'.base.prod P))
    (s := (s, ((s', t) : (X'.base.prod P).Idx)))
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp only [CategoryTheory.comp_apply]
  rw [prodCellAssocBaseIso_apply (X.face s) (X'.face s') (P.face t)]
  refine Prod.ext (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))) ?_ <;>
    simp [hfst, hsnd,
      PLCell.eqToHom_face_apply_coe (prodCellAssocBaseIso_idxIso_apply_mk X X' P s s' ⊤ t)]

/-- The isomorphism of bases of the mixed interchange `prodCellRightComm`,
`(((n, p), n'), u) ↦ (((n, n'), u), p)`: the interchange of `P` with `N'`, followed by that of `P`
with the circle factor. Its source and target are written as the products of cells that are the
bases of `(X × P) × X'` and of `(X × X') × P`. -/
def prodCellRightCommBaseIso :
    ((X.base.prod P).prod X'.base).prod PLCell.circle ⟶
      ((X.base.prod X'.base).prod PLCell.circle).prod P :=
  PLCell.Iso.prod (PLCell.prodRightComm X.base P X'.base) (𝟙 PLCell.circle) ≫
    PLCell.prodRightComm (X.base.prod X'.base) P PLCell.circle

/-- `prodCellRightCommBaseIso` unfolded: the interchange `PLCell.prodRightComm` of the bases
times the identity of the circle, then the interchange of `P` with the circle factor. -/
theorem prodCellRightCommBaseIso_def :
    prodCellRightCommBaseIso X X' P =
      PLCell.Iso.prod (PLCell.prodRightComm X.base P X'.base) (𝟙 PLCell.circle) ≫
        PLCell.prodRightComm (X.base.prod X'.base) P PLCell.circle :=
  (rfl)

@[simp]
theorem prodCellRightCommBaseIso_apply (p : ((X.base.prod P).prod X'.base).prod PLCell.circle) :
    prodCellRightCommBaseIso X X' P p = (((p.1.1.1, p.1.2), p.2), p.1.1.2) := by
  simp [prodCellRightCommBaseIso]

/-- The inverse of `prodCellRightCommBaseIso` is `(((n, n'), u), p) ↦ (((n, p), n'), u)`. -/
@[simp]
theorem inv_prodCellRightCommBaseIso_apply
    (q : ((X.base.prod X'.base).prod PLCell.circle).prod P) :
    inv (prodCellRightCommBaseIso X X' P) q = (((q.1.1.1, q.2), q.1.1.2), q.1.2) := by
  simp [prodCellRightCommBaseIso]

/-- The order isomorphism of the indices of `prodCellRightCommBaseIso` maps the stratum
`(((s, t), s'), r)` to `(((s, s'), r), t)`. -/
@[simp]
theorem prodCellRightCommBaseIso_idxIso_apply_mk (s : X.base.Idx) (t : P.Idx)
    (s' : X'.base.Idx) (r : PLCell.circle.Idx) :
    (prodCellRightCommBaseIso X X' P).idxIso
        ((((((s, t) : (X.base.prod P).Idx), s') : ((X.base.prod P).prod X'.base).Idx), r) :
          (((X.base.prod P).prod X'.base).prod PLCell.circle).Idx) =
      ((((((s, s') : (X.base.prod X'.base).Idx), r) :
          ((X.base.prod X'.base).prod PLCell.circle).Idx), t) :
          (((X.base.prod X'.base).prod PLCell.circle).prod P).Idx) := by
  simp [prodCellRightCommBaseIso, PLCell.comp_idxIso, PLCell.Iso.prod_idxIso_apply_mk]

/-- The face of `prodCellRightCommBaseIso` at `(((s, t), s'), ⊤)`, read through
`PLCell.faceProdCircleIso` and `PLCell.faceProdIso` on both sides (and the isomorphism `eqToHom`
between the faces of the target at the image of this stratum and at `(((s, s'), ⊤), t)`), is the
isomorphism `prodCellRightCommBaseIso` of the faces `X.face s`, `X'.face s'` and `P.face t`. -/
@[reassoc]
theorem prodCellRightCommBaseIso_face_comp_faceProdIso (s : X.base.Idx) (t : P.Idx)
    (s' : X'.base.Idx) :
    (prodCellRightCommBaseIso X X' P).face
        ((((((s, t) : (X.base.prod P).Idx), s') : ((X.base.prod P).prod X'.base).Idx), ⊤) :
          (((X.base.prod P).prod X'.base).prod PLCell.circle).Idx) ≫
        eqToHom (congrArg (((X.base.prod X'.base).prod PLCell.circle).prod P).face
          (prodCellRightCommBaseIso_idxIso_apply_mk X X' P s t s' ⊤)) ≫
        PLCell.faceProdIso ((X.base.prod X'.base).prod PLCell.circle) P
          ((((s, s') : (X.base.prod X'.base).Idx), ⊤) :
            ((X.base.prod X'.base).prod PLCell.circle).Idx) t ≫
        PLCell.Iso.prod
          (PLCell.faceProdCircleIso (X.base.prod X'.base) (s, s') ≫
            PLCell.Iso.prod (PLCell.faceProdIso X.base X'.base s s') (𝟙 PLCell.circle))
          (𝟙 (P.face t)) =
      PLCell.faceProdCircleIso ((X.base.prod P).prod X'.base)
          ((((s, t) : (X.base.prod P).Idx), s') : ((X.base.prod P).prod X'.base).Idx) ≫
        PLCell.Iso.prod
          (PLCell.faceProdIso (X.base.prod P) X'.base ((s, t) : (X.base.prod P).Idx) s' ≫
            PLCell.Iso.prod (PLCell.faceProdIso X.base P s t) (𝟙 (X'.base.face s')))
          (𝟙 PLCell.circle) ≫
        prodCellRightCommBaseIso (X.face s) (X'.face s') (P.face t) := by
  refine ConcreteCategory.hom_ext _ _ fun p => ?_
  simp only [CategoryTheory.comp_apply]
  rw [prodCellRightCommBaseIso_apply (X.face s) (X'.face s') (P.face t)]
  refine Prod.ext (Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_) (Subtype.ext ?_) <;>
    simp [PLCell.eqToHom_face_apply_coe
      (prodCellRightCommBaseIso_idxIso_apply_mk X X' P s t s' ⊤)]

end BaseIso

/-! ### Transport of product orientations along the isomorphisms of bases -/

section Orientation

variable (X : CircleCell Y) (X' : CircleCell Y') (P : PLCell.{0})

/-- **Product orientations along `prodCellAssocBaseIso`.** For orientations `z`, `z'`, `w`, `v`
of strata `s` of `X.base`, `s'` of `X'.base`, `r` of the model circle and `t` of `P`, the
transport along `prodCellAssocBaseIso X X' P` of the product orientation `((z ⊗ z') ⊗ w) ⊗ v` of
`(((s, s'), r), t)` (`PLCell.orientationProd`, three times) is the product orientation
`(z ⊗ (z' ⊗ v)) ⊗ w` of `((s, (s', t)), r)`, with the sign `(-1) ^ P.dim t`: only `v` passes the
circle coordinate, which has dimension `1`. -/
theorem orientationEquiv_prodCellAssocBaseIso_orientationProd_tmul (s : X.base.Idx)
    (s' : X'.base.Idx) (r : PLCell.circle.Idx) (t : P.Idx) (z : X.base.orientation s)
    (z' : X'.base.orientation s') (w : PLCell.circle.orientation r) (v : P.orientation t) :
    (prodCellAssocBaseIso X X' P).orientationEquiv
        (prodCellAssocBaseIso_idxIso_apply_mk X X' P s s' r t)
        (((X.base.prod X'.base).prod PLCell.circle).orientationProd P ((s, s'), r) t
          ((X.base.prod X'.base).orientationProd PLCell.circle (s, s') r
            (X.base.orientationProd X'.base s s' (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ v)) =
      (-1 : ℤ) ^ P.dim t •
        (X.base.prod (X'.base.prod P)).orientationProd PLCell.circle (s, (s', t)) r
          (X.base.orientationProd (X'.base.prod P) s (s', t)
            (z ⊗ₜ X'.base.orientationProd P s' t (z' ⊗ₜ v)) ⊗ₜ w) := by
  have hc := PLCell.id_idxIso_apply PLCell.circle r
  have h₂ : (PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base P) (𝟙 PLCell.circle)).idxIso
      ((((s, s'), t) : ((X.base.prod X'.base).prod P).Idx), r) = ((s, (s', t)), r) :=
    (PLCell.Iso.prod_idxIso_apply_mk (PLCell.prodAssoc X.base X'.base P) (𝟙 PLCell.circle)
      (((s, s'), t) : ((X.base.prod X'.base).prod P).Idx)
      r).trans (Prod.ext (PLCell.prodAssoc_idxIso_apply_mk s s' t) hc)
  rw [PLCell.Iso.orientationEquiv_congr (prodCellAssocBaseIso_def X X' P) _
      (by rw [← prodCellAssocBaseIso_def, prodCellAssocBaseIso_idxIso_apply_mk]),
    PLCell.Iso.orientationEquiv_comp (PLCell.prodRightComm (X.base.prod X'.base) PLCell.circle P)
      (PLCell.Iso.prod (PLCell.prodAssoc X.base X'.base P) (𝟙 PLCell.circle))
      (PLCell.prodRightComm_idxIso_apply_mk ((s, s') : (X.base.prod X'.base).Idx) r t) h₂,
    LinearEquiv.trans_apply, PLCell.orientationEquiv_prodRightComm_orientationProd_tmul,
    map_zsmul,
    PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _
      (PLCell.prodAssoc_idxIso_apply_mk s s' t) hc,
    PLCell.Iso.orientationEquiv_id, LinearEquiv.refl_apply,
    PLCell.orientationEquiv_prodAssoc_orientationProd_tmul,
    show PLCell.circle.dim r * P.dim t = P.dim t by rw [PLCell.circle_dim, one_mul]]

/-- **Product orientations along `prodCellRightCommBaseIso`.** For orientations `z`, `v`, `z'`, `w`
of strata `s` of `X.base`, `t` of `P`, `s'` of `X'.base` and `r` of the model circle, the
transport along `prodCellRightCommBaseIso X X' P` of the product orientation `((z ⊗ v) ⊗ z') ⊗ w`
of `(((s, t), s'), r)` (`PLCell.orientationProd`, three times) is the product orientation
`((z ⊗ z') ⊗ w) ⊗ v` of `(((s, s'), r), t)`, with the sign
`(-1) ^ (P.dim t * (X'.base.dim s' + 1))`: `v` passes `z'` and then the circle coordinate, which
has dimension `1`. -/
theorem orientationEquiv_prodCellRightCommBaseIso_orientationProd_tmul (s : X.base.Idx)
    (t : P.Idx) (s' : X'.base.Idx) (r : PLCell.circle.Idx) (z : X.base.orientation s)
    (v : P.orientation t) (z' : X'.base.orientation s') (w : PLCell.circle.orientation r) :
    (prodCellRightCommBaseIso X X' P).orientationEquiv
        (prodCellRightCommBaseIso_idxIso_apply_mk X X' P s t s' r)
        (((X.base.prod P).prod X'.base).orientationProd PLCell.circle ((s, t), s') r
          ((X.base.prod P).orientationProd X'.base (s, t) s'
            (X.base.orientationProd P s t (z ⊗ₜ v) ⊗ₜ z') ⊗ₜ w)) =
      (-1 : ℤ) ^ (P.dim t * (X'.base.dim s' + 1)) •
        ((X.base.prod X'.base).prod PLCell.circle).orientationProd P ((s, s'), r) t
          ((X.base.prod X'.base).orientationProd PLCell.circle (s, s') r
            (X.base.orientationProd X'.base s s' (z ⊗ₜ z') ⊗ₜ w) ⊗ₜ v) := by
  have hc := PLCell.id_idxIso_apply PLCell.circle r
  have h₁ : (PLCell.Iso.prod (PLCell.prodRightComm X.base P X'.base) (𝟙 PLCell.circle)).idxIso
      ((((s, t), s') : ((X.base.prod P).prod X'.base).Idx), r) =
        (((((s, s') : (X.base.prod X'.base).Idx), t) : ((X.base.prod X'.base).prod P).Idx), r) :=
    (PLCell.Iso.prod_idxIso_apply_mk (PLCell.prodRightComm X.base P X'.base) (𝟙 PLCell.circle)
      (((s, t), s') : ((X.base.prod P).prod X'.base).Idx) r).trans
      (Prod.ext (PLCell.prodRightComm_idxIso_apply_mk s t s') hc)
  rw [PLCell.Iso.orientationEquiv_congr (prodCellRightCommBaseIso_def X X' P) _
      (by rw [← prodCellRightCommBaseIso_def, prodCellRightCommBaseIso_idxIso_apply_mk]),
    PLCell.Iso.orientationEquiv_comp
      (PLCell.Iso.prod (PLCell.prodRightComm X.base P X'.base) (𝟙 PLCell.circle))
      (PLCell.prodRightComm (X.base.prod X'.base) P PLCell.circle) h₁
      (PLCell.prodRightComm_idxIso_apply_mk (X := X.base.prod X'.base) (s, s') t r),
    LinearEquiv.trans_apply,
    PLCell.Iso.orientationEquiv_prod_orientationProd_tmul _ _
      (PLCell.prodRightComm_idxIso_apply_mk s t s') hc,
    PLCell.orientationEquiv_prodRightComm_orientationProd_tmul, PLCell.Iso.orientationEquiv_id,
    LinearEquiv.refl_apply, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
    PLCell.orientationEquiv_prodRightComm_orientationProd_tmul, smul_smul, ← pow_add,
    show P.dim t * X'.base.dim s' + P.dim t * PLCell.circle.dim r =
      P.dim t * (X'.base.dim s' + 1) by rw [PLCell.circle_dim, mul_add, mul_one]]

end Orientation

/-! ### The morphisms of circle cells -/

section Hom

variable [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction Circle Y']
  (X : CircleCell Y) (X' : CircleCell Y') (P : PLCell.{0})

/-- The **mixed associator** of products of circle cells with a cell: the morphism of circle
cells `(X × X') × P ⟶ X × (X' × P)` with the isomorphism of bases
`((n, n', u), p) ↦ ((n, (n', p)), u)` and shift `0`. -/
def prodCellAssoc : (X.prod X').prodCell P ⟶ X.prod (X'.prodCell P) :=
  Hom.ofBaseIso (prodCellAssocBaseIso X X' P) fun p => by
    rw [prodCellAssocBaseIso_apply X X' P p, prod_map_apply, prodCell_map_apply,
      prodCell_map_apply, prod_map_apply]

@[simp]
theorem prodCellAssoc_baseIso :
    Hom.baseIso (prodCellAssoc X X' P) = prodCellAssocBaseIso X X' P :=
  Hom.ofBaseIso_baseIso _ _

@[simp]
theorem prodCellAssoc_shift_apply (p : ((X.prod X').prodCell P).base) :
    Hom.shift (prodCellAssoc X X' P) p = 0 :=
  Hom.ofBaseIso_shift_apply _ _ p

omit [MulAction Circle Y'] in
/-- `prodCellAssocBaseIso_apply` at the bases of the circle cells, which is how `simp` leaves
`Hom.baseIso (prodCellAssoc X X' P) p` after `prodCellAssoc_baseIso`. The index of `simp` keeps the
type of the point, so `prodCellAssocBaseIso_apply` does not apply there. -/
@[simp]
theorem prodCellAssocBaseIso_apply' (p : ((X.prod X').prodCell P).base) :
    ConcreteCategory.hom (X := ((X.prod X').prodCell P).base) (Y := (X.prod (X'.prodCell P)).base)
        (prodCellAssocBaseIso X X' P) p =
      (((p.1.1.1, (p.1.1.2, p.2)), p.1.2) : (X.prod (X'.prodCell P)).base) :=
  prodCellAssocBaseIso_apply X X' P p

omit [MulAction Circle Y'] in
/-- `inv_prodCellAssocBaseIso_apply` at the bases of the circle cells, which is how `simp` leaves
`Hom.baseIso (inv (prodCellAssoc X X' P)) q`, as for `prodCellAssocBaseIso_apply'`. -/
@[simp]
theorem inv_prodCellAssocBaseIso_apply' (q : (X.prod (X'.prodCell P)).base) :
    ConcreteCategory.hom (X := (X.prod (X'.prodCell P)).base) (Y := ((X.prod X').prodCell P).base)
        (inv (prodCellAssocBaseIso X X' P)) q =
      ((((q.1.1, q.1.2.1), q.2), q.1.2.2) : ((X.prod X').prodCell P).base) :=
  inv_prodCellAssocBaseIso_apply X X' P q

/-- The mixed associator of circle cells is compatible with the isomorphisms of total cells and
the associator of products of cells: on total cells, both ways from the total cell of
`(X × X') × P` to `X.total × (X'.total × P)` send `(((n, n', u), p), w)` to
`((n, u + w), ((n', w), p))`. -/
@[reassoc]
theorem prodCellAssoc_totalIso_comp_prodTotalIso :
    Hom.totalIso (prodCellAssoc X X' P) ≫ X.prodTotalIso (X'.prodCell P) ≫
        PLCell.Iso.prod (𝟙 X.total) (X'.prodCellTotalIso P) =
      (X.prod X').prodCellTotalIso P ≫ PLCell.Iso.prod (X.prodTotalIso X') (𝟙 P) ≫
        PLCell.prodAssoc X.total X'.total P :=
  ConcreteCategory.hom_ext _ _ fun (q : ((X.prod X').prodCell P).total) => by
    simp [Hom.totalIso_apply]

/-- The **mixed interchange** of products of circle cells with a cell: the morphism of circle
cells `(X × P) × X' ⟶ (X × X') × P` with the isomorphism of bases
`(((n, p), n'), u) ↦ (((n, n'), u), p)` and shift `0`. -/
def prodCellRightComm : (X.prodCell P).prod X' ⟶ (X.prod X').prodCell P :=
  Hom.ofBaseIso (prodCellRightCommBaseIso X X' P) fun p => by
    rw [prodCellRightCommBaseIso_apply X X' P p, prodCell_map_apply, prod_map_apply,
      prod_map_apply, prodCell_map_apply]

@[simp]
theorem prodCellRightComm_baseIso :
    Hom.baseIso (prodCellRightComm X X' P) = prodCellRightCommBaseIso X X' P :=
  Hom.ofBaseIso_baseIso _ _

@[simp]
theorem prodCellRightComm_shift_apply (p : ((X.prodCell P).prod X').base) :
    Hom.shift (prodCellRightComm X X' P) p = 0 :=
  Hom.ofBaseIso_shift_apply _ _ p

omit [MulAction Circle Y'] in
/-- `prodCellRightCommBaseIso_apply` at the bases of the circle cells, which is how `simp` leaves
`Hom.baseIso (prodCellRightComm X X' P) p` after `prodCellRightComm_baseIso`, as for
`prodCellAssocBaseIso_apply'`. -/
@[simp]
theorem prodCellRightCommBaseIso_apply' (p : ((X.prodCell P).prod X').base) :
    ConcreteCategory.hom (X := ((X.prodCell P).prod X').base) (Y := ((X.prod X').prodCell P).base)
        (prodCellRightCommBaseIso X X' P) p =
      ((((p.1.1.1, p.1.2), p.2), p.1.1.2) : ((X.prod X').prodCell P).base) :=
  prodCellRightCommBaseIso_apply X X' P p

omit [MulAction Circle Y'] in
/-- `inv_prodCellRightCommBaseIso_apply` at the bases of the circle cells, which is how `simp`
leaves `Hom.baseIso (inv (prodCellRightComm X X' P)) q`, as for `prodCellAssocBaseIso_apply'`. -/
@[simp]
theorem inv_prodCellRightCommBaseIso_apply' (q : ((X.prod X').prodCell P).base) :
    ConcreteCategory.hom (X := ((X.prod X').prodCell P).base) (Y := ((X.prodCell P).prod X').base)
        (inv (prodCellRightCommBaseIso X X' P)) q =
      ((((q.1.1.1, q.2), q.1.1.2), q.1.2) : ((X.prodCell P).prod X').base) :=
  inv_prodCellRightCommBaseIso_apply X X' P q

/-- The mixed interchange of circle cells is compatible with the isomorphisms of total cells and
the interchange of products of cells: on total cells, both ways from the total cell of
`(X × P) × X'` to `(X.total × X'.total) × P` send `((((n, p), n'), u), w)` to
`(((n, u + w), (n', w)), p)`. -/
@[reassoc]
theorem prodCellRightComm_totalIso_comp_prodCellTotalIso :
    Hom.totalIso (prodCellRightComm X X' P) ≫ (X.prod X').prodCellTotalIso P ≫
        PLCell.Iso.prod (X.prodTotalIso X') (𝟙 P) =
      (X.prodCell P).prodTotalIso X' ≫ PLCell.Iso.prod (X.prodCellTotalIso P) (𝟙 X'.total) ≫
        PLCell.prodRightComm X.total P X'.total :=
  ConcreteCategory.hom_ext _ _ fun (q : ((X.prodCell P).prod X').total) => by
    simp [Hom.totalIso_apply]

end Hom

end CircleCell

end SymplecticGeometry

end

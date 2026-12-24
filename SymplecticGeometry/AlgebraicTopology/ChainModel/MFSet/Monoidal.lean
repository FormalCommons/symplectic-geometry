/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Prod.Unit
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod

/-!
# MF-sets form a symmetric monoidal category

The MF-set of the point `SymplecticGeometry.MFSet.point` has one index, whose cell is the
standard `0`-simplex `PLCell.simplex 0`; its only face is identified with it through
`PLCell.simplexFaceIso 0`. It is a unit for the product of MF-sets: the left unitor
`SymplecticGeometry.MFSet.pointProd Y : point.prod Y ≅ Y` acts on indices by the second
projection and on cells by the unitor `PLCell.simplexZeroProd`, and the right unitor
`SymplecticGeometry.MFSet.prodPoint Y : Y.prod point ≅ Y` by the first projection and
`PLCell.prodSimplexZero`. Their compatibility with the face identifications comes from
`PLCell.simplexZeroProd_face_comp_eqToHom` and `PLCell.prodSimplexZero_face_comp_eqToHom`, and
their naturality and the triangle identity from those of the unitors of cells.

With the product `MFSet.prod`, the product of morphisms `MFSet.prodMap`, the associator
`MFSet.prodAssoc` and the symmetry `MFSet.prodComm`, these make MF-sets a symmetric monoidal
category (`SymplecticGeometry.MFSet.instMonoidalCategory`,
`SymplecticGeometry.MFSet.instSymmetricCategory`). The simp lemmas `tensorObj_eq`,
`tensorHom_eq`, `whiskerLeft_eq`, `whiskerRight_eq`, `tensorUnit_eq`, `associator_eq`,
`leftUnitor_eq`, `rightUnitor_eq` and `braiding_eq` unfold the notation of Mathlib's monoidal
categories to these declarations. This is the symmetric monoidal structure on MF-sets of Pardon
[Pardon2016, §8.7.1].

## Main definitions

* `SymplecticGeometry.MFSet.point`: the MF-set of the point.
* `SymplecticGeometry.MFSet.pointProd`, `SymplecticGeometry.MFSet.prodPoint`: the left and the
  right unitors of the product of MF-sets.
* `SymplecticGeometry.MFSet.instMonoidalCategory`,
  `SymplecticGeometry.MFSet.instSymmetricCategory`: MF-sets form a symmetric monoidal category.

## Main results

* `SymplecticGeometry.MFSet.prodMap_comp_pointProd_hom`,
  `SymplecticGeometry.MFSet.prodMap_comp_prodPoint_hom`: naturality of the unitors.
* `SymplecticGeometry.MFSet.prodAssoc_hom_comp_prodMap_pointProd_hom`: the triangle identity.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace SymplecticGeometry

universe u

namespace MFSet

/-! ### The MF-set of the point -/

/-- The **MF-set of the point**: one index, whose cell is the standard `0`-simplex
`PLCell.simplex 0`, and whose only face is identified with it by `PLCell.simplexFaceIso 0`.

As for `SymplecticGeometry.MFSet.prod`, the body is exposed and `implicit_reducible`, so that its
cell unfolds to `PLCell.simplex 0` when implicit arguments are unified. -/
@[expose, implicit_reducible]
def point : MFSet.{u} where
  ι := PUnit.{u + 1}
  cell _ := PLCell.simplex.{u} 0
  faceIdx _ _ := PUnit.unit
  faceIso _ s := PLCell.simplexFaceIso 0 s ≫ eqToHom (congrArg PLCell.simplex
    ((PLCell.simplex_dim s).symm.trans
      ((congrArg _ (Subsingleton.elim s ⊤)).trans PLCell.simplex_dim_top)))
  faceIdx_top _ := rfl
  -- Isomorphisms of cells into the point are determined by their maps of points.
  faceIso_top _ := ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
  faceIdx_faceIdx _ _ _ := rfl
  faceIso_faceIso _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _

/-- The indices of the MF-set of the point are the elements of `PUnit`. -/
@[simp]
theorem point_ι : point.{u}.ι = PUnit.{u + 1} :=
  (rfl)

/-- The cell of the MF-set of the point is the standard `0`-simplex. -/
@[simp]
theorem point_cell (i : point.{u}.ι) : point.cell i = PLCell.simplex.{u} 0 :=
  (rfl)

/-- The face of the point has the only index of the point. -/
@[simp]
theorem point_faceIdx (i : point.{u}.ι) (s : (PLCell.simplex.{u} 0).Idx) :
    point.faceIdx i s = PUnit.unit :=
  (rfl)

/-- The face of the point is identified with the point by `PLCell.simplexFaceIso 0`. -/
@[simp]
theorem point_faceIso (i : point.{u}.ι) (s : (PLCell.simplex.{u} 0).Idx) :
    point.faceIso i s = PLCell.simplexFaceIso 0 s ≫ eqToHom (congrArg PLCell.simplex
      ((PLCell.simplex_dim s).symm.trans
        ((congrArg _ (Subsingleton.elim s ⊤)).trans PLCell.simplex_dim_top))) :=
  (rfl)

/-! ### The left unitor -/

variable (Y : MFSet.{u})

/-- The left unitor of MF-sets sends face indices to face indices. -/
private theorem pointProd_map_faceIdx (p : point.{u}.ι × Y.ι)
    (s : ((PLCell.simplex.{u} 0).prod (Y.cell p.2)).Idx) :
    ((point.prod Y).faceIdx p s).2 =
      Y.faceIdx p.2 ((PLCell.simplexZeroProd (Y.cell p.2)).idxIso s) :=
  congrArg (Y.faceIdx p.2) (PLCell.simplexZeroProd_idxIso_apply _ s).symm

/-- The left unitor of MF-sets is compatible with the face identifications, by the identity of
the faces of `PLCell.simplexZeroProd` with `PLCell.faceProdIso`
(`PLCell.simplexZeroProd_face_comp_eqToHom`) and the naturality of `PLCell.simplexZeroProd`. -/
private theorem pointProd_faceIso_comp_iso (p : point.{u}.ι × Y.ι)
    (s : ((PLCell.simplex.{u} 0).prod (Y.cell p.2)).Idx) :
    (point.prod Y).faceIso p s ≫ PLCell.simplexZeroProd (Y.cell (Y.faceIdx p.2 s.2)) =
      PLCell.Iso.face (PLCell.simplexZeroProd (Y.cell p.2)) s ≫
        Y.faceIso p.2 ((PLCell.simplexZeroProd (Y.cell p.2)).idxIso s) ≫
        eqToHom (congrArg Y.cell (pointProd_map_faceIdx Y p s).symm) := by
  obtain ⟨s₁, s₂⟩ := s
  obtain rfl : s₁ = ⊤ := Subsingleton.elim _ _
  rw [prod_faceIso, dcongr_arg (Y.faceIso p.2) (PLCell.simplexZeroProd_idxIso_apply (Y.cell p.2)
    ((⊤, s₂) : ((PLCell.simplex.{u} 0).prod (Y.cell p.2)).Idx))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% PLCell.simplexZeroProd_face_comp_eqToHom,
    ← PLCell.id_prod_comp_simplexZeroProd, PLCell.Iso.prod_comp_assoc]
  simp
  -- The two sides differ only by the cell of `p.1` in `point`, which is `PLCell.simplex 0`, and
  -- by the face index `((point.prod Y).faceIdx p _).2`, which is `Y.faceIdx p.2 s₂`, both by
  -- definition but not syntactically.
  rfl

/-- The inverse of the left unitor of MF-sets sends face indices to face indices. -/
private theorem pointProd_symm_map_faceIdx (j : Y.ι) (s : (Y.cell j).Idx) :
    ((PUnit.unit, Y.faceIdx j s) : point.{u}.ι × Y.ι) =
      (point.prod Y).faceIdx (PUnit.unit, j)
        ((inv (PLCell.simplexZeroProd (Y.cell j))).idxIso s) :=
  Prod.ext rfl (congrArg (Y.faceIdx j) (by
    rw [PLCell.inv_idxIso, PLCell.simplexZeroProd_idxIso_symm_apply]))

/-- The inverse of the left unitor of MF-sets is compatible with the face identifications: this
follows from the compatibility of the left unitor through `MFSet.Hom.inv_face_comp_faceIso`. -/
private theorem pointProd_symm_faceIso_comp_iso (j : Y.ι) (s : (Y.cell j).Idx) :
    Y.faceIso j s ≫ inv (PLCell.simplexZeroProd (Y.cell (Y.faceIdx j s))) =
      PLCell.Iso.face (inv (PLCell.simplexZeroProd (Y.cell j))) s ≫
        (point.prod Y).faceIso (PUnit.unit, j)
          ((inv (PLCell.simplexZeroProd (Y.cell j))).idxIso s) ≫
        eqToHom (congrArg (point.prod Y).cell (pointProd_symm_map_faceIdx Y j s).symm) := by
  obtain ⟨t, rfl⟩ := (PLCell.simplexZeroProd (Y.cell j)).idxIso.surjective s
  have h : inv (PLCell.Iso.face (PLCell.simplexZeroProd (Y.cell j)) t) ≫
      (point.prod Y).faceIso (PUnit.unit, j) t =
        Y.faceIso j ((PLCell.simplexZeroProd (Y.cell j)).idxIso t) ≫
          eqToHom (congrArg Y.cell (pointProd_map_faceIdx Y (PUnit.unit, j) t).symm) ≫
          inv (PLCell.simplexZeroProd (Y.cell (Y.faceIdx j t.2))) :=
    Hom.inv_face_comp_faceIso (Y := point.prod Y) (Z := Y)
      ⟨fun p => p.2, fun p => PLCell.simplexZeroProd (Y.cell p.2), pointProd_map_faceIdx Y,
        pointProd_faceIso_comp_iso Y⟩ (PUnit.unit, j) t
  rw [PLCell.Iso.face_inv, dcongr_arg ((point.prod Y).faceIso (PUnit.unit, j))
    (by rw [PLCell.inv_idxIso, OrderIso.symm_apply_apply] :
      (inv (PLCell.simplexZeroProd (Y.cell j))).idxIso
        ((PLCell.simplexZeroProd (Y.cell j)).idxIso t) = t)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h, dcongr_arg (fun k : Y.ι => inv (PLCell.simplexZeroProd (Y.cell k)))
    (pointProd_map_faceIdx Y (PUnit.unit, j) t).symm]
  simp
  -- The two sides differ only by the face index `((point.prod Y).faceIdx _ t).2`, which is
  -- `Y.faceIdx j t.2` by definition (`prod_faceIdx`), but not syntactically.
  rfl

/-- The **left unitor of MF-sets**, `point.prod Y ≅ Y`: its morphism acts on indices by the
second projection and on cells by the left unitors `PLCell.simplexZeroProd` of cells, and its
inverse by `j ↦ (PUnit.unit, j)` and by the inverses of the unitors of cells.

As for `SymplecticGeometry.MFSet.prodAssoc`, the body is exposed and `implicit_reducible`, so that
the isomorphisms of cells at an index unfold to `PLCell.simplexZeroProd` and its inverse when
implicit arguments are unified. -/
@[expose, implicit_reducible]
def pointProd : point.prod Y ≅ Y where
  hom :=
    { map p := p.2
      iso p := PLCell.simplexZeroProd (Y.cell p.2)
      map_faceIdx := by exact pointProd_map_faceIdx Y
      faceIso_comp_iso := by exact pointProd_faceIso_comp_iso Y }
  inv :=
    { map j := (PUnit.unit, j)
      iso j := inv (PLCell.simplexZeroProd (Y.cell j))
      map_faceIdx := by exact pointProd_symm_map_faceIdx Y
      faceIso_comp_iso := by exact pointProd_symm_faceIso_comp_iso Y }
  hom_inv_id := hom_ext (fun _ => rfl) fun (p : point.{u}.ι × Y.ι) => by
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the index reached from `p`
    -- and back is `(PUnit.unit, p.2)`, whose cell agrees with that of `p` by definition.
    rw [comp_iso]
    erw [IsIso.hom_inv_id (PLCell.simplexZeroProd (Y.cell p.2))]
    exact Category.comp_id _
  inv_hom_id := hom_ext (fun _ => rfl) fun (j : Y.ι) => by
    rw [comp_iso]
    erw [IsIso.inv_hom_id (PLCell.simplexZeroProd (Y.cell j))]
    exact Category.comp_id _

/-- The left unitor of MF-sets acts on indices by the second projection. -/
@[simp]
theorem pointProd_hom_map (p : point.{u}.ι × Y.ι) : (pointProd Y).hom.map p = p.2 :=
  (rfl)

/-- The isomorphism of cells of the left unitor of MF-sets at `p` is the left unitor
`PLCell.simplexZeroProd` of the cell of `p.2`. -/
@[simp]
theorem pointProd_hom_iso (p : point.{u}.ι × Y.ι) :
    (pointProd Y).hom.iso p = PLCell.simplexZeroProd (Y.cell p.2) :=
  (rfl)

/-- The inverse of the left unitor of MF-sets sends `j` to `(PUnit.unit, j)`. -/
@[simp]
theorem pointProd_inv_map (j : Y.ι) : (pointProd Y).inv.map j = (PUnit.unit, j) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the left unitor of MF-sets at `j` is the inverse of
the left unitor `PLCell.simplexZeroProd` of the cell of `j`. -/
@[simp]
theorem pointProd_inv_iso (j : Y.ι) :
    (pointProd Y).inv.iso j = inv (PLCell.simplexZeroProd (Y.cell j)) :=
  (rfl)

/-! ### The right unitor -/

/-- The right unitor of MF-sets sends face indices to face indices. -/
private theorem prodPoint_map_faceIdx (p : Y.ι × point.{u}.ι)
    (s : ((Y.cell p.1).prod (PLCell.simplex.{u} 0)).Idx) :
    ((Y.prod point).faceIdx p s).1 =
      Y.faceIdx p.1 ((PLCell.prodSimplexZero (Y.cell p.1)).idxIso s) :=
  congrArg (Y.faceIdx p.1) (PLCell.prodSimplexZero_idxIso_apply _ s).symm

/-- The right unitor of MF-sets is compatible with the face identifications, by the identity of
the faces of `PLCell.prodSimplexZero` with `PLCell.faceProdIso`
(`PLCell.prodSimplexZero_face_comp_eqToHom`) and the naturality of `PLCell.prodSimplexZero`. -/
private theorem prodPoint_faceIso_comp_iso (p : Y.ι × point.{u}.ι)
    (s : ((Y.cell p.1).prod (PLCell.simplex.{u} 0)).Idx) :
    (Y.prod point).faceIso p s ≫ PLCell.prodSimplexZero (Y.cell (Y.faceIdx p.1 s.1)) =
      PLCell.Iso.face (PLCell.prodSimplexZero (Y.cell p.1)) s ≫
        Y.faceIso p.1 ((PLCell.prodSimplexZero (Y.cell p.1)).idxIso s) ≫
        eqToHom (congrArg Y.cell (prodPoint_map_faceIdx Y p s).symm) := by
  obtain ⟨s₁, s₂⟩ := s
  obtain rfl : s₂ = ⊤ := Subsingleton.elim _ _
  rw [prod_faceIso, dcongr_arg (Y.faceIso p.1) (PLCell.prodSimplexZero_idxIso_apply (Y.cell p.1)
    ((s₁, ⊤) : ((Y.cell p.1).prod (PLCell.simplex.{u} 0)).Idx))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% PLCell.prodSimplexZero_face_comp_eqToHom,
    ← PLCell.prod_id_comp_prodSimplexZero, PLCell.Iso.prod_comp_assoc]
  simp
  -- As in `pointProd_faceIso_comp_iso`.
  rfl

/-- The inverse of the right unitor of MF-sets sends face indices to face indices. -/
private theorem prodPoint_symm_map_faceIdx (j : Y.ι) (s : (Y.cell j).Idx) :
    ((Y.faceIdx j s, PUnit.unit) : Y.ι × point.{u}.ι) =
      (Y.prod point).faceIdx (j, PUnit.unit)
        ((inv (PLCell.prodSimplexZero (Y.cell j))).idxIso s) :=
  Prod.ext (congrArg (Y.faceIdx j) (by
    rw [PLCell.inv_idxIso, PLCell.prodSimplexZero_idxIso_symm_apply])) rfl

/-- The inverse of the right unitor of MF-sets is compatible with the face identifications: this
follows from the compatibility of the right unitor through `MFSet.Hom.inv_face_comp_faceIso`. -/
private theorem prodPoint_symm_faceIso_comp_iso (j : Y.ι) (s : (Y.cell j).Idx) :
    Y.faceIso j s ≫ inv (PLCell.prodSimplexZero (Y.cell (Y.faceIdx j s))) =
      PLCell.Iso.face (inv (PLCell.prodSimplexZero (Y.cell j))) s ≫
        (Y.prod point).faceIso (j, PUnit.unit)
          ((inv (PLCell.prodSimplexZero (Y.cell j))).idxIso s) ≫
        eqToHom (congrArg (Y.prod point).cell (prodPoint_symm_map_faceIdx Y j s).symm) := by
  obtain ⟨t, rfl⟩ := (PLCell.prodSimplexZero (Y.cell j)).idxIso.surjective s
  have h : inv (PLCell.Iso.face (PLCell.prodSimplexZero (Y.cell j)) t) ≫
      (Y.prod point).faceIso (j, PUnit.unit) t =
        Y.faceIso j ((PLCell.prodSimplexZero (Y.cell j)).idxIso t) ≫
          eqToHom (congrArg Y.cell (prodPoint_map_faceIdx Y (j, PUnit.unit) t).symm) ≫
          inv (PLCell.prodSimplexZero (Y.cell (Y.faceIdx j t.1))) :=
    Hom.inv_face_comp_faceIso (Y := Y.prod point) (Z := Y)
      ⟨fun p => p.1, fun p => PLCell.prodSimplexZero (Y.cell p.1), prodPoint_map_faceIdx Y,
        prodPoint_faceIso_comp_iso Y⟩ (j, PUnit.unit) t
  rw [PLCell.Iso.face_inv, dcongr_arg ((Y.prod point).faceIso (j, PUnit.unit))
    (by rw [PLCell.inv_idxIso, OrderIso.symm_apply_apply] :
      (inv (PLCell.prodSimplexZero (Y.cell j))).idxIso
        ((PLCell.prodSimplexZero (Y.cell j)).idxIso t) = t)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h, dcongr_arg (fun k : Y.ι => inv (PLCell.prodSimplexZero (Y.cell k)))
    (prodPoint_map_faceIdx Y (j, PUnit.unit) t).symm]
  simp
  -- As in `pointProd_symm_faceIso_comp_iso`.
  rfl

/-- The **right unitor of MF-sets**, `Y.prod point ≅ Y`: its morphism acts on indices by the
first projection and on cells by the right unitors `PLCell.prodSimplexZero` of cells, and its
inverse by `j ↦ (j, PUnit.unit)` and by the inverses of the unitors of cells.

As for `SymplecticGeometry.MFSet.pointProd`, the body is exposed and `implicit_reducible`. -/
@[expose, implicit_reducible]
def prodPoint : Y.prod point ≅ Y where
  hom :=
    { map p := p.1
      iso p := PLCell.prodSimplexZero (Y.cell p.1)
      map_faceIdx := by exact prodPoint_map_faceIdx Y
      faceIso_comp_iso := by exact prodPoint_faceIso_comp_iso Y }
  inv :=
    { map j := (j, PUnit.unit)
      iso j := inv (PLCell.prodSimplexZero (Y.cell j))
      map_faceIdx := by exact prodPoint_symm_map_faceIdx Y
      faceIso_comp_iso := by exact prodPoint_symm_faceIso_comp_iso Y }
  hom_inv_id := hom_ext (fun _ => rfl) fun (p : Y.ι × point.{u}.ι) => by
    -- As in `pointProd`.
    rw [comp_iso]
    erw [IsIso.hom_inv_id (PLCell.prodSimplexZero (Y.cell p.1))]
    exact Category.comp_id _
  inv_hom_id := hom_ext (fun _ => rfl) fun (j : Y.ι) => by
    rw [comp_iso]
    erw [IsIso.inv_hom_id (PLCell.prodSimplexZero (Y.cell j))]
    exact Category.comp_id _

/-- The right unitor of MF-sets acts on indices by the first projection. -/
@[simp]
theorem prodPoint_hom_map (p : Y.ι × point.{u}.ι) : (prodPoint Y).hom.map p = p.1 :=
  (rfl)

/-- The isomorphism of cells of the right unitor of MF-sets at `p` is the right unitor
`PLCell.prodSimplexZero` of the cell of `p.1`. -/
@[simp]
theorem prodPoint_hom_iso (p : Y.ι × point.{u}.ι) :
    (prodPoint Y).hom.iso p = PLCell.prodSimplexZero (Y.cell p.1) :=
  (rfl)

/-- The inverse of the right unitor of MF-sets sends `j` to `(j, PUnit.unit)`. -/
@[simp]
theorem prodPoint_inv_map (j : Y.ι) : (prodPoint Y).inv.map j = (j, PUnit.unit) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the right unitor of MF-sets at `j` is the inverse
of the right unitor `PLCell.prodSimplexZero` of the cell of `j`. -/
@[simp]
theorem prodPoint_inv_iso (j : Y.ι) :
    (prodPoint Y).inv.iso j = inv (PLCell.prodSimplexZero (Y.cell j)) :=
  (rfl)

/-! ### Naturality and the triangle identity -/

variable {Y} {Y' : MFSet.{u}}

/-- **Naturality of the left unitor** of MF-sets: for `f : Y ⟶ Y'`,
`(𝟙 point × f) ≫ λ = λ ≫ f`. -/
@[reassoc]
theorem prodMap_comp_pointProd_hom (f : Y ⟶ Y') :
    prodMap (𝟙 point) f ≫ (pointProd Y').hom = (pointProd Y).hom ≫ f :=
  hom_ext (fun _ => rfl) fun (p : point.{u}.ι × Y.ι) => by
    simp only [comp_iso, prodMap_iso, pointProd_hom_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the cells of the indices
    -- of the two sides agree by definition.
    erw [PLCell.id_prod_comp_simplexZeroProd]
    exact Category.comp_id _

/-- **Naturality of the right unitor** of MF-sets: for `f : Y ⟶ Y'`,
`(f × 𝟙 point) ≫ ρ = ρ ≫ f`. -/
@[reassoc]
theorem prodMap_comp_prodPoint_hom (f : Y ⟶ Y') :
    prodMap f (𝟙 point) ≫ (prodPoint Y').hom = (prodPoint Y).hom ≫ f :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × point.{u}.ι) => by
    simp only [comp_iso, prodMap_iso, prodPoint_hom_iso, id_iso]
    -- As in `prodMap_comp_pointProd_hom`.
    erw [PLCell.prod_id_comp_prodSimplexZero]
    exact Category.comp_id _

variable (Y) (Z : MFSet.{u})

/-- **The triangle identity** for the product of MF-sets: the associator
`(Y × point) × Z ⟶ Y × (point × Z)` followed by the left unitor on the second factor is the
right unitor on the first factor. -/
@[reassoc]
theorem prodAssoc_hom_comp_prodMap_pointProd_hom :
    (prodAssoc Y point Z).hom ≫ prodMap (𝟙 Y) (pointProd Z).hom =
      prodMap (prodPoint Y).hom (𝟙 Z) :=
  hom_ext (fun _ => rfl) fun (p : (Y.ι × point.{u}.ι) × Z.ι) => by
    simp only [comp_iso, prodMap_iso, prodAssoc_hom_iso, pointProd_hom_iso, prodPoint_hom_iso,
      id_iso]
    -- As in `prodMap_comp_pointProd_hom`.
    erw [PLCell.prodAssoc_comp_id_prod_simplexZeroProd]
    exact Category.comp_id _

/-! ### The symmetric monoidal category of MF-sets -/

/-- The data of the monoidal structure on MF-sets: the product `MFSet.prod`, the product of
morphisms `MFSet.prodMap`, the MF-set of the point, the associator and the unitors. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct MFSet.{u} where
  tensorObj := prod
  whiskerLeft Y _ _ g := prodMap (𝟙 Y) g
  whiskerRight f Z := prodMap f (𝟙 Z)
  tensorHom := prodMap
  tensorUnit := point
  associator := prodAssoc
  leftUnitor := pointProd
  rightUnitor := prodPoint

/-- The monoidal product of MF-sets is `MFSet.prod`. -/
@[simp]
theorem tensorObj_eq : Y ⊗ Z = Y.prod Z :=
  (rfl)

/-- The monoidal product of morphisms of MF-sets is `MFSet.prodMap`. -/
@[simp]
theorem tensorHom_eq {Z' : MFSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') : f ⊗ₘ g = prodMap f g :=
  (rfl)

/-- The left whiskering of a morphism of MF-sets is its product with an identity on the left. -/
@[simp]
theorem whiskerLeft_eq {Z' : MFSet.{u}} (g : Z ⟶ Z') : Y ◁ g = prodMap (𝟙 Y) g :=
  (rfl)

variable {Y} in
/-- The right whiskering of a morphism of MF-sets is its product with an identity on the
right. -/
@[simp]
theorem whiskerRight_eq (f : Y ⟶ Y') : f ▷ Z = prodMap f (𝟙 Z) :=
  (rfl)

/-- The monoidal unit of MF-sets is the MF-set of the point. -/
@[simp]
theorem tensorUnit_eq : 𝟙_ MFSet.{u} = point :=
  (rfl)

/-- The associator of the monoidal category of MF-sets is `MFSet.prodAssoc`. -/
@[simp]
theorem associator_eq (W : MFSet.{u}) : α_ Y Z W = prodAssoc Y Z W :=
  (rfl)

/-- The left unitor of the monoidal category of MF-sets is `MFSet.pointProd`. -/
@[simp]
theorem leftUnitor_eq : λ_ Y = pointProd Y :=
  (rfl)

/-- The right unitor of the monoidal category of MF-sets is `MFSet.prodPoint`. -/
@[simp]
theorem rightUnitor_eq : ρ_ Y = prodPoint Y :=
  (rfl)

/-- **MF-sets form a monoidal category** under the product `MFSet.prod`, with the MF-set of the
point as unit. -/
instance instMonoidalCategory : MonoidalCategory MFSet.{u} :=
  .ofTensorHom
    (id_tensorHom_id := prodMap_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (prodMap_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := prodMap_prodMap_comp_prodAssoc_hom)
    (leftUnitor_naturality := prodMap_comp_pointProd_hom)
    (rightUnitor_naturality := prodMap_comp_prodPoint_hom)
    (pentagon := prodAssoc_pentagon)
    (triangle := prodAssoc_hom_comp_prodMap_pointProd_hom)

/-- **MF-sets form a symmetric monoidal category**, with the symmetry `MFSet.prodComm` of the
product as braiding. -/
instance instSymmetricCategory : SymmetricCategory MFSet.{u} where
  braiding := prodComm
  braiding_naturality_right Y _ _ g := prodMap_comp_prodComm_hom (𝟙 Y) g
  braiding_naturality_left f Z := prodMap_comp_prodComm_hom f (𝟙 Z)
  hexagon_forward := prodComm_hexagon_forward
  hexagon_reverse := prodComm_hexagon_reverse
  symmetry := prodComm_hom_comp_prodComm_hom

/-- The braiding of the symmetric monoidal category of MF-sets is `MFSet.prodComm`. -/
@[simp]
theorem braiding_eq : β_ Y Z = prodComm Y Z :=
  (rfl)

end MFSet

end SymplecticGeometry

end

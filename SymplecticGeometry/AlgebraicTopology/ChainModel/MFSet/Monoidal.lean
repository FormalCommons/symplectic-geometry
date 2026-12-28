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
projection and on cells by the unitor `PLCell.simplexZeroProd`; its compatibility with the face
identifications comes from `PLCell.simplexZeroProd_face_comp_eqToHom`, and its inverse is given by
`SymplecticGeometry.MFSet.isoOfEquiv`. The right unitor
`SymplecticGeometry.MFSet.prodPoint Y : Y.prod point ≅ Y` is the symmetry `MFSet.prodComm`
followed by the left unitor; by `PLCell.prodComm_comp_simplexZeroProd`, it acts by the first
projection and `PLCell.prodSimplexZero`. The naturality of the unitors and the triangle identity
come from those of the unitors of cells.

With the product `MFSet.prod`, the product of morphisms `MFSet.prodMap`, the associator
`MFSet.prodAssoc` and the symmetry `MFSet.prodComm`, these make MF-sets a symmetric monoidal
category (`SymplecticGeometry.MFSet.instMonoidalCategory`,
`SymplecticGeometry.MFSet.instSymmetricCategory`). The lemmas `tensorObj_eq`, `tensorHom_eq`,
`whiskerLeft_eq`, `whiskerRight_eq`, `tensorUnit_eq`, `associator_eq`, `leftUnitor_eq`,
`rightUnitor_eq` and `braiding_eq` unfold the notation of Mathlib's monoidal categories to these
declarations, for use with `rw` and `simp only`. They are not simp lemmas: Mathlib's notation is
the simp normal form, so that Mathlib's simp lemmas for monoidal categories, such as
`CategoryTheory.MonoidalCategory.whiskerLeft_rightUnitor`, apply to MF-sets.
In their place, simp lemmas stated in the notation compute the indices and cells of `⊗` and
`𝟙_` (`tensorObj_ι`, `tensorObj_cell`, `tensorObj_faceIdx`, `tensorObj_faceIso`,
`tensorUnit_ι`, `tensorUnit_cell`, `tensorUnit_faceIdx`, `tensorUnit_faceIso`) and the maps of
indices and morphisms of cells of `⊗ₘ`, `◁`, `▷`, `α_`, `λ_`, `ρ_` and `β_`
(`tensorHom_map`, `tensorHom_iso`, `associator_hom_map`, `braiding_inv_iso`, ...), following
Mathlib's `CategoryTheory.tensor_apply` and its neighbours for `Type`. They
match only `MFSet.ι`, `MFSet.cell`, `MFSet.Hom.map` and `MFSet.Hom.iso`, so they leave
Mathlib's coherence lemmas free to apply.
This is the symmetric monoidal structure on MF-sets of Pardon [Pardon2016, §8.7.1].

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

/-- The **left unitor of MF-sets**, `point.prod Y ≅ Y`: its morphism acts on indices by the
second projection and on cells by the left unitors `PLCell.simplexZeroProd` of cells; its
inverse, given by `SymplecticGeometry.MFSet.isoOfEquiv`, acts by `j ↦ (PUnit.unit, j)` and by the
inverses of the unitors of cells.

As for `SymplecticGeometry.MFSet.prodAssoc`, the body is exposed and `implicit_reducible`, so that
the isomorphisms of cells at an index unfold to `PLCell.simplexZeroProd` and its inverse when
implicit arguments are unified. -/
@[expose, implicit_reducible]
def pointProd : point.prod Y ≅ Y :=
  isoOfEquiv
    { map p := p.2
      iso p := PLCell.simplexZeroProd (Y.cell p.2)
      map_faceIdx := by exact pointProd_map_faceIdx Y
      faceIso_comp_iso := by exact pointProd_faceIso_comp_iso Y }
    -- `Equiv.punitProd`, written out, as in `MFSet.prodComm`.
    { toFun p := p.2
      invFun j := (PUnit.unit, j) } fun _ => rfl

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
    (pointProd Y).inv.iso j = inv (PLCell.simplexZeroProd (Y.cell j)) := by
  unfold pointProd
  simp only [isoOfEquiv_inv_iso]
  -- The `eqToHom` is along an equality of cells of `j` and of the image of `(PUnit.unit, j)`,
  -- which is `j` by definition, so it is closed as an identity.
  exact Category.id_comp _

/-- The inverse of the left unitor of MF-sets sends the image of a point `x` of the cell of `p`
under the unitor back to `x`. -/
-- A pre-lemma, so that `simp` uses it before it rewrites the two isomorphisms of cells. The
-- cast of `iso_iso_apply_of_comp_eq_id` is along an equality of cells of indices that agree by
-- definition.
@[simp↓]
theorem pointProd_inv_iso_hom_iso_apply (p : point.{u}.ι × Y.ι) (x : (point.prod Y).cell p) :
    (pointProd Y).inv.iso ((pointProd Y).hom.map p) ((pointProd Y).hom.iso p x) = x :=
  (iso_iso_apply_of_comp_eq_id (pointProd Y).hom_inv_id p x).trans
    ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans (ConcreteCategory.id_apply x))

/-- The left unitor of MF-sets sends the image of a point `x` of the cell of `j` under its inverse
back to `x`. -/
-- A pre-lemma, so that `simp` uses it before it rewrites the two isomorphisms of cells. The
-- cast of `iso_iso_apply_of_comp_eq_id` is along an equality of cells of indices that agree by
-- definition.
@[simp↓]
theorem pointProd_hom_iso_inv_iso_apply (j : Y.ι) (x : Y.cell j) :
    (pointProd Y).hom.iso ((pointProd Y).inv.map j) ((pointProd Y).inv.iso j x) = x :=
  (iso_iso_apply_of_comp_eq_id (pointProd Y).inv_hom_id j x).trans
    ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans (ConcreteCategory.id_apply x))

/-! ### The right unitor -/

/-- The **right unitor of MF-sets**, `Y.prod point ≅ Y`: the symmetry `MFSet.prodComm Y point`
followed by the left unitor `MFSet.pointProd Y`. Its morphism acts on indices by the first
projection and on cells by the right unitors `PLCell.prodSimplexZero` of cells
(`SymplecticGeometry.MFSet.prodPoint_hom_iso`), and its inverse by `j ↦ (j, PUnit.unit)` and by
the inverses of the unitors of cells (`SymplecticGeometry.MFSet.prodPoint_inv_iso`).

As for `SymplecticGeometry.MFSet.pointProd`, the body is exposed and `implicit_reducible`, and
`SymplecticGeometry.MFSet.isoOfEquiv` is given the map of indices and the equivalence written out
(the isomorphisms of cells and the compatibilities are those of the composite), so that the
indices of a round trip reduce when implicit arguments are unified; through `Hom.comp` they do
not. `SymplecticGeometry.MFSet.prodPoint_eq` says that it is the composite. -/
@[expose, implicit_reducible]
def prodPoint : Y.prod point ≅ Y :=
  isoOfEquiv
    { map p := p.1
      iso p := (prodComm Y point ≪≫ pointProd Y).hom.iso p
      map_faceIdx := (prodComm Y point ≪≫ pointProd Y).hom.map_faceIdx
      faceIso_comp_iso := (prodComm Y point ≪≫ pointProd Y).hom.faceIso_comp_iso }
    -- `Equiv.prodPUnit`, written out, as in `MFSet.pointProd`.
    { toFun p := p.1
      invFun j := (j, PUnit.unit) } fun _ => rfl

/-- The right unitor of MF-sets is the symmetry `MFSet.prodComm Y point` followed by the left
unitor `MFSet.pointProd Y`. -/
theorem prodPoint_eq : prodPoint Y = prodComm Y point ≪≫ pointProd Y :=
  Iso.ext (rfl)

/-- The right unitor of MF-sets acts on indices by the first projection. -/
@[simp]
theorem prodPoint_hom_map (p : Y.ι × point.{u}.ι) : (prodPoint Y).hom.map p = p.1 :=
  (rfl)

/-- The isomorphism of cells of the right unitor of MF-sets at `p` is the right unitor
`PLCell.prodSimplexZero` of the cell of `p.1`. -/
@[simp]
theorem prodPoint_hom_iso (p : Y.ι × point.{u}.ι) :
    (prodPoint Y).hom.iso p = PLCell.prodSimplexZero (Y.cell p.1) := by
  -- `change`: the isomorphisms of cells of `prodPoint` are by definition those of the composite
  -- (`prodPoint_eq`), which `rw` and `simp` cannot substitute inside the type of `hom.iso p`.
  change (prodComm Y point ≪≫ pointProd Y).hom.iso p = _
  simp only [Iso.trans_hom, comp_iso, prodComm_hom_iso, pointProd_hom_iso]
  -- `erw`, and `rfl` to close: the cell of the index `((prodComm Y point).hom.map p).2` is
  -- `Y.cell p.1`, and the cell of `p.2` in `point` is `PLCell.simplex 0`, both by definition but
  -- not syntactically.
  erw [PLCell.prodComm_comp_simplexZeroProd]
  rfl

/-- The inverse of the right unitor of MF-sets sends `j` to `(j, PUnit.unit)`. -/
@[simp]
theorem prodPoint_inv_map (j : Y.ι) : (prodPoint Y).inv.map j = (j, PUnit.unit) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the right unitor of MF-sets at `j` is the inverse
of the right unitor `PLCell.prodSimplexZero` of the cell of `j`. -/
@[simp]
theorem prodPoint_inv_iso (j : Y.ι) :
    (prodPoint Y).inv.iso j = inv (PLCell.prodSimplexZero (Y.cell j)) := by
  refine (isoOfEquiv_inv_iso _ _ _ j).trans ?_
  -- The `eqToHom` is along an equality of cells of `j` and of the image of `(j, PUnit.unit)`,
  -- which is `j` by definition, so it is closed as an identity, as in `pointProd_inv_iso`.
  refine (Category.id_comp _).trans ?_
  congr 1
  -- The morphism of cells of the composite at `(j, PUnit.unit)` is, by definition, that of
  -- `prodPoint` there.
  exact prodPoint_hom_iso Y (j, PUnit.unit)

/-- The inverse of the right unitor of MF-sets sends the image of a point `x` of the cell of `p`
under the unitor back to `x`. -/
-- A pre-lemma, so that `simp` uses it before it rewrites the two isomorphisms of cells. The
-- cast of `iso_iso_apply_of_comp_eq_id` is along an equality of cells of indices that agree by
-- definition.
@[simp↓]
theorem prodPoint_inv_iso_hom_iso_apply (p : Y.ι × point.{u}.ι) (x : (Y.prod point).cell p) :
    (prodPoint Y).inv.iso ((prodPoint Y).hom.map p) ((prodPoint Y).hom.iso p x) = x :=
  (iso_iso_apply_of_comp_eq_id (prodPoint Y).hom_inv_id p x).trans
    ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans (ConcreteCategory.id_apply x))

/-- The right unitor of MF-sets sends the image of a point `x` of the cell of `j` under its
inverse back to `x`. -/
-- A pre-lemma, so that `simp` uses it before it rewrites the two isomorphisms of cells. The
-- cast of `iso_iso_apply_of_comp_eq_id` is along an equality of cells of indices that agree by
-- definition.
@[simp↓]
theorem prodPoint_hom_iso_inv_iso_apply (j : Y.ι) (x : Y.cell j) :
    (prodPoint Y).hom.iso ((prodPoint Y).inv.map j) ((prodPoint Y).inv.iso j x) = x :=
  (iso_iso_apply_of_comp_eq_id (prodPoint Y).inv_hom_id j x).trans
    ((ConcreteCategory.congr_hom (eqToHom_refl _ _) x).trans (ConcreteCategory.id_apply x))

/-! ### Naturality and the triangle identity -/

variable {Y} {Y' : MFSet.{u}}

/-- **Naturality of the left unitor** of MF-sets: for `f : Y ⟶ Y'`,
`(𝟙 point × f) ≫ λ = λ ≫ f`. -/
@[reassoc]
theorem prodMap_comp_pointProd_hom (f : Y ⟶ Y') :
    prodMap (𝟙 point) f ≫ (pointProd Y').hom = (pointProd Y).hom ≫ f :=
  hom_hext (fun _ => rfl) fun (p : point.{u}.ι × Y.ι) => heq_of_eq <| by
    simp only [comp_iso, prodMap_iso, pointProd_hom_iso, id_iso]
    -- `exact`, not `rw`, as in `prodMap_id`.
    exact PLCell.id_prod_comp_simplexZeroProd ..

/-- **Naturality of the right unitor** of MF-sets: for `f : Y ⟶ Y'`,
`(f × 𝟙 point) ≫ ρ = ρ ≫ f`. -/
@[reassoc]
theorem prodMap_comp_prodPoint_hom (f : Y ⟶ Y') :
    prodMap f (𝟙 point) ≫ (prodPoint Y').hom = (prodPoint Y).hom ≫ f :=
  hom_hext (fun _ => rfl) fun (p : Y.ι × point.{u}.ι) => heq_of_eq <| by
    simp only [comp_iso, prodMap_iso, prodPoint_hom_iso, id_iso]
    -- As in `prodMap_comp_pointProd_hom`.
    exact PLCell.prod_id_comp_prodSimplexZero ..

variable (Y) (Z : MFSet.{u})

/-- **The triangle identity** for the product of MF-sets: the associator
`(Y × point) × Z ⟶ Y × (point × Z)` followed by the left unitor on the second factor is the
right unitor on the first factor. -/
@[reassoc]
theorem prodAssoc_hom_comp_prodMap_pointProd_hom :
    (prodAssoc Y point Z).hom ≫ prodMap (𝟙 Y) (pointProd Z).hom =
      prodMap (prodPoint Y).hom (𝟙 Z) :=
  hom_hext (fun _ => rfl) fun (p : (Y.ι × point.{u}.ι) × Z.ι) => heq_of_eq <| by
    simp only [comp_iso, prodMap_iso, prodAssoc_hom_iso, pointProd_hom_iso, prodPoint_hom_iso,
      id_iso]
    -- As in `prodMap_comp_pointProd_hom`.
    exact PLCell.prodAssoc_comp_id_prod_simplexZeroProd ..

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
theorem tensorObj_eq : Y ⊗ Z = Y.prod Z :=
  (rfl)

/-- The monoidal product of morphisms of MF-sets is `MFSet.prodMap`. -/
theorem tensorHom_eq {Z' : MFSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') : f ⊗ₘ g = prodMap f g :=
  (rfl)

/-- The left whiskering of a morphism of MF-sets is its product with an identity on the left. -/
theorem whiskerLeft_eq {Z' : MFSet.{u}} (g : Z ⟶ Z') : Y ◁ g = prodMap (𝟙 Y) g :=
  (rfl)

variable {Y} in
/-- The right whiskering of a morphism of MF-sets is its product with an identity on the
right. -/
theorem whiskerRight_eq (f : Y ⟶ Y') : f ▷ Z = prodMap f (𝟙 Z) :=
  (rfl)

/-- The monoidal unit of MF-sets is the MF-set of the point. -/
theorem tensorUnit_eq : 𝟙_ MFSet.{u} = point :=
  (rfl)

/-- The associator of the monoidal category of MF-sets is `MFSet.prodAssoc`. -/
theorem associator_eq (W : MFSet.{u}) : α_ Y Z W = prodAssoc Y Z W :=
  (rfl)

/-- The left unitor of the monoidal category of MF-sets is `MFSet.pointProd`. -/
theorem leftUnitor_eq : λ_ Y = pointProd Y :=
  (rfl)

/-- The right unitor of the monoidal category of MF-sets is `MFSet.prodPoint`. -/
theorem rightUnitor_eq : ρ_ Y = prodPoint Y :=
  (rfl)

/-! ### Simp lemmas stated in the monoidal notation

Each of these holds by definition. They are stated with Mathlib's notation, so that `simp`
computes the indices, cells and morphisms of cells of the monoidal structure without leaving the
simp normal form, in the manner of `CategoryTheory.tensor_apply` for `Type`. -/

/-- The indices of the monoidal product of MF-sets are the pairs of indices. -/
@[simp]
theorem tensorObj_ι : (Y ⊗ Z).ι = (Y.ι × Z.ι) :=
  (rfl)

/-- The cell of `p` in the monoidal product of MF-sets is the product of the cells of `p.1` and
`p.2`. -/
@[simp]
theorem tensorObj_cell (p : Y.ι × Z.ι) : (Y ⊗ Z).cell p = (Y.cell p.1).prod (Z.cell p.2) :=
  (rfl)

/-- In the monoidal product of MF-sets, the face of the cell of `p` at the stratum `s` has the
pair of the face indices of `p.1` at `s.1` and of `p.2` at `s.2`. -/
@[simp]
theorem tensorObj_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y ⊗ Z).faceIdx p s = (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
      Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2) :=
  (rfl)

/-- In the monoidal product of MF-sets, the face of the cell of `p` at the stratum `s` is
identified with the cell of its index by `PLCell.faceProdIso`, followed by the product of the face
identifications of `Y` at `s.1` and of `Z` at `s.2`. -/
@[simp]
theorem tensorObj_faceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y ⊗ Z).faceIso p s =
      (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
        (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :
        ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
          (Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2))) :=
  (rfl)

/-- The indices of the monoidal unit of MF-sets are the elements of `PUnit`. -/
@[simp]
theorem tensorUnit_ι : (𝟙_ MFSet.{u}).ι = PUnit.{u + 1} :=
  (rfl)

/-- The cell of the monoidal unit of MF-sets is the standard `0`-simplex. -/
@[simp]
theorem tensorUnit_cell (i : (𝟙_ MFSet.{u}).ι) : (𝟙_ MFSet.{u}).cell i = PLCell.simplex.{u} 0 :=
  (rfl)

/-- The face of the monoidal unit of MF-sets has the only index of the unit. -/
@[simp]
theorem tensorUnit_faceIdx (i : (𝟙_ MFSet.{u}).ι) (s : (PLCell.simplex.{u} 0).Idx) :
    (𝟙_ MFSet.{u}).faceIdx i s = PUnit.unit :=
  (rfl)

/-- The face of the monoidal unit of MF-sets is identified with the unit by
`PLCell.simplexFaceIso 0`. -/
@[simp]
theorem tensorUnit_faceIso (i : (𝟙_ MFSet.{u}).ι) (s : (PLCell.simplex.{u} 0).Idx) :
    (𝟙_ MFSet.{u}).faceIso i s = PLCell.simplexFaceIso 0 s ≫ eqToHom (congrArg PLCell.simplex
      ((PLCell.simplex_dim s).symm.trans
        ((congrArg _ (Subsingleton.elim s ⊤)).trans PLCell.simplex_dim_top))) :=
  (rfl)

variable {Y Z} in
/-- The monoidal product of morphisms of MF-sets acts on indices componentwise. -/
@[simp]
theorem tensorHom_map {Z' : MFSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (f ⊗ₘ g).map p = (f.map p.1, g.map p.2) :=
  (rfl)

variable {Y Z} in
/-- The isomorphism of cells of the monoidal product of morphisms of MF-sets at `p` is the
product of the isomorphisms of cells of the factors. -/
@[simp]
theorem tensorHom_iso {Z' : MFSet.{u}} (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (f ⊗ₘ g).iso p = (f.iso p.1).prod (g.iso p.2) :=
  (rfl)

variable {Z} in
/-- The left whiskering of a morphism of MF-sets acts on indices by the morphism on the second
component. -/
@[simp]
theorem whiskerLeft_map {Z' : MFSet.{u}} (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (Y ◁ g).map p = (p.1, g.map p.2) :=
  (rfl)

variable {Z} in
/-- The isomorphism of cells of the left whiskering of a morphism of MF-sets at `p` is the
product of the identity of the cell of `p.1` with the isomorphism of cells of the morphism. -/
@[simp]
theorem whiskerLeft_iso {Z' : MFSet.{u}} (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (Y ◁ g).iso p = PLCell.Iso.prod (𝟙 (Y.cell p.1)) (g.iso p.2) :=
  (rfl)

variable {Y} in
/-- The right whiskering of a morphism of MF-sets acts on indices by the morphism on the first
component. -/
@[simp]
theorem whiskerRight_map (f : Y ⟶ Y') (p : Y.ι × Z.ι) : (f ▷ Z).map p = (f.map p.1, p.2) :=
  (rfl)

variable {Y} in
/-- The isomorphism of cells of the right whiskering of a morphism of MF-sets at `p` is the
product of the isomorphism of cells of the morphism with the identity of the cell of `p.2`. -/
@[simp]
theorem whiskerRight_iso (f : Y ⟶ Y') (p : Y.ι × Z.ι) :
    (f ▷ Z).iso p = PLCell.Iso.prod (f.iso p.1) (𝟙 (Z.cell p.2)) :=
  (rfl)

/-- The associator of MF-sets acts on indices by reassociating pairs. -/
@[simp]
theorem associator_hom_map (W : MFSet.{u}) (p : (Y.ι × Z.ι) × W.ι) :
    (α_ Y Z W).hom.map p = (p.1.1, (p.1.2, p.2)) :=
  (rfl)

/-- The isomorphism of cells of the associator of MF-sets at `p` is the associator
`PLCell.prodAssoc` of cells. -/
@[simp]
theorem associator_hom_iso (W : MFSet.{u}) (p : (Y.ι × Z.ι) × W.ι) :
    (α_ Y Z W).hom.iso p = PLCell.prodAssoc (Y.cell p.1.1) (Z.cell p.1.2) (W.cell p.2) :=
  (rfl)

/-- The inverse of the associator of MF-sets acts on indices by reassociating pairs. -/
@[simp]
theorem associator_inv_map (W : MFSet.{u}) (q : Y.ι × (Z.ι × W.ι)) :
    (α_ Y Z W).inv.map q = ((q.1, q.2.1), q.2.2) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the associator of MF-sets at `q` is the inverse
of the associator `PLCell.prodAssoc` of cells. -/
@[simp]
theorem associator_inv_iso (W : MFSet.{u}) (q : Y.ι × (Z.ι × W.ι)) :
    (α_ Y Z W).inv.iso q = inv (PLCell.prodAssoc (Y.cell q.1) (Z.cell q.2.1) (W.cell q.2.2)) :=
  prodAssoc_inv_iso Y Z W q

/-- The inverse of the associator of MF-sets sends the image of a point `x` of the cell of `p`
under the associator back to `x`. -/
-- A pre-lemma, as `MFSet.prodAssoc_inv_iso_hom_iso_apply`, which it is in the notation.
@[simp↓]
theorem associator_inv_iso_hom_iso_apply (W : MFSet.{u}) (p : (Y.ι × Z.ι) × W.ι)
    (x : ((Y ⊗ Z) ⊗ W).cell p) :
    (α_ Y Z W).inv.iso ((α_ Y Z W).hom.map p) ((α_ Y Z W).hom.iso p x) = x :=
  prodAssoc_inv_iso_hom_iso_apply Y Z W p x

/-- The associator of MF-sets sends the image of a point `x` of the cell of `q` under its inverse
back to `x`. -/
-- A pre-lemma, as `MFSet.prodAssoc_hom_iso_inv_iso_apply`, which it is in the notation.
@[simp↓]
theorem associator_hom_iso_inv_iso_apply (W : MFSet.{u}) (q : Y.ι × (Z.ι × W.ι))
    (x : (Y ⊗ (Z ⊗ W)).cell q) :
    (α_ Y Z W).hom.iso ((α_ Y Z W).inv.map q) ((α_ Y Z W).inv.iso q x) = x :=
  prodAssoc_hom_iso_inv_iso_apply Y Z W q x

/-- The left unitor of MF-sets acts on indices by the second projection. -/
@[simp]
theorem leftUnitor_hom_map (p : (𝟙_ MFSet.{u}).ι × Y.ι) : (λ_ Y).hom.map p = p.2 :=
  (rfl)

/-- The isomorphism of cells of the left unitor of MF-sets at `p` is the left unitor
`PLCell.simplexZeroProd` of the cell of `p.2`. -/
@[simp]
theorem leftUnitor_hom_iso (p : (𝟙_ MFSet.{u}).ι × Y.ι) :
    (λ_ Y).hom.iso p = PLCell.simplexZeroProd (Y.cell p.2) :=
  (rfl)

/-- The inverse of the left unitor of MF-sets sends `j` to `(PUnit.unit, j)`. -/
@[simp]
theorem leftUnitor_inv_map (j : Y.ι) : (λ_ Y).inv.map j = (PUnit.unit, j) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the left unitor of MF-sets at `j` is the inverse
of the left unitor `PLCell.simplexZeroProd` of the cell of `j`. -/
@[simp]
theorem leftUnitor_inv_iso (j : Y.ι) :
    (λ_ Y).inv.iso j = inv (PLCell.simplexZeroProd (Y.cell j)) :=
  pointProd_inv_iso Y j

/-- The inverse of the left unitor of MF-sets sends the image of a point `x` of the cell of `p`
under the unitor back to `x`. -/
-- A pre-lemma, as `MFSet.pointProd_inv_iso_hom_iso_apply`, which it is in the notation.
@[simp↓]
theorem leftUnitor_inv_iso_hom_iso_apply (p : (𝟙_ MFSet.{u}).ι × Y.ι)
    (x : (𝟙_ MFSet.{u} ⊗ Y).cell p) :
    (λ_ Y).inv.iso ((λ_ Y).hom.map p) ((λ_ Y).hom.iso p x) = x :=
  pointProd_inv_iso_hom_iso_apply Y p x

/-- The left unitor of MF-sets sends the image of a point `x` of the cell of `j` under its inverse
back to `x`. -/
-- A pre-lemma, as `MFSet.pointProd_hom_iso_inv_iso_apply`, which it is in the notation.
@[simp↓]
theorem leftUnitor_hom_iso_inv_iso_apply (j : Y.ι) (x : Y.cell j) :
    (λ_ Y).hom.iso ((λ_ Y).inv.map j) ((λ_ Y).inv.iso j x) = x :=
  pointProd_hom_iso_inv_iso_apply Y j x

/-- The right unitor of MF-sets acts on indices by the first projection. -/
@[simp]
theorem rightUnitor_hom_map (p : Y.ι × (𝟙_ MFSet.{u}).ι) : (ρ_ Y).hom.map p = p.1 :=
  (rfl)

/-- The isomorphism of cells of the right unitor of MF-sets at `p` is the right unitor
`PLCell.prodSimplexZero` of the cell of `p.1`. -/
@[simp]
theorem rightUnitor_hom_iso (p : Y.ι × (𝟙_ MFSet.{u}).ι) :
    (ρ_ Y).hom.iso p = PLCell.prodSimplexZero (Y.cell p.1) :=
  prodPoint_hom_iso Y p

/-- The inverse of the right unitor of MF-sets sends `j` to `(j, PUnit.unit)`. -/
@[simp]
theorem rightUnitor_inv_map (j : Y.ι) : (ρ_ Y).inv.map j = (j, PUnit.unit) :=
  (rfl)

/-- The isomorphism of cells of the inverse of the right unitor of MF-sets at `j` is the inverse
of the right unitor `PLCell.prodSimplexZero` of the cell of `j`. -/
@[simp]
theorem rightUnitor_inv_iso (j : Y.ι) :
    (ρ_ Y).inv.iso j = inv (PLCell.prodSimplexZero (Y.cell j)) :=
  prodPoint_inv_iso Y j

/-- The inverse of the right unitor of MF-sets sends the image of a point `x` of the cell of `p`
under the unitor back to `x`. -/
-- A pre-lemma, as `MFSet.prodPoint_inv_iso_hom_iso_apply`, which it is in the notation.
@[simp↓]
theorem rightUnitor_inv_iso_hom_iso_apply (p : Y.ι × (𝟙_ MFSet.{u}).ι)
    (x : (Y ⊗ 𝟙_ MFSet.{u}).cell p) :
    (ρ_ Y).inv.iso ((ρ_ Y).hom.map p) ((ρ_ Y).hom.iso p x) = x :=
  prodPoint_inv_iso_hom_iso_apply Y p x

/-- The right unitor of MF-sets sends the image of a point `x` of the cell of `j` under its
inverse back to `x`. -/
-- A pre-lemma, as `MFSet.prodPoint_hom_iso_inv_iso_apply`, which it is in the notation.
@[simp↓]
theorem rightUnitor_hom_iso_inv_iso_apply (j : Y.ι) (x : Y.cell j) :
    (ρ_ Y).hom.iso ((ρ_ Y).inv.map j) ((ρ_ Y).inv.iso j x) = x :=
  prodPoint_hom_iso_inv_iso_apply Y j x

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
theorem braiding_eq : β_ Y Z = prodComm Y Z :=
  (rfl)

/-- The braiding of MF-sets acts on indices by swapping pairs. -/
@[simp]
theorem braiding_hom_map (p : Y.ι × Z.ι) : (β_ Y Z).hom.map p = p.swap :=
  (rfl)

/-- The isomorphism of cells of the braiding of MF-sets at `p` is the symmetry `PLCell.prodComm`
of cells. -/
@[simp]
theorem braiding_hom_iso (p : Y.ι × Z.ι) :
    (β_ Y Z).hom.iso p = PLCell.prodComm (Y.cell p.1) (Z.cell p.2) :=
  (rfl)

/-- The inverse of the braiding of MF-sets acts on indices by swapping pairs. -/
@[simp]
theorem braiding_inv_map (q : Z.ι × Y.ι) : (β_ Y Z).inv.map q = q.swap :=
  (rfl)

/-- The isomorphism of cells of the inverse of the braiding of MF-sets at `q` is the symmetry
`PLCell.prodComm` of cells. -/
@[simp]
theorem braiding_inv_iso (q : Z.ι × Y.ι) :
    (β_ Y Z).inv.iso q = PLCell.prodComm (Z.cell q.1) (Y.cell q.2) :=
  prodComm_inv_iso Y Z q

/-- The inverse of the braiding of MF-sets sends the image of a point `x` of the cell of `p` under
the braiding back to `x`. -/
-- A pre-lemma, as `MFSet.prodComm_inv_iso_hom_iso_apply`, which it is in the notation.
@[simp↓]
theorem braiding_inv_iso_hom_iso_apply (p : Y.ι × Z.ι) (x : (Y ⊗ Z).cell p) :
    (β_ Y Z).inv.iso ((β_ Y Z).hom.map p) ((β_ Y Z).hom.iso p x) = x :=
  prodComm_inv_iso_hom_iso_apply Y Z p x

/-- The braiding of MF-sets sends the image of a point `x` of the cell of `q` under its inverse
back to `x`. -/
-- A pre-lemma, as `MFSet.prodComm_hom_iso_inv_iso_apply`, which it is in the notation.
@[simp↓]
theorem braiding_hom_iso_inv_iso_apply (q : Z.ι × Y.ι) (x : (Z ⊗ Y).cell q) :
    (β_ Y Z).hom.iso ((β_ Y Z).inv.map q) ((β_ Y Z).inv.iso q x) = x :=
  prodComm_hom_iso_inv_iso_apply Y Z q x

/-- The braiding of MF-sets in the other order sends the image of a point `x` of the cell of `p`
under the braiding back to `x`. -/
-- A pre-lemma, as `MFSet.prodComm_hom_iso_prodComm_hom_iso_apply`, which it is in the notation.
@[simp↓]
theorem braiding_hom_iso_braiding_hom_iso_apply (p : Y.ι × Z.ι) (x : (Y ⊗ Z).cell p) :
    (β_ Z Y).hom.iso ((β_ Y Z).hom.map p) ((β_ Y Z).hom.iso p x) = x :=
  prodComm_hom_iso_prodComm_hom_iso_apply Y Z p x

/-! ### Coherence by `simp`

Mathlib's notation is the simp normal form for MF-sets, so Mathlib's simp lemmas for monoidal
categories prove the coherence laws without unfolding to `MFSet.prod` and `MFSet.point`. With the
pre-lemmas such as `braiding_hom_iso_braiding_hom_iso_apply`, `simp` also closes the round trips of
points of cells through the structure isomorphisms. -/

example : Y ◁ (ρ_ Z).hom = (α_ Y Z (𝟙_ MFSet)).inv ≫ (ρ_ (Y ⊗ Z)).hom := by simp

example : Y ◁ (λ_ Z).hom = (α_ Y (𝟙_ MFSet) Z).inv ≫ (ρ_ Y).hom ▷ Z := by simp

example : (β_ Y Z).hom ≫ (β_ Z Y).hom = 𝟙 (Y ⊗ Z) := by simp

example (p : Y.ι × Z.ι) (x : (Y ⊗ Z).cell p) :
    (β_ Z Y).hom.iso _ ((β_ Y Z).hom.iso p x) = x := by simp

example (p : Y.ι × (𝟙_ MFSet.{u}).ι) (x : (Y ⊗ 𝟙_ MFSet.{u}).cell p) :
    (ρ_ Y).inv.iso _ ((ρ_ Y).hom.iso p x) = x := by simp

example (j : Y.ι) (x : Y.cell j) : (prodPoint Y).hom.iso _ ((prodPoint Y).inv.iso j x) = x := by
  simp

end MFSet

end SymplecticGeometry

end

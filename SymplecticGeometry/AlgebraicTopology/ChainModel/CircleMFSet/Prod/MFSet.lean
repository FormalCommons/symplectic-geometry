/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Monoidal

/-!
# The product of a circle MF-set with an MF-set

For a circle MF-set `Y` (`SymplecticGeometry.CircleMFSet`) and an MF-set `M`
(`SymplecticGeometry.MFSet`), the circle MF-set `SymplecticGeometry.CircleMFSet.prodMFSet Y M`
has the space of `Y`, with its circle action, and the product `Y.base.prod M`
(`SymplecticGeometry.MFSet.prod`) as MF-set of bases. Its map at an index `(i, j)` sends
`(n, m)` to `Y.map i n`, so that its circle cell is the product
`SymplecticGeometry.CircleCell.prodCell` of the circle cell of `i` with the cell of `j`
(`SymplecticGeometry.CircleMFSet.prodMFSet_circleCell`). Its face shift at a stratum `s` of the
cell of `(i, j)` is the face shift of `Y` at `s.1`, read on the first factor of the face of the
product cell through `PLCell.faceProdIso`.

A morphism `f : Y ⟶ Y'` of circle MF-sets and a morphism `g : M ⟶ M'` of MF-sets have the product
`SymplecticGeometry.CircleMFSet.prodMFSetMap f g`, with the map of spaces of `f`, the product
`MFSet.prodMap f.base g` of the morphisms of bases, and the shifts of `f` on the first factor. It
preserves identities and composition.

The forgetful functor `SymplecticGeometry.CircleMFSet.forget` turns the product into the product
of MF-sets: `SymplecticGeometry.CircleMFSet.forgetProdMFSetIso Y M` is an isomorphism from
`forget.obj (Y.prodMFSet M)` to `(forget.obj Y).prod M`, the identity on indices, with the
interchange of factors `((n, m), u) ↦ ((n, u), m)`
(`SymplecticGeometry.CircleCell.prodCellTotalIso`) on each cell. It is natural in both factors.

The associator `SymplecticGeometry.CircleMFSet.prodMFSetAssoc Y M M'`, from the product of
`Y.prodMFSet M` with `M'` to `Y.prodMFSet (M.prod M')`, and the right unitor
`SymplecticGeometry.CircleMFSet.prodMFSetPoint Y`, from `Y.prodMFSet MFSet.point` to `Y`, are the
identity on the space of `Y`, with shift `0`, over the associator `MFSet.prodAssoc` and the right
unitor `MFSet.prodPoint` of MF-sets on bases. Their naturality, the pentagon identity and the
triangle identity follow from those of `MFSet.prodAssoc` and `MFSet.prodPoint`, since a morphism
of circle MF-sets is determined by its map of spaces and its morphism of bases
(`SymplecticGeometry.CircleMFSet.hom_ext`). With the compatibility of the right unitor with the
associator (`SymplecticGeometry.CircleMFSet.prodMFSetMap_id_prodPoint_hom`), which follows from
Mathlib's `CategoryTheory.MonoidalCategory.whiskerLeft_rightUnitor` for MF-sets, they make the
product a right action of the monoidal category of MF-sets (`MFSet.instMonoidalCategory`) on
circle MF-sets, in the sense of Mathlib's `CategoryTheory.MonoidalCategory.MonoidalRightAction`
(`SymplecticGeometry.CircleMFSet.instMonoidalRightAction`). Mathlib's associativity isomorphism
of an action runs from `Y ⊙ᵣ (M ⊗ M')` to `(Y ⊙ᵣ M) ⊙ᵣ M'`, so it is the inverse of
`prodMFSetAssoc`. The lemmas `actionObj_eq`, `actionHom_eq`, `actionHomLeft_eq`,
`actionHomRight_eq`, `actionAssocIso_eq` and `actionUnitIso_eq` unfold Mathlib's notation for
the action to these declarations, for use with `rw` and `simp only`. They are not simp lemmas:
Mathlib's notation is the simp normal form, so that Mathlib's simp lemmas for actions, such as
`CategoryTheory.MonoidalCategory.MonoidalRightAction.actionHom_rightUnitor`, apply to this one.
In their place, simp lemmas stated in the notation compute the base, space and map of `⊙ᵣ`
(`actionObj_base`, `actionObj_space`, `actionObj_map_apply`, `actionObj_faceShift_apply`,
`actionObj_circleCell`) and the maps of spaces, morphisms
of bases and shifts of `⊙ᵣₘ`, `⊵ᵣ`, `⊴ᵣ`, `αᵣ` and `ρᵣ` (`actionHom_base`,
`actionAssocIso_hom_base`, `actionUnitIso_inv_shift_apply`, ...); the bases are stated with the
monoidal notation of MF-sets, such as `Y.base ⊗ M`, so that they stay in simp normal form.

The comparison `forgetProdMFSetIso` respects these structure isomorphisms: carried through the
comparisons, the forgetful image of `prodMFSetAssoc Y M M'` is
`MFSet.prodAssoc (forget.obj Y) M M'`
(`SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodAssoc_hom`), and that of
`prodMFSetPoint Y` is `MFSet.prodPoint (forget.obj Y)`
(`SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodPoint_hom`). Both are checked on
the points of the cells, where the interchanges of factors and the reassociations agree.

This is the product of an $S^1$-MF-set with an MF-set of Pardon [Pardon2016, §8.7], for the
trivial circle cells of `CircleMFSet/Basic.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodMFSet`: the product of a circle MF-set with an MF-set.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap`: the product of a morphism of circle MF-sets with
  a morphism of MF-sets.
* `SymplecticGeometry.CircleMFSet.forgetProdMFSetIso`: the comparison of the forgetful functor
  with the product with an MF-set.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc`: the associator.
* `SymplecticGeometry.CircleMFSet.prodMFSetPoint`: the right unitor.
* `SymplecticGeometry.CircleMFSet.instMonoidalRightAction`: MF-sets act on circle MF-sets on the
  right by the product.

## Main results

* `SymplecticGeometry.CircleMFSet.prodMFSet_circleCell`: the circle cell of an index of the
  product is the product of a circle cell with a cell.
* `SymplecticGeometry.CircleMFSet.inv_toMFSet_faceIso_prodMFSet_apply_coe`: the inverse of the face
  identification of total cells of the product, on points.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_id`,
  `SymplecticGeometry.CircleMFSet.prodMFSetMap_comp`: the product of morphisms preserves
  identities and composition.
* `SymplecticGeometry.CircleMFSet.forget_map_prodMFSetMap_comp_forgetProdMFSetIso_hom`: the
  comparison with the forgetful functor is natural in both factors.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom`,
  `SymplecticGeometry.CircleMFSet.prodMFSetMap_comp_prodMFSetPoint_hom`: naturality of the
  associator and of the right unitor.
* `SymplecticGeometry.CircleMFSet.totalIso_cellHom_prodMFSetAssoc_hom_apply`: the associator on
  points of the total cells.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc_pentagon`: the pentagon identity.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc_hom_comp_prodMFSetMap_pointProd_hom`: the triangle
  identity.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_id_prodPoint_hom`: the compatibility of the right
  unitor with the associator.
* `SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodAssoc_hom`,
  `SymplecticGeometry.CircleMFSet.forgetProdMFSetIso_hom_comp_prodPoint_hom`: the comparison with
  the forgetful functor respects the associator and the right unitor.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

universe v

variable (Y : CircleMFSet.{v}) (M : MFSet.{0})

/-! ### The product with an MF-set -/

/-- The **product of a circle MF-set `Y` with an MF-set `M`**: the circle MF-set with the space
of `Y` and its action, the product `Y.base.prod M` as MF-set of bases, the map
`(n, m) ↦ Y.map i n` at the index `(i, j)`, and at a stratum `s` of the cell of `(i, j)` the face
shift of `Y` at `s.1` of the first coordinate of a point, through `PLCell.faceProdIso`.

The body is exposed, and `implicit_reducible`, so that the space of the product is that of `Y`,
with its action, and the points of its cells are pairs. -/
@[expose, implicit_reducible]
def prodMFSet : CircleMFSet.{v} where
  base := Y.base.prod M
  space := Y.space
  hasPrincipalOrbitBundle := Y.hasPrincipalOrbitBundle
  map p := (Y.map p.1).comp ContinuousMap.fst
  faceShift p s x :=
    Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1
  isPLMap_faceShift p s := (Y.isPLMap_faceShift p.1 s.1).comp
    (PLCell.isPLMap_prod_fst.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2)))
  smul_map_faceIso p s x := by
    have h := Y.smul_map_faceIso p.1 s.1
      (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1
    rw [PLCell.faceProdIso_apply] at h ⊢
    rw [MFSet.prod_faceIso_apply]
    exact h

@[simp]
theorem prodMFSet_base : (Y.prodMFSet M).base = Y.base.prod M :=
  (rfl)

@[simp]
theorem prodMFSet_space : (Y.prodMFSet M).space = Y.space :=
  (rfl)

/-- The map of the product of a circle MF-set with an MF-set at `p` sends `(n, m)` to
`Y.map p.1 n`. -/
@[simp]
theorem prodMFSet_map_apply (p : Y.base.ι × M.ι) (x : (Y.base.cell p.1).prod (M.cell p.2)) :
    (Y.prodMFSet M).map p x = Y.map p.1 x.1 :=
  (rfl)

/-- The face shift of the product of a circle MF-set with an MF-set at a stratum `s` of the cell
of `p` is the face shift of `Y` at `s.1`, on the first coordinate of the point through
`PLCell.faceProdIso`. -/
@[simp]
theorem prodMFSet_faceShift_apply (p : Y.base.ι × M.ι)
    (s : ((Y.base.cell p.1).prod (M.cell p.2)).Idx)
    (x : ((Y.base.cell p.1).prod (M.cell p.2)).face s) :
    (Y.prodMFSet M).faceShift p s x =
      Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1 :=
  (rfl)

/-- The circle cell of an index `p` of the product of a circle MF-set with an MF-set is the
product of the circle cell of `p.1` with the cell of `p.2`. -/
@[simp]
theorem prodMFSet_circleCell (p : Y.base.ι × M.ι) :
    (Y.prodMFSet M).circleCell p = (Y.circleCell p.1).prodCell (M.cell p.2) :=
  (rfl)

variable {Y M} in
/-- The inverse of the face identification of the MF-set of total cells of `Y.prodMFSet M` at the
stratum `((s, t), ⊤)` of the total cell of `(i, j)`, on points: a point `((p, q), u)` goes to the
point whose first coordinate and circle coordinate are those of the inverse of the face
identification of total cells of `Y` at `(s, ⊤)` on `(p, u)`, and whose second coordinate is the
inverse of the face identification of `M` at `t` on `q`. -/
theorem inv_toMFSet_faceIso_prodMFSet_apply_coe (i : Y.base.ι) (j : M.ι)
    (s : (Y.base.cell i).Idx) (t : (M.cell j).Idx)
    (x : ((Y.prodMFSet M).circleCell (Y.base.faceIdx i s, M.faceIdx j t)).total) :
    (inv ((Y.prodMFSet M).toMFSet.faceIso (i, j)
        ((((s, t) : ((Y.base.cell i).prod (M.cell j)).Idx), ⊤) :
          _ × PLCell.circle.Idx)) x).val =
      ((((inv (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx))
          ((x.1.1, x.2) : (Y.circleCell (Y.base.faceIdx i s)).total)).val.1,
        (inv (M.faceIso j t) x.1.2).val),
        (inv (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx))
          ((x.1.1, x.2) : (Y.circleCell (Y.base.faceIdx i s)).total)).val.2) :
        ((Y.prodMFSet M).circleCell (i, j)).total) := by
  -- The points of the faces of `Y` and of `M` that the two inverses give.
  set z := inv (Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx))
    ((x.1.1, x.2) : (Y.circleCell (Y.base.faceIdx i s)).total)
  set w := inv (M.faceIso j t) x.1.2
  have hz : Y.toMFSet.faceIso i ((s, ⊤) : _ × PLCell.circle.Idx) z = (x.1.1, x.2) :=
    IsIso.inv_hom_id_apply _ _
  have hw : M.faceIso j t w = x.1.2 := IsIso.inv_hom_id_apply _ _
  rw [toMFSet_faceIso_apply] at hz
  obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 hz
  -- The candidate point of the face of the total cell of `(i, j)` at `((s, t), ⊤)`.
  let y : ((Y.prodMFSet M).circleCell (i, j)).total.face
      ((((s, t) : ((Y.base.cell i).prod (M.cell j)).Idx), ⊤) : _ × PLCell.circle.Idx) :=
    ⟨(((z.val.1, w.val), z.val.2) : ((Y.prodMFSet M).circleCell (i, j)).total),
      PLCell.prod_stratum_le_iff.2 ⟨PLCell.prod_stratum_le_iff.2
        ⟨(PLCell.prod_stratum_le_iff.1 z.property).1, w.property⟩,
        (PLCell.prod_stratum_le_iff.1 z.property).2⟩⟩
  let yb : ((Y.base.cell i).prod (M.cell j)).face
      ((s, t) : ((Y.base.cell i).prod (M.cell j)).Idx) :=
    ⟨y.val.1, (PLCell.prod_stratum_le_iff.1 y.property).1⟩
  have hy : (Y.prodMFSet M).toMFSet.faceIso (i, j) _ y = x := by
    rw [toMFSet_faceIso_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · refine (congrArg Prod.fst
        (MFSet.prod_faceIso_apply (Y := Y.base) (Z := M) (i, j) (s, t) yb)).trans ?_
      exact hz1
    · exact (congrArg Prod.snd
        (MFSet.prod_faceIso_apply (Y := Y.base) (Z := M) (i, j) (s, t) yb)).trans hw
    · refine (congrArg
        (fun a => HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) a y.val.2)
        (prodMFSet_faceShift_apply Y M (i, j) (s, t) yb)).trans ?_
      rw [PLCell.faceProdIso_apply]
      exact hz2
  rw [← hy, IsIso.hom_inv_id_apply]

/-! ### The product of morphisms -/

variable {Y M} {Y' Y'' : CircleMFSet.{v}} {M' M'' : MFSet.{0}}

/-- The **product of a morphism `f : Y ⟶ Y'` of circle MF-sets with a morphism `g : M ⟶ M'` of
MF-sets**: the map of spaces of `f`, the product `MFSet.prodMap f.base g` of the morphisms of
bases, and at the index `p` the shift `(n, m) ↦ f.shift p.1 n`. -/
@[expose]
def prodMFSetMap (f : Y ⟶ Y') (g : M ⟶ M') : Y.prodMFSet M ⟶ Y'.prodMFSet M' where
  spaceMap := (Hom.spaceMap f : C(Y.space, Y'.space))
  spaceMap_smul := (Hom.spaceMap_smul f :)
  base := MFSet.prodMap (Hom.base f) g
  shift p n := Hom.shift f p.1 n.1
  isPLMap_shift p := (Hom.isPLMap_shift f p.1).comp PLCell.isPLMap_prod_fst
  smul_map p n := by
    have h := Hom.smul_map f p.1 n.1
    rw [← PLCell.Iso.fst_prod_apply _ (g.iso p.2)] at h
    simp only [MFSet.prodMap_iso, prodMFSet_map_apply]
    -- The goal is now `h` at the index `((MFSet.prodMap f.base g).map p).1`, which is
    -- `f.base.map p.1` by definition (`MFSet.prodMap_map`); the point depends on that index, so
    -- `rw` cannot replace it.
    exact h

@[simp]
theorem prodMFSetMap_spaceMap (f : Y ⟶ Y') (g : M ⟶ M') :
    Hom.spaceMap (prodMFSetMap f g) = Hom.spaceMap f :=
  (rfl)

@[simp]
theorem prodMFSetMap_base (f : Y ⟶ Y') (g : M ⟶ M') :
    Hom.base (prodMFSetMap f g) = MFSet.prodMap (Hom.base f) g :=
  (rfl)

/-- The shift of the product of morphisms at `p` is the shift of `f` at `p.1` on the first
coordinate. -/
@[simp]
theorem prodMFSetMap_shift_apply (f : Y ⟶ Y') (g : M ⟶ M') (p : Y.base.ι × M.ι)
    (n : (Y.base.cell p.1).prod (M.cell p.2)) :
    Hom.shift (prodMFSetMap f g) p n = Hom.shift f p.1 n.1 :=
  (rfl)

/-- The isomorphism of total cells of the product of morphisms at `p` sends `((n, m), u)` to the
pair of the images `((Hom.base f).iso p.1 n, g.iso p.2 m)`, with the circle coordinate `u` moved
by the shift of `f` at `n`. -/
theorem totalIso_cellHom_prodMFSetMap_apply (f : Y ⟶ Y') (g : M ⟶ M') (p : Y.base.ι × M.ι)
    (n : Y.base.cell p.1) (m : M.cell p.2) (u : AddCircle (1 : ℝ)) :
    CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetMap f g) p) ((n, m), u) =
      ((((Hom.base f).iso p.1 n, g.iso p.2 m), Hom.shift f p.1 n + u) :
        ((Y'.prodMFSet M').circleCell ((Hom.base f).map p.1, g.map p.2)).total) := by
  rw [Hom.totalIso_cellHom_apply]
  exact Prod.ext (PLCell.Iso.hom_prod_apply ((Hom.base f).iso p.1) (g.iso p.2) (n, m))
    (congrArg (· + u) (prodMFSetMap_shift_apply f g p (n, m)))

variable (Y M) in
/-- The product of the identities of a circle MF-set and of an MF-set is the identity of their
product. -/
@[simp]
theorem prodMFSetMap_id : prodMFSetMap (𝟙 Y) (𝟙 M) = 𝟙 (Y.prodMFSet M) :=
  hom_ext (rfl) (MFSet.prodMap_id Y.base M)

/-- The product of morphisms of circle MF-sets with morphisms of MF-sets preserves
composition. -/
@[simp]
theorem prodMFSetMap_comp (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (g : M ⟶ M') (g' : M' ⟶ M'') :
    prodMFSetMap (f ≫ f') (g ≫ g') = prodMFSetMap f g ≫ prodMFSetMap f' g' :=
  hom_ext (rfl) (MFSet.prodMap_comp (Hom.base f) (Hom.base f') g g')

/-! ### The comparison with the forgetful functor -/

variable (Y M) in
/-- The comparison of the forgetful functor with the product sends face indices to face indices:
the interchange `CircleCell.prodCellTotalIso` keeps the strata of the cells of `Y.base` and `M`.
-/
private theorem forgetProdMFSet_map_faceIdx (p : Y.base.ι × M.ι)
    (s : (((Y.prodMFSet M).toMFSet).cell p).Idx) :
    ((Y.prodMFSet M).toMFSet).faceIdx p s =
      (Y.toMFSet.prod M).faceIdx p
        (((Y.circleCell p.1).prodCellTotalIso (M.cell p.2)).idxIso s) := by
  obtain ⟨⟨s₁, s₂⟩, r⟩ := s
  rw [CircleCell.prodCellTotalIso_idxIso_apply_mk]
  -- Both sides are `(Y.base.faceIdx p.1 s₁, M.faceIdx p.2 s₂)` by the definitions of
  -- `CircleMFSet.toMFSet`, `prodMFSet` and `MFSet.prod`.
  rfl

variable (Y M) in
/-- The comparison of the forgetful functor with the product is compatible with the face
identifications, by the faces of `CircleCell.prodCellTotalIso` read through `PLCell.faceProdIso`
(`CircleCell.prodCellTotalIso_face_comp_faceProdIso`), the naturality of `PLCell.prodRightComm`,
and the naturality of the circle shears in their base (`PLCell.circleShear_comp_prod`). -/
private theorem forgetProdMFSet_faceIso_comp_iso (p : Y.base.ι × M.ι)
    (s : (((Y.prodMFSet M).toMFSet).cell p).Idx) :
    ((Y.prodMFSet M).toMFSet).faceIso p s ≫
        (Y.circleCell (((Y.prodMFSet M).toMFSet).faceIdx p s).1).prodCellTotalIso
          (M.cell (((Y.prodMFSet M).toMFSet).faceIdx p s).2) =
      PLCell.Iso.face ((Y.circleCell p.1).prodCellTotalIso (M.cell p.2)) s ≫
        (Y.toMFSet.prod M).faceIso p
          (((Y.circleCell p.1).prodCellTotalIso (M.cell p.2)).idxIso s) ≫
        eqToHom (congrArg (Y.toMFSet.prod M).cell
          (forgetProdMFSet_map_faceIdx Y M p s).symm) := by
  obtain ⟨⟨s₁, s₂⟩, r⟩ := s
  obtain rfl : r = ⊤ := Subsingleton.elim _ _
  rw [dcongr_arg ((Y.toMFSet.prod M).faceIso p)
    (CircleCell.prodCellTotalIso_idxIso_apply_mk (Y.circleCell p.1) (M.cell p.2) s₁ s₂ ⊤)]
  simp only [Category.assoc, eqToHom_trans, toMFSet_faceIso,
    MFSet.circleShearFaceIso_def, PLCell.circleShearProd_def, MFSet.prod_faceIso, eqToHom_refl,
    Category.id_comp, Category.comp_id, PLCell.faceProdCircleIso_def]
  rw [← Category.id_comp (M.faceIso p.2 s₂), PLCell.Iso.prod_comp]
  -- `erw`: the cell `Y.toMFSet.cell p.1` is the total cell of `Y.circleCell p.1` by definition.
  erw [CircleCell.prodCellTotalIso_face_comp_faceProdIso_assoc]
  rw [← Category.id_comp (M.faceIso p.2 s₂), ← Category.id_comp (M.faceIso p.2 s₂),
    PLCell.Iso.prod_comp, PLCell.Iso.prod_comp, ← PLCell.prod_prod_comp_prodRightComm_assoc]
  -- `erw`: the two identities name the faces of `Y.base.cell p.1` and of the base of
  -- `Y.circleCell p.1`, which are the same cell by definition.
  erw [PLCell.Iso.prod_id]
  rw [← PLCell.circleShear_comp_prodRightComm_assoc]
  rw [← PLCell.prod_prod_comp_prodRightComm]
  -- `erw`, with the arguments given: the base of `Y.circleCell j` is `Y.base.cell j` by
  -- definition, and `rw` cannot find the circle cell from it.
  erw [← CircleCell.prodCellTotalIso_def (Y.circleCell (Y.base.faceIdx p.1 s₁))
    (M.cell (M.faceIdx p.2 s₂))]
  rw [← PLCell.Iso.id_prod_comp_prod_id_assoc]
  -- `erw`: the target of `PLCell.faceProdIso` names the base of `Y.circleCell p.1`, and the shear
  -- names `Y.base.cell p.1`, which is the same cell by definition.
  erw [← PLCell.circleShear_comp_prod_assoc]
  rw [PLCell.Iso.prod_comp_assoc, Category.id_comp]
  -- The sides differ only by the face identification of `(Y.prodMFSet M).base`, which is that of
  -- `Y.base.prod M` (`MFSet.prod_faceIso`), and by the face shift of the product
  -- (`prodMFSet_faceShift_apply`) in the shear, both by definition; `rw` cannot reach them in the
  -- types of the composites.
  rfl


variable (Y M) in
/-- The **comparison of the forgetful functor with the product with an MF-set**: the isomorphism
of MF-sets `forget.obj (Y.prodMFSet M) ≅ (forget.obj Y).prod M`, which is the identity on
indices and, at the index `p`, the isomorphism `CircleCell.prodCellTotalIso`,
`((n, m), u) ↦ ((n, u), m)`, from the total cell of the product of the circle cell of `p.1` with
the cell of `p.2` to the product of the total cell of `p.1` with the cell of `p.2`. -/
@[expose, implicit_reducible]
def forgetProdMFSetIso : forget.obj (Y.prodMFSet M) ≅ (forget.obj Y).prod M :=
  MFSet.isoOfEquiv
    { map p := p
      iso p := (Y.circleCell p.1).prodCellTotalIso (M.cell p.2)
      map_faceIdx := by exact forgetProdMFSet_map_faceIdx Y M
      faceIso_comp_iso := by exact forgetProdMFSet_faceIso_comp_iso Y M }
    (Equiv.refl _) fun _ => rfl

variable (Y M) in
/-- The comparison of the forgetful functor with the product with an MF-set is the identity on
indices. -/
@[simp]
theorem forgetProdMFSetIso_hom_map (p : Y.base.ι × M.ι) :
    (forgetProdMFSetIso Y M).hom.map p = p :=
  (rfl)

variable (Y M) in
/-- The isomorphism of cells at `p` of the comparison of the forgetful functor with the product
with an MF-set is `CircleCell.prodCellTotalIso`. -/
@[simp]
theorem forgetProdMFSetIso_hom_iso (p : Y.base.ι × M.ι) :
    (forgetProdMFSetIso Y M).hom.iso p = (Y.circleCell p.1).prodCellTotalIso (M.cell p.2) :=
  (rfl)

variable (Y M) in
/-- The inverse of the comparison of the forgetful functor with the product with an MF-set is the
identity on indices. -/
@[simp]
theorem forgetProdMFSetIso_inv_map (p : Y.base.ι × M.ι) :
    (forgetProdMFSetIso Y M).inv.map p = p :=
  (rfl)

variable (Y M) in
/-- The isomorphism of cells at `p` of the inverse of the comparison of the forgetful functor
with the product with an MF-set is the inverse of `CircleCell.prodCellTotalIso`. -/
@[simp]
theorem forgetProdMFSetIso_inv_iso (p : Y.base.ι × M.ι) :
    (forgetProdMFSetIso Y M).inv.iso p = inv ((Y.circleCell p.1).prodCellTotalIso (M.cell p.2)) :=
  -- `MFSet.isoOfEquiv_inv_iso`, whose `eqToHom` is along an equality of cells of the same index.
  Category.id_comp _

/-- The step of `forget_map_prodMFSetMap_comp_forgetProdMFSetIso_hom` at an index `p`: the shear
of the total cell by the shift of `f` and the naturality of `CircleCell.prodCellTotalIso`. -/
private theorem prodMFSetMap_toMFSet_iso_comp_prodCellTotalIso (f : Y ⟶ Y') (g : M ⟶ M')
    (p : Y.base.ι × M.ι) :
    (Hom.toMFSet (prodMFSetMap f g)).iso p ≫
        (Y'.circleCell ((Hom.base f).map p.1)).prodCellTotalIso (M'.cell (g.map p.2)) =
      (Y.circleCell p.1).prodCellTotalIso (M.cell p.2) ≫
        (CircleCell.Hom.totalIso (Hom.cellHom f p.1)).prod (g.iso p.2) := by
  have h := CircleCell.circleShear_comp_prodCellTotalIso_assoc (X := Y.circleCell p.1)
    (M.cell p.2) (Hom.isPLMap_shift f p.1)
    (PLCell.Iso.prod (PLCell.Iso.prod ((Hom.base f).iso p.1) (𝟙 PLCell.circle)) (g.iso p.2))
  rw [← CircleCell.prod_prod_comp_prodCellTotalIso (X' := Y'.circleCell ((Hom.base f).map p.1)),
    ← PLCell.Iso.prod_comp, Category.id_comp] at h
  rw [Hom.toMFSet_iso]
  simp only [CircleCell.Hom.totalIso_def, PLCell.circleShearProd_def, Hom.cellHom_baseIso,
    Hom.cellHom_shift]
  -- `h` is the goal with the shift `(n, m) ↦ f.shift p.1 n` (`prodMFSetMap_shift_apply`) and the
  -- isomorphism of bases `MFSet.prodMap_iso` of `prodMFSetMap f g` unfolded; they sit in the
  -- types of the composites, where `rw` cannot reach them.
  exact (Category.assoc _ _ _).trans h

/-- **Naturality of the comparison** of the forgetful functor with the product with an MF-set:
for `f : Y ⟶ Y'` and `g : M ⟶ M'`, the comparison carries the forgetful image of
`prodMFSetMap f g` to `MFSet.prodMap (forget.map f) g`. -/
@[reassoc]
theorem forget_map_prodMFSetMap_comp_forgetProdMFSetIso_hom (f : Y ⟶ Y') (g : M ⟶ M') :
    forget.map (prodMFSetMap f g) ≫ (forgetProdMFSetIso Y' M').hom =
      (forgetProdMFSetIso Y M).hom ≫ MFSet.prodMap (forget.map f) g :=
  MFSet.hom_hext (fun _ => rfl) fun p =>
    heq_of_eq (prodMFSetMap_toMFSet_iso_comp_prodCellTotalIso f g p)

/-! ### The associator -/

variable (Y M M' M'')

/-- The **associator of the product of a circle MF-set with MF-sets**,
`(Y × M) × M' ≅ Y × (M × M')`: both morphisms are the identity on the space of `Y`, have shift
`0`, and are the associator `MFSet.prodAssoc` of the MF-sets of bases and its inverse. -/
-- Exposed so that its maps of indices are those of `MFSet.prodAssoc` by definition, which the
-- statement of `prodMFSetAssoc_hom_base_iso_apply` needs.
@[expose]
def prodMFSetAssoc : (Y.prodMFSet M).prodMFSet M' ≅ Y.prodMFSet (M.prod M') :=
  isoOfBaseIso (Homeomorph.refl _) (fun _ _ => rfl) (MFSet.prodAssoc Y.base M M') fun p n => by
    rw [Homeomorph.refl_apply, id_eq]
    -- Both sides are `Y.map p.1.1 n.1.1`: the maps of the two products send a point to the
    -- image of its first coordinate, and `PLCell.prodAssoc` reassociates the coordinates.
    exact congrArg (fun x => Y.map p.1.1 x.1) (congrFun
      (PLCell.coe_prodAssoc (Y.base.cell p.1.1) (M.cell p.1.2) (M'.cell p.2)) n :)

-- The morphisms are `isoOfBaseIso …`, whose lemmas do not apply here: the spaces and bases given
-- to it do not have the types of the products up to reducible unfolding. These are `rfl`, except
-- the shifts of the inverse, which are `-0` and given by `isoOfBaseIso_inv_shift_apply` as a term.
@[simp]
theorem prodMFSetAssoc_hom_spaceMap :
    Hom.spaceMap (prodMFSetAssoc Y M M').hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_hom_base :
    Hom.base (prodMFSetAssoc Y M M').hom = (MFSet.prodAssoc Y.base M M').hom :=
  (rfl)

-- Stated on points, since `prodMFSetAssoc_hom_base` cannot rewrite inside the dependently typed
-- isomorphisms of cells; a pre-lemma, as `prodBaseProdAssoc_hom_iso_apply` in
-- `CircleMFSet/Prod/MixedAssoc.lean`.
-- The equation is at the type of the right side, as in `prodAssoc_hom_base_iso_apply`.
@[simp↓]
theorem prodMFSetAssoc_hom_base_iso_apply (p : (Y.base.ι × M.ι) × M'.ι)
    (x : ((Y.base.prod M).prod M').cell p) :
    @Eq ((Y.base.prod (M.prod M')).cell ((MFSet.prodAssoc Y.base M M').hom.map p))
      ((Hom.base (prodMFSetAssoc Y M M').hom).iso p x)
      ((MFSet.prodAssoc Y.base M M').hom.iso p x) :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_hom_shift_apply (p : (Y.base.ι × M.ι) × M'.ι)
    (n : ((Y.base.cell p.1.1).prod (M.cell p.1.2)).prod (M'.cell p.2)) :
    Hom.shift (prodMFSetAssoc Y M M').hom p n = 0 :=
  (rfl)

/-- At the index `((i, j), k)`, the isomorphism of total cells of the associator sends the point
`(((a, b), c), u)` to `((a, (b, c)), u)`: its isomorphism of base cells is `PLCell.prodAssoc`, and
its shift is `0`. -/
theorem totalIso_cellHom_prodMFSetAssoc_hom_apply (i : Y.base.ι) (j : M.ι) (k : M'.ι)
    (a : Y.base.cell i) (b : M.cell j) (c : M'.cell k) (u : AddCircle (1 : ℝ)) :
    CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetAssoc Y M M').hom ((i, j), k))
        ((((a, b), c), u) : (((Y.prodMFSet M).prodMFSet M').circleCell ((i, j), k)).total) =
      (((a, (b, c)), u) : ((Y.prodMFSet (M.prod M')).circleCell (i, (j, k))).total) := by
  rw [Hom.totalIso_cellHom_apply]
  exact Prod.ext
    (congrFun (PLCell.coe_prodAssoc (Y.base.cell i) (M.cell j) (M'.cell k)) ((a, b), c))
    ((congrArg (fun s : AddCircle (1 : ℝ) =>
      HAdd.hAdd (α := AddCircle (1 : ℝ)) (β := AddCircle (1 : ℝ)) s u)
        (prodMFSetAssoc_hom_shift_apply Y M M' _ _)).trans (zero_add (M := AddCircle (1 : ℝ)) u))

@[simp]
theorem prodMFSetAssoc_inv_spaceMap :
    Hom.spaceMap (prodMFSetAssoc Y M M').inv = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_inv_base :
    Hom.base (prodMFSetAssoc Y M M').inv = (MFSet.prodAssoc Y.base M M').inv :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_inv_shift_apply (q : Y.base.ι × (M.ι × M'.ι))
    (n : (Y.base.cell q.1).prod ((M.cell q.2.1).prod (M'.cell q.2.2))) :
    Hom.shift (prodMFSetAssoc Y M M').inv q n = 0 :=
  isoOfBaseIso_inv_shift_apply ..

variable {Y M M'}

/-- **Naturality of the associator** of the product of a circle MF-set with MF-sets: for
`f : Y ⟶ Y'`, `g : M ⟶ N` and `h : M' ⟶ N'`, `((f × g) × h) ≫ α = α ≫ (f × (g × h))`. -/
@[reassoc]
theorem prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom {N N' : MFSet.{0}} (f : Y ⟶ Y')
    (g : M ⟶ N) (h : M' ⟶ N') :
    prodMFSetMap (prodMFSetMap f g) h ≫ (prodMFSetAssoc Y' N N').hom =
      (prodMFSetAssoc Y M M').hom ≫ prodMFSetMap f (MFSet.prodMap g h) :=
  hom_ext (rfl) (by
    simp only [comp_base, prodMFSetMap_base, prodMFSetAssoc_hom_base]
    exact MFSet.prodMap_prodMap_comp_prodAssoc_hom (Hom.base f) g h)

variable (Y M M')

/-- **The pentagon identity** for the associator of the product of a circle MF-set with
MF-sets, from `((Y × M) × M') × M''` to `Y × (M × (M' × M''))`, with the associator
`MFSet.prodAssoc` where two MF-sets are reassociated. -/
@[reassoc]
theorem prodMFSetAssoc_pentagon :
    prodMFSetMap (prodMFSetAssoc Y M M').hom (𝟙 M'') ≫ (prodMFSetAssoc Y (M.prod M') M'').hom ≫
        prodMFSetMap (𝟙 Y) (MFSet.prodAssoc M M' M'').hom =
      (prodMFSetAssoc (Y.prodMFSet M) M' M'').hom ≫ (prodMFSetAssoc Y M (M'.prod M'')).hom :=
  hom_ext (rfl) (by
    simp only [comp_base, prodMFSetMap_base, prodMFSetAssoc_hom_base, id_base]
    exact MFSet.prodAssoc_pentagon Y.base M M' M'')

/-! ### The right unitor -/

/-- The **right unitor of the product of a circle MF-set with MF-sets**,
`Y × MFSet.point ≅ Y`: both morphisms are the identity on the space of `Y`, have shift `0`, and
are the right unitor `MFSet.prodPoint` of the MF-set of bases and its inverse. -/
def prodMFSetPoint : Y.prodMFSet MFSet.point ≅ Y :=
  isoOfBaseIso (Homeomorph.refl _) (fun _ _ => rfl) (MFSet.prodPoint Y.base) fun p n => by
    rw [Homeomorph.refl_apply, id_eq, MFSet.prodPoint_hom_iso]
    -- Both sides are `Y.map p.1 n.1`: the index `(MFSet.prodPoint Y.base).hom.map p` is `p.1`
    -- by definition (`MFSet.prodPoint_hom_map`), and `PLCell.prodSimplexZero` is the first
    -- projection; the point depends on the index, so `rw` cannot replace it.
    exact congrArg (Y.map p.1) (congrFun (PLCell.coe_prodSimplexZero (Y.base.cell p.1)) n :)

-- The morphisms are `isoOfBaseIso …`, whose lemmas do not apply here: the spaces and bases given
-- to it do not have the types of the products up to reducible unfolding. These are `rfl`, except
-- the shifts of the inverse, which are `-0` and given by `isoOfBaseIso_inv_shift_apply` as a term.
@[simp]
theorem prodMFSetPoint_hom_spaceMap :
    Hom.spaceMap (prodMFSetPoint Y).hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetPoint_hom_base :
    Hom.base (prodMFSetPoint Y).hom = (MFSet.prodPoint Y.base).hom :=
  (rfl)

@[simp]
theorem prodMFSetPoint_hom_shift_apply (p : Y.base.ι × MFSet.point.{0}.ι)
    (n : (Y.base.cell p.1).prod (MFSet.point.cell p.2)) :
    Hom.shift (prodMFSetPoint Y).hom p n = 0 :=
  (rfl)

@[simp]
theorem prodMFSetPoint_inv_spaceMap :
    Hom.spaceMap (prodMFSetPoint Y).inv = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetPoint_inv_base :
    Hom.base (prodMFSetPoint Y).inv = (MFSet.prodPoint Y.base).inv :=
  (rfl)

@[simp]
theorem prodMFSetPoint_inv_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (prodMFSetPoint Y).inv i n = 0 :=
  isoOfBaseIso_inv_shift_apply ..

variable {Y}

/-- **Naturality of the right unitor** of the product of a circle MF-set with MF-sets: for
`f : Y ⟶ Y'`, `(f × 𝟙 point) ≫ ρ = ρ ≫ f`. -/
@[reassoc]
theorem prodMFSetMap_comp_prodMFSetPoint_hom (f : Y ⟶ Y') :
    prodMFSetMap f (𝟙 MFSet.point) ≫ (prodMFSetPoint Y').hom = (prodMFSetPoint Y).hom ≫ f :=
  hom_ext (rfl) (by
    simp only [comp_base, prodMFSetMap_base, prodMFSetPoint_hom_base]
    exact MFSet.prodMap_comp_prodPoint_hom (Hom.base f))

variable (Y)

/-- **The triangle identity** for the associator and the unitors of the product of a circle
MF-set with MF-sets: the associator `(Y × point) × M ≅ Y × (point × M)` followed by the left
unitor `MFSet.pointProd` of `M` on the second factor is the right unitor of `Y` times `M`. -/
@[reassoc]
theorem prodMFSetAssoc_hom_comp_prodMFSetMap_pointProd_hom :
    (prodMFSetAssoc Y MFSet.point M).hom ≫ prodMFSetMap (𝟙 Y) (MFSet.pointProd M).hom =
      prodMFSetMap (prodMFSetPoint Y).hom (𝟙 M) :=
  hom_ext (rfl) (by
    simp only [comp_base, prodMFSetMap_base, prodMFSetAssoc_hom_base, prodMFSetPoint_hom_base,
      id_base]
    exact MFSet.prodAssoc_hom_comp_prodMap_pointProd_hom Y.base M)

/-- The compatibility of the right unitor of the product of a circle MF-set with MF-sets with the
associator: the product of `𝟙 Y` with the right unitor `MFSet.prodPoint M` of `M` is the inverse of
the associator `(Y × M) × point ≅ Y × (M × point)` followed by the right unitor of `Y × M`. -/
@[reassoc]
theorem prodMFSetMap_id_prodPoint_hom :
    prodMFSetMap (𝟙 Y) (MFSet.prodPoint M).hom =
      (prodMFSetAssoc Y M MFSet.point).inv ≫ (prodMFSetPoint (Y.prodMFSet M)).hom :=
  hom_ext (rfl) (by
    simp only [comp_base, prodMFSetMap_base, prodMFSetAssoc_inv_base, prodMFSetPoint_hom_base,
      id_base]
    -- Mathlib's lemma for the monoidal category of MF-sets, whose whiskering, associator and
    -- unitor are `MFSet.prodMap (𝟙 _)`, `MFSet.prodAssoc` and `MFSet.prodPoint` by definition.
    exact MonoidalCategory.whiskerLeft_rightUnitor Y.base M)

/-! ### The comparison with the forgetful functor, the associator and the unitor -/

/-- The step of `forgetProdMFSetIso_hom_comp_prodAssoc_hom` at an index `p`, checked on points:
both sides send `(((n, m), m'), u)` to `((n, u), (m, m'))`. -/
private theorem prodCellTotalIso_comp_prod_comp_prodAssoc (p : (Y.base.ι × M.ι) × M'.ι) :
    ((Y.prodMFSet M).circleCell p.1).prodCellTotalIso (M'.cell p.2) ≫
        ((Y.circleCell p.1.1).prodCellTotalIso (M.cell p.1.2)).prod (𝟙 (M'.cell p.2)) ≫
          PLCell.prodAssoc (Y.circleCell p.1.1).total (M.cell p.1.2) (M'.cell p.2) =
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetAssoc Y M M').hom p) ≫
        (Y.circleCell p.1.1).prodCellTotalIso ((M.cell p.1.2).prod (M'.cell p.2)) := by
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- As in `prodMFSetAssoc`, the cells of the indices on the right agree with those written here
  -- only by unfolding the products, so the lemmas on points are applied through `Eq.trans`.
  refine Eq.trans ?_ (CategoryTheory.comp_apply _ _ x).symm
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply, CircleCell.Hom.totalIso_apply]
  refine Eq.trans ?_ (CircleCell.prodCellTotalIso_apply _ _ _).symm
  simp only [CircleCell.prodCellTotalIso_apply, PLCell.Iso.hom_prod_apply, PLCell.coe_prodAssoc,
    Equiv.prodAssoc_apply, Hom.cellHom_baseIso, Hom.cellHom_shift, prodMFSetAssoc_hom_shift_apply,
    zero_add, CategoryTheory.id_apply]
  exact congrArg (fun y => ((y.1, x.2), y.2))
    (congrFun (PLCell.coe_prodAssoc (Y.base.cell p.1.1) (M.cell p.1.2) (M'.cell p.2)) x.1).symm

/-- **The comparison with the forgetful functor respects the associators**: for a circle MF-set
`Y` and MF-sets `M`, `M'`, the comparison for `(Y × M) × M'`, followed by the comparison for
`Y × M` on the first factor and the associator `MFSet.prodAssoc` of MF-sets, is the forgetful
image of the associator `prodMFSetAssoc` followed by the comparison for `Y × (M × M')`. -/
@[reassoc]
theorem forgetProdMFSetIso_hom_comp_prodAssoc_hom :
    (forgetProdMFSetIso (Y.prodMFSet M) M').hom ≫
        MFSet.prodMap (forgetProdMFSetIso Y M).hom (𝟙 M') ≫
          (MFSet.prodAssoc (forget.obj Y) M M').hom =
      forget.map (prodMFSetAssoc Y M M').hom ≫ (forgetProdMFSetIso Y (M.prod M')).hom :=
  -- The two sides agree with those of the step up to the definitions of the isomorphisms of
  -- cells of the morphisms involved.
  MFSet.hom_hext (fun _ => rfl) fun p =>
    heq_of_eq (prodCellTotalIso_comp_prod_comp_prodAssoc Y M M' p)

/-- The step of `forgetProdMFSetIso_hom_comp_prodPoint_hom` at an index `p`, checked on points:
both sides send `((n, *), u)` to `(n, u)`. -/
private theorem prodCellTotalIso_comp_prodPoint_hom_iso (p : Y.base.ι × MFSet.point.{0}.ι) :
    (Y.circleCell p.1).prodCellTotalIso (MFSet.point.cell p.2) ≫
        (MFSet.prodPoint (forget.obj Y)).hom.iso p =
      CircleCell.Hom.totalIso (Hom.cellHom (prodMFSetPoint Y).hom p) := by
  -- The morphism of bases of `prodMFSetPoint Y` is `(MFSet.prodPoint Y.base).hom` by definition
  -- (`prodMFSetPoint_hom_base`); the isomorphism of cells at `p` depends on it, so `rw` cannot
  -- replace it.
  have hbase : (Hom.base (prodMFSetPoint Y).hom).iso p =
      PLCell.prodSimplexZero (Y.base.cell p.1) :=
    MFSet.prodPoint_hom_iso Y.base p
  refine (congrArg (_ ≫ ·) (MFSet.prodPoint_hom_iso (forget.obj Y) p)).trans ?_
  refine ConcreteCategory.hom_ext (C := PLCell.{0}) _ _ fun x => ?_
  -- As in the step above, the lemma on points of the right side is applied through `Eq.trans`.
  -- The morphism is given explicitly: the cells of `Y.toMFSet` are those of `MFSet.circleShear`,
  -- and unification no longer recovers it from the goal through that definition.
  refine Eq.trans ?_
    (CircleCell.Hom.totalIso_apply (Hom.cellHom (prodMFSetPoint Y).hom p) x).symm
  refine (CategoryTheory.comp_apply _ _ x).trans ?_
  simp only [Hom.cellHom_baseIso, Hom.cellHom_shift, prodMFSetPoint_hom_shift_apply, zero_add]
  exact (congrFun (PLCell.coe_prodSimplexZero (Y.circleCell p.1).total) _).trans
    ((congrArg Prod.fst (CircleCell.prodCellTotalIso_apply _ _ x)).trans
      (congrArg (fun y => (y, x.2))
        ((congrFun (PLCell.coe_prodSimplexZero (Y.base.cell p.1)) x.1).symm.trans
          (ConcreteCategory.congr_hom hbase x.1).symm)))

/-- **The comparison with the forgetful functor respects the right unitors**: for a circle
MF-set `Y`, the comparison for `Y × MFSet.point` followed by the right unitor `MFSet.prodPoint`
of MF-sets is the forgetful image of the right unitor `prodMFSetPoint`. -/
@[reassoc]
theorem forgetProdMFSetIso_hom_comp_prodPoint_hom :
    (forgetProdMFSetIso Y MFSet.point).hom ≫ (MFSet.prodPoint (forget.obj Y)).hom =
      forget.map (prodMFSetPoint Y).hom :=
  MFSet.hom_hext (fun _ => rfl) fun p => heq_of_eq (prodCellTotalIso_comp_prodPoint_hom_iso Y p)

/-! ### The right action of MF-sets on circle MF-sets -/

open MonoidalCategory MonoidalRightAction

/-- **MF-sets act on circle MF-sets on the right** by the product `CircleMFSet.prodMFSet`, with
the products `CircleMFSet.prodMFSetMap` of morphisms, the inverse of the associator
`CircleMFSet.prodMFSetAssoc` and the right unitor `CircleMFSet.prodMFSetPoint`. -/
instance instMonoidalRightAction : MonoidalRightAction MFSet.{0} CircleMFSet.{v} where
  actionObj Y M := Y.prodMFSet M
  actionHomLeft f M := prodMFSetMap f (𝟙 M)
  actionHomRight Y _ _ g := prodMFSetMap (𝟙 Y) g
  actionHom := prodMFSetMap
  actionAssocIso Y M M' := (prodMFSetAssoc Y M M').symm
  actionUnitIso := prodMFSetPoint
  actionHom_def f g := by
    rw [← prodMFSetMap_comp, Category.comp_id, Category.id_comp]
  actionHomRight_id M Y := prodMFSetMap_id Y M
  id_actionHomLeft M Y := prodMFSetMap_id Y M
  actionHom_comp f₁ f₂ g₁ g₂ := prodMFSetMap_comp f₁ f₂ g₁ g₂
  actionAssocIso_hom_naturality f g h := by
    dsimp only [Iso.symm_hom]
    rw [MFSet.tensorHom_eq, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom f g h).symm
  actionUnitIso_hom_naturality f := (prodMFSetMap_comp_prodMFSetPoint_hom f).symm
  actionHomRight_whiskerRight f M Y := by
    dsimp only [Iso.symm_hom, Iso.symm_inv]
    rw [prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom, Iso.inv_hom_id_assoc,
      MFSet.whiskerRight_eq]
  whiskerRight_actionHomLeft := by
    intro M _ _ f Y
    dsimp only [Iso.symm_hom, Iso.symm_inv]
    rw [← prodMFSetMap_id Y M, prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom,
      Iso.inv_hom_id_assoc, MFSet.whiskerLeft_eq]
  actionHom_associator M M' M'' Y := by
    dsimp only [Iso.symm_hom]
    rw [MFSet.associator_eq, ← Category.assoc, Iso.comp_inv_eq, Iso.comp_inv_eq, Category.assoc,
      Category.assoc, Iso.eq_inv_comp]
    have h := congrArg (prodMFSetMap (prodMFSetAssoc Y M M').inv (𝟙 M'') ≫ ·)
      (prodMFSetAssoc_pentagon Y M M' M'')
    rw [← Category.assoc, ← prodMFSetMap_comp, Iso.inv_hom_id, Category.comp_id, prodMFSetMap_id,
      Category.id_comp] at h
    -- `h` is the goal, with `MFSet.prod` in place of the monoidal product `⊗` of MF-sets.
    exact h
  actionHom_leftUnitor M Y := by
    dsimp only [Iso.symm_hom]
    rw [MFSet.leftUnitor_eq, Iso.eq_inv_comp]
    -- The goal, with the monoidal unit `𝟙_ MFSet` in place of `MFSet.point`
    -- (`MFSet.tensorUnit_eq`).
    exact prodMFSetAssoc_hom_comp_prodMFSetMap_pointProd_hom Y M
  actionHom_rightUnitor M Y := by
    dsimp only [Iso.symm_hom]
    rw [MFSet.rightUnitor_eq]
    -- As for the left unitor, with `𝟙_ MFSet` in place of `MFSet.point`.
    exact prodMFSetMap_id_prodPoint_hom Y M

/-- The right action of MF-sets on circle MF-sets on objects is `CircleMFSet.prodMFSet`. -/
theorem actionObj_eq : Y ⊙ᵣ M = Y.prodMFSet M :=
  (rfl)

/-- The right action of MF-sets on circle MF-sets on pairs of morphisms is
`CircleMFSet.prodMFSetMap`. -/
theorem actionHom_eq (f : Y ⟶ Y') (g : M ⟶ M') : f ⊙ᵣₘ g = prodMFSetMap f g :=
  (rfl)

variable {Y} in
/-- The action of an MF-set on a morphism of circle MF-sets is its product with the identity. -/
theorem actionHomLeft_eq (f : Y ⟶ Y') : f ⊵ᵣ M = prodMFSetMap f (𝟙 M) :=
  (rfl)

variable {M} in
/-- The action of a morphism of MF-sets on a circle MF-set is the product with its identity. -/
theorem actionHomRight_eq (g : M ⟶ M') : Y ⊴ᵣ g = prodMFSetMap (𝟙 Y) g :=
  (rfl)

/-- The associativity isomorphism of the right action of MF-sets on circle MF-sets is the inverse
of the associator `CircleMFSet.prodMFSetAssoc`. -/
theorem actionAssocIso_eq : αᵣ Y M M' = (prodMFSetAssoc Y M M').symm :=
  (rfl)

/-- The unit isomorphism of the right action of MF-sets on circle MF-sets is the right unitor
`CircleMFSet.prodMFSetPoint`. -/
theorem actionUnitIso_eq : ρᵣ[MFSet.{0}] Y = prodMFSetPoint Y :=
  (rfl)

/-! ### Simp lemmas stated in the notation of the action

Each of these holds by definition. They are stated with Mathlib's notation, so that `simp`
computes the spaces, bases, maps and shifts of the action without leaving the simp normal form. -/

/-- The MF-set of bases of the action of an MF-set `M` on a circle MF-set `Y` is the monoidal
product `Y.base ⊗ M`. -/
@[simp]
theorem actionObj_base : (Y ⊙ᵣ M).base = Y.base ⊗ M :=
  (rfl)

/-- The space of the action of an MF-set on a circle MF-set `Y` is the space of `Y`. -/
@[simp]
theorem actionObj_space : (Y ⊙ᵣ M).space = Y.space :=
  (rfl)

/-- The map of the action of an MF-set on a circle MF-set at `p` sends `(n, m)` to
`Y.map p.1 n`. -/
@[simp]
theorem actionObj_map_apply (p : Y.base.ι × M.ι) (x : (Y.base.cell p.1).prod (M.cell p.2)) :
    (Y ⊙ᵣ M).map p x = Y.map p.1 x.1 :=
  (rfl)

/-- The face shift of the action of an MF-set on a circle MF-set `Y` at a stratum `s` of the cell
of `p` is the face shift of `Y` at `s.1`, on the first coordinate of the point through
`PLCell.faceProdIso`. -/
@[simp]
theorem actionObj_faceShift_apply (p : Y.base.ι × M.ι)
    (s : ((Y.base.cell p.1).prod (M.cell p.2)).Idx)
    (x : ((Y.base.cell p.1).prod (M.cell p.2)).face s) :
    (Y ⊙ᵣ M).faceShift p s x =
      Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1 :=
  (rfl)

/-- The circle cell of an index `p` of the action of an MF-set on a circle MF-set is the product
of the circle cell of `p.1` with the cell of `p.2`. -/
@[simp]
theorem actionObj_circleCell (p : Y.base.ι × M.ι) :
    (Y ⊙ᵣ M).circleCell p = (Y.circleCell p.1).prodCell (M.cell p.2) :=
  (rfl)

variable {Y M}

/-- The map of spaces of `f ⊙ᵣₘ g` is that of `f`. -/
@[simp]
theorem actionHom_spaceMap (f : Y ⟶ Y') (g : M ⟶ M') :
    Hom.spaceMap (f ⊙ᵣₘ g) = Hom.spaceMap f :=
  (rfl)

/-- The morphism of bases of `f ⊙ᵣₘ g` is the monoidal product of the morphism of bases of `f`
with `g`. -/
@[simp]
theorem actionHom_base (f : Y ⟶ Y') (g : M ⟶ M') : Hom.base (f ⊙ᵣₘ g) = Hom.base f ⊗ₘ g :=
  (rfl)

/-- The shift of `f ⊙ᵣₘ g` at `p` is the shift of `f` at `p.1` on the first coordinate. -/
@[simp]
theorem actionHom_shift_apply (f : Y ⟶ Y') (g : M ⟶ M') (p : Y.base.ι × M.ι)
    (n : (Y.base.cell p.1).prod (M.cell p.2)) :
    Hom.shift (f ⊙ᵣₘ g) p n = Hom.shift f p.1 n.1 :=
  (rfl)

variable (M) in
/-- The map of spaces of `f ⊵ᵣ M` is that of `f`. -/
@[simp]
theorem actionHomLeft_spaceMap (f : Y ⟶ Y') : Hom.spaceMap (f ⊵ᵣ M) = Hom.spaceMap f :=
  (rfl)

variable (M) in
/-- The morphism of bases of `f ⊵ᵣ M` is the right whiskering of the morphism of bases of `f`
by `M`. -/
@[simp]
theorem actionHomLeft_base (f : Y ⟶ Y') : Hom.base (f ⊵ᵣ M) = Hom.base f ▷ M :=
  (rfl)

variable (M) in
/-- The shift of `f ⊵ᵣ M` at `p` is the shift of `f` at `p.1` on the first coordinate. -/
@[simp]
theorem actionHomLeft_shift_apply (f : Y ⟶ Y') (p : Y.base.ι × M.ι)
    (n : (Y.base.cell p.1).prod (M.cell p.2)) :
    Hom.shift (f ⊵ᵣ M) p n = Hom.shift f p.1 n.1 :=
  (rfl)

variable (Y) in
/-- The map of spaces of `Y ⊴ᵣ g` is the identity. -/
@[simp]
theorem actionHomRight_spaceMap (g : M ⟶ M') : Hom.spaceMap (Y ⊴ᵣ g) = ContinuousMap.id _ :=
  (rfl)

variable (Y) in
/-- The morphism of bases of `Y ⊴ᵣ g` is the left whiskering of `g` by the MF-set of bases of
`Y`. -/
@[simp]
theorem actionHomRight_base (g : M ⟶ M') : Hom.base (Y ⊴ᵣ g) = Y.base ◁ g :=
  (rfl)

variable (Y) in
/-- The shift of `Y ⊴ᵣ g` is `0`. -/
@[simp]
theorem actionHomRight_shift_apply (g : M ⟶ M') (p : Y.base.ι × M.ι)
    (n : (Y.base.cell p.1).prod (M.cell p.2)) :
    Hom.shift (Y ⊴ᵣ g) p n = 0 :=
  id_shift_apply Y p.1 n.1

variable (Y M)

/-- The associativity isomorphism of the action is the identity on spaces. -/
@[simp]
theorem actionAssocIso_hom_spaceMap : Hom.spaceMap (αᵣ Y M M').hom = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the associativity isomorphism of the action is the inverse of the
associator of MF-sets. -/
@[simp]
theorem actionAssocIso_hom_base : Hom.base (αᵣ Y M M').hom = (α_ Y.base M M').inv :=
  (rfl)

/-- The associativity isomorphism of the action has shift `0`. -/
@[simp]
theorem actionAssocIso_hom_shift_apply (q : Y.base.ι × (M.ι × M'.ι))
    (n : (Y.base.cell q.1).prod ((M.cell q.2.1).prod (M'.cell q.2.2))) :
    Hom.shift (αᵣ Y M M').hom q n = 0 :=
  prodMFSetAssoc_inv_shift_apply ..

/-- The inverse of the associativity isomorphism of the action is the identity on spaces. -/
@[simp]
theorem actionAssocIso_inv_spaceMap : Hom.spaceMap (αᵣ Y M M').inv = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the inverse of the associativity isomorphism of the action is the
associator of MF-sets. -/
@[simp]
theorem actionAssocIso_inv_base : Hom.base (αᵣ Y M M').inv = (α_ Y.base M M').hom :=
  (rfl)

/-- The inverse of the associativity isomorphism of the action has shift `0`. -/
@[simp]
theorem actionAssocIso_inv_shift_apply (p : (Y.base.ι × M.ι) × M'.ι)
    (n : ((Y.base.cell p.1.1).prod (M.cell p.1.2)).prod (M'.cell p.2)) :
    Hom.shift (αᵣ Y M M').inv p n = 0 :=
  (rfl)

/-- The unit isomorphism of the action is the identity on spaces. -/
@[simp]
theorem actionUnitIso_hom_spaceMap :
    Hom.spaceMap (ρᵣ[MFSet.{0}] Y).hom = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the unit isomorphism of the action is the right unitor of the
MF-set of bases. -/
@[simp]
theorem actionUnitIso_hom_base : Hom.base (ρᵣ[MFSet.{0}] Y).hom = (ρ_ Y.base).hom :=
  (rfl)

/-- The unit isomorphism of the action has shift `0`. -/
@[simp]
theorem actionUnitIso_hom_shift_apply (p : Y.base.ι × (𝟙_ MFSet.{0}).ι)
    (n : (Y.base.cell p.1).prod ((𝟙_ MFSet.{0}).cell p.2)) :
    Hom.shift (ρᵣ[MFSet.{0}] Y).hom p n = 0 :=
  (rfl)

/-- The inverse of the unit isomorphism of the action is the identity on spaces. -/
@[simp]
theorem actionUnitIso_inv_spaceMap :
    Hom.spaceMap (ρᵣ[MFSet.{0}] Y).inv = ContinuousMap.id _ :=
  (rfl)

/-- The morphism of bases of the inverse of the unit isomorphism of the action is the inverse of
the right unitor of the MF-set of bases. -/
@[simp]
theorem actionUnitIso_inv_base : Hom.base (ρᵣ[MFSet.{0}] Y).inv = (ρ_ Y.base).inv :=
  (rfl)

/-- The inverse of the unit isomorphism of the action has shift `0`. -/
@[simp]
theorem actionUnitIso_inv_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (ρᵣ[MFSet.{0}] Y).inv i n = 0 :=
  prodMFSetPoint_inv_shift_apply ..

/-! ### Coherence by `simp`

Mathlib's notation is the simp normal form for the action, so Mathlib's simp lemmas for actions
prove its coherence laws without unfolding to `CircleMFSet.prodMFSet`. -/

example : Y ⊴ᵣ (ρ_ M).hom = (αᵣ Y M (𝟙_ MFSet)).hom ≫ (ρᵣ (Y ⊙ᵣ M)).hom := by simp

example : Y ⊴ᵣ (λ_ M).hom = (αᵣ Y (𝟙_ MFSet) M).hom ≫ (ρᵣ Y).hom ⊵ᵣ M := by simp

example : Y ⊴ᵣ (α_ M M' M'').hom ≫ (αᵣ Y M (M' ⊗ M'')).hom ≫ (αᵣ (Y ⊙ᵣ M) M' M'').hom =
    (αᵣ Y (M ⊗ M') M'').hom ≫ (αᵣ Y M M').hom ⊵ᵣ M'' := by
  simp

end CircleMFSet

end SymplecticGeometry

end

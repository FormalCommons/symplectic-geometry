/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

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

The associator `SymplecticGeometry.CircleMFSet.prodMFSetAssoc Y M M'`, from the product of
`Y.prodMFSet M` with `M'` to `Y.prodMFSet (M.prod M')`, and the right unitor
`SymplecticGeometry.CircleMFSet.prodMFSetPoint Y`, from `Y.prodMFSet MFSet.point` to `Y`, are the
identity on the space of `Y`, with shift `0`, over the associator `MFSet.prodAssoc` and the right
unitor `MFSet.prodPoint` of MF-sets on bases. Their naturality, the pentagon identity and the
triangle identity follow from those of `MFSet.prodAssoc` and `MFSet.prodPoint`, since a morphism
of circle MF-sets is determined by its map of spaces and its morphism of bases
(`SymplecticGeometry.CircleMFSet.hom_ext`). These are the identities of a right action of the
monoidal category of MF-sets on circle MF-sets.

This is the product of an $S^1$-MF-set with an MF-set of Pardon [Pardon2016, §8.7], for the
trivial circle cells of `CircleMFSet/Basic.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodMFSet`: the product of a circle MF-set with an MF-set.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap`: the product of a morphism of circle MF-sets with
  a morphism of MF-sets.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc`: the associator.
* `SymplecticGeometry.CircleMFSet.prodMFSetPoint`: the right unitor.

## Main results

* `SymplecticGeometry.CircleMFSet.prodMFSet_circleCell`: the circle cell of an index of the
  product is the product of a circle cell with a cell.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_id`,
  `SymplecticGeometry.CircleMFSet.prodMFSetMap_comp`: the product of morphisms preserves
  identities and composition.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_prodMFSetMap_comp_prodMFSetAssoc_hom`,
  `SymplecticGeometry.CircleMFSet.prodMFSetMap_comp_prodMFSetPoint_hom`: naturality of the
  associator and of the right unitor.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc_pentagon`: the pentagon identity.
* `SymplecticGeometry.CircleMFSet.prodMFSetAssoc_hom_comp_prodMFSetMap_pointProd_hom`: the triangle
  identity.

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
  exists_principalBundle := Y.exists_principalBundle
  map p := (Y.map p.1).comp ContinuousMap.fst
  faceShift p s x :=
    Y.faceShift p.1 s.1 (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1
  isPLMap_faceShift p s := (Y.isPLMap_faceShift p.1 s.1).comp
    (PLCell.isPLMap_prod_fst.comp
      (PLCell.Iso.isPLMap (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2)))
  smul_map_faceIso p s x := by
    have h := Y.smul_map_faceIso p.1 s.1
      (PLCell.faceProdIso (Y.base.cell p.1) (M.cell p.2) s.1 s.2 x).1
    rw [PLCell.faceProdIso_apply_fst_coe,
      ← PLCell.Iso.fst_prod_apply _ (M.faceIso p.2 s.2)] at h
    simp only [MFSet.prod_faceIso, CategoryTheory.comp_apply]
    -- The goal is now `h` with the map `(n, m) ↦ Y.map p.1 n` of the product unfolded, at the
    -- face index `((Y.base.prod M).faceIdx p s).1`, which is `Y.base.faceIdx p.1 s.1` by
    -- definition; the point depends on that index, so `rw` cannot replace it.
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

/-! ### The associator -/

variable (Y M M' M'')

/-- The **associator of the product of a circle MF-set with MF-sets**,
`(Y × M) × M' ≅ Y × (M × M')`: both morphisms are the identity on the space of `Y`, have shift
`0`, and are the associator `MFSet.prodAssoc` of the MF-sets of bases and its inverse. -/
@[expose]
def prodMFSetAssoc : (Y.prodMFSet M).prodMFSet M' ≅ Y.prodMFSet (M.prod M') where
  hom :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := (MFSet.prodAssoc Y.base M M').hom
      shift _ _ := 0
      isPLMap_shift _ := OrderedTriangulation.isPLMap_const _ _ 0
      smul_map p n := by
        rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.id_apply]
        -- Both sides are `Y.map p.1.1 n.1.1`: the maps of the two products send a point to the
        -- image of its first coordinate, and `PLCell.prodAssoc` reassociates the coordinates.
        exact congrArg (fun x => Y.map p.1.1 x.1) (congrFun
          (PLCell.coe_prodAssoc (Y.base.cell p.1.1) (M.cell p.1.2) (M'.cell p.2)) n :) }
  inv :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := (MFSet.prodAssoc Y.base M M').inv
      shift _ _ := 0
      isPLMap_shift _ := OrderedTriangulation.isPLMap_const _ _ 0
      smul_map q n := by
        rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.id_apply, MFSet.prodAssoc_inv_iso]
        -- As for the morphism, with the inverse of `PLCell.prodAssoc`.
        exact congrArg (fun x => Y.map q.1 x.1.1) (congrFun
          (PLCell.coe_inv_prodAssoc (Y.base.cell q.1) (M.cell q.2.1) (M'.cell q.2.2)) n :) }
  hom_inv_id := hom_ext (rfl) (MFSet.prodAssoc Y.base M M').hom_inv_id
  inv_hom_id := hom_ext (rfl) (MFSet.prodAssoc Y.base M M').inv_hom_id

@[simp]
theorem prodMFSetAssoc_hom_spaceMap :
    Hom.spaceMap (prodMFSetAssoc Y M M').hom = ContinuousMap.id _ :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_hom_base :
    Hom.base (prodMFSetAssoc Y M M').hom = (MFSet.prodAssoc Y.base M M').hom :=
  (rfl)

@[simp]
theorem prodMFSetAssoc_hom_shift_apply (p : (Y.base.ι × M.ι) × M'.ι)
    (n : ((Y.base.cell p.1.1).prod (M.cell p.1.2)).prod (M'.cell p.2)) :
    Hom.shift (prodMFSetAssoc Y M M').hom p n = 0 :=
  (rfl)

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
  (rfl)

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
@[expose]
def prodMFSetPoint : Y.prodMFSet MFSet.point ≅ Y where
  hom :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := (MFSet.prodPoint Y.base).hom
      shift _ _ := 0
      isPLMap_shift _ := OrderedTriangulation.isPLMap_const _ _ 0
      smul_map p n := by
        rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.id_apply, MFSet.prodPoint_hom_iso]
        -- Both sides are `Y.map p.1 n.1`: the index `(MFSet.prodPoint Y.base).hom.map p` is `p.1`
        -- by definition (`MFSet.prodPoint_hom_map`), and `PLCell.prodSimplexZero` is the first
        -- projection; the point depends on the index, so `rw` cannot replace it.
        exact congrArg (Y.map p.1) (congrFun (PLCell.coe_prodSimplexZero (Y.base.cell p.1)) n :) }
  inv :=
    { spaceMap := ContinuousMap.id _
      spaceMap_smul _ _ := rfl
      base := (MFSet.prodPoint Y.base).inv
      shift _ _ := 0
      isPLMap_shift _ := OrderedTriangulation.isPLMap_const _ _ 0
      smul_map i n := by
        rw [AddCircle.toCircle_zero, one_smul, ContinuousMap.id_apply, MFSet.prodPoint_inv_iso]
        -- The index `(MFSet.prodPoint Y.base).inv.map i` is `(i, PUnit.unit)` by definition
        -- (`MFSet.prodPoint_inv_map`), and the map of the product there sends `(n, _)` to
        -- `Y.map i n`.
        exact congrArg (fun x => Y.map i x.1) (PLCell.inv_prodSimplexZero_apply (Y.base.cell i) n) }
  hom_inv_id := hom_ext (rfl) (MFSet.prodPoint Y.base).hom_inv_id
  inv_hom_id := hom_ext (rfl) (MFSet.prodPoint Y.base).inv_hom_id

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
  (rfl)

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

end CircleMFSet

end SymplecticGeometry

end

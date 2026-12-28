/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Prod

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

This is the product of an $S^1$-MF-set with an MF-set of Pardon [Pardon2016, §8.7], for the
trivial circle cells of `CircleMFSet/Basic.lean`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.prodMFSet`: the product of a circle MF-set with an MF-set.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap`: the product of a morphism of circle MF-sets with
  a morphism of MF-sets.

## Main results

* `SymplecticGeometry.CircleMFSet.prodMFSet_circleCell`: the circle cell of an index of the
  product is the product of a circle cell with a cell.
* `SymplecticGeometry.CircleMFSet.prodMFSetMap_id`,
  `SymplecticGeometry.CircleMFSet.prodMFSetMap_comp`: the product of morphisms preserves
  identities and composition.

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

end CircleMFSet

end SymplecticGeometry

end

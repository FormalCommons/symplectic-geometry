/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic

/-!
# Changing the space of a circle MF-set

Let `Y` be a circle MF-set (`SymplecticGeometry.CircleMFSet`) and `e : C(Y.space, E)` a
continuous map, equivariant for the actions of `Circle`, to a space `E` whose orbit projection is
a principal `Circle`-bundle. The circle MF-set
`SymplecticGeometry.CircleMFSet.changeSpace Y e he hE` has the same MF-set of bases and the same
face shifts as `Y`, space `E`, and maps `e ∘ Y.map i`:
its circle cells are those of `Y` composed with `e` (`SymplecticGeometry.CircleCell.postcomp`,
`SymplecticGeometry.CircleMFSet.circleCell_changeSpace`). The morphism
`SymplecticGeometry.CircleMFSet.toChangeSpace` from `Y` to it has map of spaces `e`, the identity
of the bases, and shifts `0`.

Pardon embeds an $S^1$-MF-set into a saturated one by first enlarging its space
[Pardon2016, §8.7]; this is that step.

## Main definitions

* `SymplecticGeometry.CircleMFSet.changeSpace`: the circle MF-set with the space changed along
  `e`.
* `SymplecticGeometry.CircleMFSet.toChangeSpace`: the morphism from `Y` to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace CircleMFSet

open OrderedTriangulation

universe v

variable (Y : CircleMFSet.{v}) {E : Type v} [TopologicalSpace E] [MulAction Circle E]
  [ContinuousSMul Circle E] (e : C(Y.space, E))
  (he : ∀ (g : Circle) (x : Y.space), e (g • x) = g • e x)
  (hE : HasPrincipalOrbitBundle Circle E)

/-- The circle MF-set obtained from `Y` by **changing its space** along a continuous equivariant
map `e : C(Y.space, E)`: the same MF-set of bases and face shifts, the space `E`, and the maps
`e ∘ Y.map i`. -/
@[expose, implicit_reducible]
def changeSpace : CircleMFSet.{v} where
  base := Y.base
  space := E
  hasPrincipalOrbitBundle := hE
  map i := e.comp (Y.map i)
  faceShift := Y.faceShift
  isPLMap_faceShift := Y.isPLMap_faceShift
  smul_map_faceIso i s x := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← he, Y.smul_map_faceIso]

@[simp]
theorem changeSpace_base : (Y.changeSpace e he hE).base = Y.base :=
  (rfl)

@[simp]
theorem changeSpace_space : (Y.changeSpace e he hE).space = E :=
  (rfl)

@[simp]
theorem changeSpace_map (i : Y.base.ι) : (Y.changeSpace e he hE).map i = e.comp (Y.map i) :=
  (rfl)

@[simp]
theorem changeSpace_faceShift : (Y.changeSpace e he hE).faceShift = Y.faceShift :=
  (rfl)

/-- The circle cell of an index of the circle MF-set with changed space is the circle cell of the
index in `Y`, composed with `e`. -/
theorem circleCell_changeSpace (i : Y.base.ι) :
    (Y.changeSpace e he hE).circleCell i = (Y.circleCell i).postcomp e :=
  (rfl)

/-- The morphism from `Y` to the circle MF-set with space changed along `e`: the map of spaces
`e`, the identity of the bases, and the shifts `0`. -/
@[expose]
def toChangeSpace : Y ⟶ Y.changeSpace e he hE where
  spaceMap := e
  spaceMap_smul := he
  base := 𝟙 Y.base
  shift _ _ := 0
  isPLMap_shift _ := isPLMap_const _ _ 0
  smul_map i n := by
    rw [AddCircle.toCircle_zero, one_smul]
    -- The index `(𝟙 Y.base).map i` is `i` by `MFSet.id_map`, which `rw` cannot use here since the
    -- isomorphism of cells depends on it; the map of `changeSpace` is `e ∘ Y.map` by definition.
    exact congrArg (fun x => e (Y.map i x)) (CategoryTheory.id_apply n)

@[simp]
theorem toChangeSpace_spaceMap : Hom.spaceMap (Y.toChangeSpace e he hE) = e :=
  (rfl)

@[simp]
theorem toChangeSpace_base : Hom.base (Y.toChangeSpace e he hE) = 𝟙 Y.base :=
  (rfl)

@[simp]
theorem toChangeSpace_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (Y.toChangeSpace e he hE) i n = 0 :=
  (rfl)

/-- The morphism from `Y` to the circle MF-set with changed space is injective on indices. -/
theorem toChangeSpace_injective : Function.Injective (Hom.base (Y.toChangeSpace e he hE)).map :=
  fun i j h => by rwa [toChangeSpace_base, MFSet.id_map, MFSet.id_map] at h

end CircleMFSet

end SymplecticGeometry

end

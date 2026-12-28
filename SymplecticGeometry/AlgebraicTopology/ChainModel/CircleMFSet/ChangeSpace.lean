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
of the bases, and shifts `0`. A morphism `f : Y ⟶ Y'` whose map of spaces is `φ ∘ e`, for a
continuous equivariant `φ`, factors through the change of space of `Y` along `e`: `f` is
`toChangeSpace` followed by `SymplecticGeometry.CircleMFSet.fromChangeSpace e he hE f φ`, whose
map of spaces is `φ` (`SymplecticGeometry.CircleMFSet.toChangeSpace_comp_fromChangeSpace`). So
every morphism factors through the change of space along its own map of spaces, with `φ` the
identity.

Pardon embeds an $S^1$-MF-set into a saturated one by first enlarging its space
[Pardon2016, §8.7]; this is that step.

## Main definitions

* `SymplecticGeometry.CircleMFSet.changeSpace`: the circle MF-set with the space changed along
  `e`.
* `SymplecticGeometry.CircleMFSet.toChangeSpace`: the morphism from `Y` to it.
* `SymplecticGeometry.CircleMFSet.fromChangeSpace`: a morphism `f : Y ⟶ Y'`, read as a morphism
  from the change of space of `Y` along `e`, with map of spaces `φ`, when the map of spaces of
  `f` is `φ ∘ e`.

## Main results

* `SymplecticGeometry.CircleMFSet.toChangeSpace_comp_fromChangeSpace`: a morphism factors
  through the change of space along any map through which its map of spaces factors.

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
def toChangeSpace : Y ⟶ Y.changeSpace e he hE :=
  -- The index `(𝟙 Y.base).map i` is `i` by `MFSet.id_map`, which `rw` cannot use here since the
  -- isomorphism of cells depends on it; the map of `changeSpace` is `e ∘ Y.map` by definition.
  Hom.ofBase e he (𝟙 Y.base) fun i n =>
    congrArg (fun x => e (Y.map i x)) (CategoryTheory.id_apply n)

@[simp]
theorem toChangeSpace_spaceMap : Hom.spaceMap (Y.toChangeSpace e he hE) = e :=
  Hom.ofBase_spaceMap _ _ _ _

@[simp]
theorem toChangeSpace_base : Hom.base (Y.toChangeSpace e he hE) = 𝟙 Y.base :=
  Hom.ofBase_base _ _ _ _

@[simp]
theorem toChangeSpace_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (Y.toChangeSpace e he hE) i n = 0 :=
  Hom.ofBase_shift_apply _ _ _ _ i n

/-- The morphism from `Y` to the circle MF-set with changed space is injective on indices. -/
theorem toChangeSpace_injective : Function.Injective (Hom.base (Y.toChangeSpace e he hE)).map :=
  fun i j h => by rwa [toChangeSpace_base, MFSet.id_map, MFSet.id_map] at h

section FromChangeSpace

variable {Y} {Y' : CircleMFSet.{v}} (f : Y ⟶ Y') (φ : C(E, Y'.space))
  (hφ : ∀ (g : Circle) (x : E), φ (g • x) = g • φ x) (hφe : φ.comp e = Hom.spaceMap f)

/-- A morphism `f : Y ⟶ Y'` of circle MF-sets, as a morphism to `Y'` from the circle MF-set
obtained from `Y` by changing its space along `e`, for a continuous equivariant map
`φ : C(E, Y'.space)` with `φ ∘ e` the map of spaces of `f`: the map of spaces `φ`, and the
morphism of bases and the shifts of `f`. -/
@[expose]
def fromChangeSpace : Y.changeSpace e he hE ⟶ Y' where
  spaceMap := φ
  spaceMap_smul := hφ
  base := Hom.base (Y := Y) f
  shift := Hom.shift (Y := Y) f
  isPLMap_shift := Hom.isPLMap_shift (Y := Y) f
  smul_map i n := by
    rw [changeSpace_map, ContinuousMap.comp_apply, ← ContinuousMap.comp_apply φ e, hφe]
    exact Hom.smul_map f i n

@[simp]
theorem fromChangeSpace_spaceMap : Hom.spaceMap (fromChangeSpace e he hE f φ hφ hφe) = φ :=
  (rfl)

@[simp]
theorem fromChangeSpace_base : Hom.base (fromChangeSpace e he hE f φ hφ hφe) = Hom.base f :=
  (rfl)

@[simp]
theorem fromChangeSpace_shift_apply (i : Y.base.ι) (n : Y.base.cell i) :
    Hom.shift (fromChangeSpace e he hE f φ hφ hφe) i n = Hom.shift f i n :=
  (rfl)

/-- A morphism `f : Y ⟶ Y'` of circle MF-sets factors through the change of space of `Y` along
`e` whenever its map of spaces is `φ ∘ e` for a continuous equivariant `φ`. Every morphism
factors so through the change of space along its own map of spaces, with `φ` the identity. -/
@[reassoc (attr := simp)]
theorem toChangeSpace_comp_fromChangeSpace :
    Y.toChangeSpace e he hE ≫ fromChangeSpace e he hE f φ hφ hφe = f :=
  hom_ext
    (by rw [comp_spaceMap, fromChangeSpace_spaceMap, toChangeSpace_spaceMap, hφe])
    (by rw [comp_base, fromChangeSpace_base, toChangeSpace_base, Category.id_comp])

end FromChangeSpace

end CircleMFSet

end SymplecticGeometry

end

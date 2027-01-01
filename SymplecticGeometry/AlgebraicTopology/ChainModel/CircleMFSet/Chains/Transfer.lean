/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.Augment
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.CircleShearBase
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Pushforward

/-!
# The transfer from equivariant chains to chains of the MF-set of total cells

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. An equivariant generator
`(i, σ)` of degree `n` of the equivariant chains of `Y` on `X`
(`SymplecticGeometry.CircleMFSet.chains`) is a map `σ` from the total cell
`(Y.base.cell i) × S¹` to `X × Y.space`. Forgetting the equivariance and the second component,
`Prod.fst ∘ σ` is a continuous map from the total cell to `X`. This is a morphism of families
over the MF-set of bases, `SymplecticGeometry.CircleMFSet.equivariantFamilyFst`, to the family
over the bases (`SymplecticGeometry.MFSet.Family.circleShearBase`) of the family of continuous
maps of the MF-set of total cells `Y.toMFSet`, which is the sheared product
`SymplecticGeometry.MFSet.circleShear` of `Y.base` with the circle.

The **transfer** is the map of chains of this morphism followed by the map of degree one
`SymplecticGeometry.MFSet.Family.intChainsCircleShear w` of that family, for a fixed orientation
`w` of the model circle [Pardon2016, §8.7]. It sends the summand of `(i, σ)`, the orientation
module of the greatest stratum of the base cell, to the summand of the generator
`(i, Prod.fst ∘ σ)` of degree `n + 1` of the chains
`SymplecticGeometry.MFSet.chains Y.toMFSet X R`,
the orientation module of the greatest stratum of the total cell, by the product `z ↦ z ⊗ w`
(`SymplecticGeometry.PLCell.orientationProdCircle`). Both maps commute with the differentials, so
the transfer does, with no sign, since the base comes first in the product orientation
(`SymplecticGeometry.MFSet.Family.intDifferential_comp_intChainsCircleShear`).

All of this holds for every element `w` of the orientation module of the model circle, so the
transfer takes `w` as an argument; it is a generator of that module that gives the transfer of
the Gysin sequence on homology.

Over `ℤ`, it is a family of linear maps `SymplecticGeometry.CircleMFSet.intTransfer w n` from
degree `n` to degree `n + 1`; over a commutative ring `R`, it is the map of complexes
`SymplecticGeometry.CircleMFSet.transfer` to the complex `ChainComplex.truncate` of the chains of
the MF-set of total cells, whose module in degree `n` is that of degree `n + 1`, with the same
differential, built in the same way from the map of degree one over `R`
`SymplecticGeometry.MFSet.Family.chainsCircleShear`; in each degree it is the base change of the
transfer over `ℤ` (`SymplecticGeometry.CircleMFSet.transfer_f`). It is natural in continuous
equivariant maps of `X`, through
`SymplecticGeometry.MFSet.intChainsMap`, since the first component commutes with them and
`SymplecticGeometry.MFSet.Family.intChainsCircleShear` is natural in morphisms of families
(`SymplecticGeometry.MFSet.Family.intChainsMap_comp_intChainsCircleShear`). It is natural in
morphisms of circle MF-sets, through `SymplecticGeometry.MFSet.intChainsPushforward` along the
morphisms `SymplecticGeometry.CircleMFSet.Hom.toMFSet f` of MF-sets of total cells, which are
`SymplecticGeometry.CircleMFSet.forget.map f`, the morphisms of sheared products
`SymplecticGeometry.MFSet.circleShearMap` of the morphisms of bases and the shifts: the first
component commutes with them
(`SymplecticGeometry.CircleMFSet.equivariantFamilyFst_app_equivariantFamilyHomOver_app`),
and `SymplecticGeometry.MFSet.Family.intChainsCircleShear` is natural in morphisms of families over
morphisms of sheared products
(`SymplecticGeometry.MFSet.Family.intChainsPushforward_comp_intChainsCircleShear`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.equivariantFamilyFst`: the first component of equivariant maps,
  as a morphism of families over the MF-set of bases.
* `SymplecticGeometry.CircleMFSet.intTransfer`: the transfer over `ℤ`, of degree one.
* `SymplecticGeometry.CircleMFSet.transfer`: the transfer over `R`, as a map of complexes to the
  truncation of the chains of the MF-set of total cells.

## Main results

* `SymplecticGeometry.CircleMFSet.intDifferential_comp_intTransfer`: the transfer commutes with
  the differentials.
* `SymplecticGeometry.CircleMFSet.intTransfer_comp_intChainsMap`: naturality in continuous
  equivariant maps of the space.
* `SymplecticGeometry.CircleMFSet.intTransfer_comp_intChainsPushforward`: naturality in morphisms
  of circle MF-sets.
* `SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsMap`,
  `SymplecticGeometry.CircleMFSet.transfer_comp_truncate_map_chainsPushforward`: the same two
  naturalities over `R`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

open MFSet.Family

section Int

variable {Y Z : CircleMFSet.{v}} {X : Type w} [TopologicalSpace X] [MulAction Circle X]

variable (Y X) in
/-- The **first component** as a morphism of families over the MF-set of bases: it sends an
equivariant map `σ` from the total cell of `i` to `X × Y.space` to its first component
`Prod.fst ∘ σ`, a continuous map from the total cell to `X`, an element of the family over the
bases (`SymplecticGeometry.MFSet.Family.circleShearBase`) of the family of continuous maps of the
MF-set of total cells. -/
def equivariantFamilyFst :
    (Y.equivariantFamily X).Hom (Y.toMFSet.cellMapFamily X).circleShearBase where
  app _ σ := ContinuousMap.fst.comp (EquivariantCellMap.map (X := X) σ)
  -- Both sides are the first component of the map of `σ`, read through the inverse of the face
  -- identification of total cells at `(t, ⊤)` (`equivariantFamily_res_map_apply`).
  app_res i t σ := ContinuousMap.ext fun x => congrArg Prod.fst
    ((equivariantFamily_res_map_apply (X := X) i t σ x).trans
      (congrArg (EquivariantCellMap.map (X := X) σ) (Y.toMFSet.cellFaceMap_apply i
        ((t, ⊤) : (Y.base.cell i).Idx × PLCell.circle.Idx) x).symm))

/-- The first component of an equivariant map `σ`, at a point `x` of the total cell, is the first
component of `σ x`. -/
@[simp]
theorem equivariantFamilyFst_app_apply (i : Y.base.ι) (σ : (Y.equivariantFamily X).obj i)
    (x : Y.toMFSet.cell i) :
    DFunLike.coe (F := C(Y.toMFSet.cell i, X)) ((Y.equivariantFamilyFst X).app i σ) x =
      (EquivariantCellMap.map (X := X) σ x).1 :=
  (rfl)

variable (X) in
/-- The **transfer** over `ℤ` from the equivariant chains of degree `n` of a circle MF-set `Y` to
the chains of degree `n + 1` of its MF-set of total cells, for an orientation `w` of the model
circle: the map of chains of the first component
`SymplecticGeometry.CircleMFSet.equivariantFamilyFst`, followed by the map of degree one
`SymplecticGeometry.MFSet.Family.intChainsCircleShear w n` of the family of continuous maps of the
MF-set of total cells. It sends the summand of a generator `(i, σ)` to the summand of the
generator `(i, Prod.fst ∘ σ)` of degree `n + 1`, by `z ↦ z ⊗ w`. -/
def intTransfer (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (Y.equivariantFamily X).intChains n →ₗ[ℤ] (Y.toMFSet.cellMapFamily X).intChains (n + 1) :=
  (Y.toMFSet.cellMapFamily X).intChainsCircleShear w n ∘ₗ
    intChainsMap (Y.equivariantFamilyFst X) n

/-- `SymplecticGeometry.CircleMFSet.intTransfer` is the map of degree one
`SymplecticGeometry.MFSet.Family.intChainsCircleShear` after the map of chains of the first
component. -/
theorem intTransfer_def (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    intTransfer (Y := Y) X w n =
      (Y.toMFSet.cellMapFamily X).intChainsCircleShear w n ∘ₗ
        intChainsMap (Y.equivariantFamilyFst X) n :=
  (rfl)

/-- The transfer sends the summand of a generator `g` to the summand of the shift of its first
component, by `z ↦ z ⊗ w`. -/
@[simp]
theorem intTransfer_intChainsLof (w : PLCell.circle.orientation ⊤) {n : ℕ}
    (g : (Y.equivariantFamily X).Generator n) (z : (Y.base.cell g.idx).orientation ⊤) :
    intTransfer X w n ((Y.equivariantFamily X).intChainsLof g z) =
      (Y.toMFSet.cellMapFamily X).intChainsLof (g.map (Y.equivariantFamilyFst X)).circleShearShift
        ((Y.base.cell g.idx).orientationProdCircle w z) := by
  rw [intTransfer_def, LinearMap.comp_apply, intChainsMap_intChainsLof,
    intChainsCircleShear_intChainsLof]
  -- The index of `g.map _` is `g.idx` by definition (`Generator.map_idx`); `rw` cannot replace
  -- it, since the type of the orientation depends on it.
  rfl

/-- The transfer commutes with the differentials: the differential of the chains of the MF-set of
total cells after the transfer from degree `n + 1` is the transfer from degree `n` after the
differential of the equivariant chains. There is no sign, since the base comes first in the
product orientation. -/
theorem intDifferential_comp_intTransfer (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (Y.toMFSet.cellMapFamily X).intDifferential (n + 1) ∘ₗ intTransfer X w (n + 1) =
      intTransfer X w n ∘ₗ (Y.equivariantFamily X).intDifferential n := by
  rw [intTransfer_def, intTransfer_def, ← LinearMap.comp_assoc,
    intDifferential_comp_intChainsCircleShear, LinearMap.comp_assoc,
    intDifferential_comp_intChainsMap, LinearMap.comp_assoc]

/-! ### Naturality -/

variable {X' : Type w} [TopologicalSpace X'] [MulAction Circle X']

/-- The first component commutes with continuous equivariant maps `f : X → X'`: the first
component after the morphism of families of equivariant maps induced by `f` is the morphism of
families over the bases of the composite with `f`, after the first component. -/
theorem equivariantFamilyMap_comp_equivariantFamilyFst (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    (Y.equivariantFamilyMap f hf).comp (Y.equivariantFamilyFst X') =
      (Y.equivariantFamilyFst X).comp (Y.toMFSet.cellMapFamilyMap f).circleShearBase :=
  MFSet.Family.Hom.ext fun i σ => ContinuousMap.ext fun x => by
    rw [Hom.comp_app, Hom.comp_app, Hom.circleShearBase_app, MFSet.cellMapFamilyMap_app,
      ContinuousMap.comp_apply, equivariantFamilyFst_app_apply, equivariantFamilyFst_app_apply,
      equivariantFamilyMap_app, EquivariantCellMap.postcomp_map_apply]

/-- The transfer is natural in continuous equivariant maps `f : X → X'`: the map of chains of the
MF-set of total cells induced by `f` after the transfer is the transfer after the map of
equivariant chains induced by `f`. -/
theorem intTransfer_comp_intChainsMap (w : PLCell.circle.orientation ⊤) (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (n : ℕ) :
    Y.toMFSet.intChainsMap f (n + 1) ∘ₗ intTransfer X w n =
      intTransfer X' w n ∘ₗ intChainsMap (Y.equivariantFamilyMap f hf) n := by
  rw [intTransfer_def, intTransfer_def, MFSet.intChainsMap_def, ← LinearMap.comp_assoc,
    intChainsMap_comp_intChainsCircleShear, LinearMap.comp_assoc, LinearMap.comp_assoc,
    ← intChainsMap_comp, ← intChainsMap_comp, equivariantFamilyMap_comp_equivariantFamilyFst]

/-- The first component commutes with morphisms of circle MF-sets `f : Y ⟶ Z`: the first
component of the image of an equivariant map under `f` is the image of its first component under
`φ.circleShearBase` (`SymplecticGeometry.MFSet.Family.HomOver.circleShearBase`), for the morphism
`φ` of families of continuous maps of the MF-sets of total cells along `Hom.toMFSet f`, which is
`forget.map f`. -/
theorem equivariantFamilyFst_app_equivariantFamilyHomOver_app (f : Y ⟶ Z) (i : Y.base.ι)
    (σ : (Y.equivariantFamily X).obj i) :
    (Z.equivariantFamilyFst X).app ((Hom.base f).map i) ((equivariantFamilyHomOver X f).app i σ) =
      (MFSet.cellMapFamilyHomOver X (Hom.toMFSet f)).circleShearBase.app i
        ((Y.equivariantFamilyFst X).app i σ) :=
  ContinuousMap.ext fun x => by
    rw [HomOver.circleShearBase_app, MFSet.cellMapFamilyHomOver_app_apply,
      equivariantFamilyFst_app_apply, equivariantFamilyFst_app_apply, equivariantFamilyHomOver_app,
      EquivariantCellMap.pushforward_map_apply, Prod.map_fst, id_eq]
    -- Both sides are the first component of the map of `σ` at the inverse image of `x` under the
    -- isomorphism of total cells of `f`, which is that of `Hom.toMFSet f`.
    rw [Hom.toMFSet_iso]

/-- The transfer is natural in morphisms of circle MF-sets `f : Y ⟶ Z`: the map of chains of the
MF-sets of total cells induced by `Hom.toMFSet f`, which is `forget.map f`, after the transfer
is the transfer after the map of equivariant chains induced by `f`. -/
theorem intTransfer_comp_intChainsPushforward (w : PLCell.circle.orientation ⊤) (f : Y ⟶ Z)
    (n : ℕ) :
    MFSet.intChainsPushforward (X := X) (Hom.toMFSet f) (n + 1) ∘ₗ intTransfer X w n =
      intTransfer X w n ∘ₗ intChainsPushforward f n := by
  rw [intTransfer_def, intTransfer_def, MFSet.intChainsPushforward_def, ← LinearMap.comp_assoc,
    intChainsPushforward_comp_intChainsCircleShear, LinearMap.comp_assoc, LinearMap.comp_assoc,
    intChainsPushforward_comp_intChainsMap _ _ _ _
      fun i σ => (equivariantFamilyFst_app_equivariantFamilyHomOver_app f i σ).symm,
    intChainsPushforward_equivariantFamilyHomOver]

end Int

/-! ### The transfer over a commutative ring -/

section Chains

universe w'

-- The equivariant chains of `Y : CircleMFSet.{v}` on `X` have modules in a universe that
-- contains `v`, and the chains of `Y.toMFSet` on `X` in that of `X`; they are the same when
-- `X` lives in a universe that contains `v`.
variable {Y Z : CircleMFSet.{v}} {X X' : Type (max v w)} [TopologicalSpace X] [MulAction Circle X]
  [TopologicalSpace X'] [MulAction Circle X'] {R : Type w'} [CommRing R]

variable (X R) in
/-- The **transfer** over a commutative ring `R` from the equivariant chains of a circle MF-set
`Y` on `X` to the chains of its MF-set of total cells, for an orientation `w` of the model circle:
the map of complexes to the truncation `ChainComplex.truncate` of the chains of the MF-set of total
cells, whose module in degree `n` is that of degree `n + 1` and whose differentials are the same.
In degree `n` it is the map of chains over `R` of the first component
`SymplecticGeometry.CircleMFSet.equivariantFamilyFst`, followed by the map of degree one
`SymplecticGeometry.MFSet.Family.chainsCircleShear R w n` of the family of continuous maps of the
MF-set of total cells; both commute with the differentials, the latter with no sign
(`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear`). -/
def transfer (w : PLCell.circle.orientation ⊤) :
    Y.chains X R ⟶ ChainComplex.truncate.obj (Y.toMFSet.chains X R) where
  -- The module of the truncation in degree `n` is that of the chains in degree `n + 1`.
  f n := (ModuleCat.ofHom ((Y.toMFSet.cellMapFamily X).chainsCircleShear R w n ∘ₗ
    ((MFSet.Family.chainsMap R (Y.equivariantFamilyFst X)).f n).hom) :
      (Y.chains X R).X n ⟶ (Y.toMFSet.chains X R).X (n + 1))
  comm' := by
    rintro _ n rfl
    refine ModuleCat.hom_ext ?_
    rw [ChainComplex.truncate_obj_d, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_ofHom, ← LinearMap.comp_assoc, chains_d_comp_chainsCircleShear,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
      HomologicalComplex.Hom.comm]

variable (X R) in
/-- The transfer over `R` in degree `n`, at an element `x`, is the map of degree one
`SymplecticGeometry.MFSet.Family.chainsCircleShear R w n` after the map of chains over `R` of the
first component. -/
theorem transfer_f_hom_apply (w : PLCell.circle.orientation ⊤) (n : ℕ) (x : (Y.chains X R).X n) :
    ((transfer (Y := Y) X R w).f n).hom x =
      (Y.toMFSet.cellMapFamily X).chainsCircleShear R w n
        (((MFSet.Family.chainsMap R (Y.equivariantFamilyFst X)).f n).hom x) :=
  (rfl)

variable (X R) in
/-- The transfer over `R` is, in degree `n`, the base change of
`SymplecticGeometry.CircleMFSet.intTransfer w n`. -/
@[simp]
theorem transfer_f (w : PLCell.circle.orientation ⊤) (n : ℕ) :
    (transfer (Y := Y) X R w).f n = ModuleCat.ofHom ((intTransfer X w n).baseChange R) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [transfer_f_hom_apply, MFSet.Family.chainsMap_f, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
    chainsCircleShear_def, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, intTransfer_def]

variable (X R) in
/-- The transfer over `R` in degree `0` is killed by the differential from degree `1` to degree
`0` of the chains of the MF-set of total cells, the one differential that the truncation forgets:
the image of the transfer in degree `0` is a chain along the circle
(`SymplecticGeometry.MFSet.Family.chains_d_comp_chainsCircleShear_zero`). -/
@[reassoc]
theorem transfer_f_zero_comp_d (w : PLCell.circle.orientation ⊤) :
    (transfer (Y := Y) X R w).f 0 ≫ (Y.toMFSet.chains X R).d 1 0 = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, transfer_f_hom_apply, ← LinearMap.comp_apply,
    MFSet.Family.chains_d_comp_chainsCircleShear_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- The transfer over `R` is natural in continuous equivariant maps `f : X → X'`: the transfer
followed by the map of chains of the MF-set of total cells induced by `f` is the map of
equivariant chains induced by `f` followed by the transfer. -/
@[reassoc]
theorem transfer_comp_truncate_map_chainsMap (w : PLCell.circle.orientation ⊤) (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    transfer X R w ≫ ChainComplex.truncate.map (Y.toMFSet.chainsMap R f) =
      MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫ transfer X' R w := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    transfer_f, transfer_f, MFSet.chainsMap_f, MFSet.Family.chainsMap_f, ← ModuleCat.ofHom_comp,
    ← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
    intTransfer_comp_intChainsMap]

/-- The transfer over `R` is natural in morphisms of circle MF-sets `f : Y ⟶ Z`: the transfer
followed by the map of chains of the MF-sets of total cells induced by `Hom.toMFSet f`, which is
`forget.map f`, is the map of equivariant chains induced by `f` followed by the transfer. -/
@[reassoc]
theorem transfer_comp_truncate_map_chainsPushforward (w : PLCell.circle.orientation ⊤)
    (f : Y ⟶ Z) :
    transfer X R w ≫ ChainComplex.truncate.map (MFSet.chainsPushforward X R (Hom.toMFSet f)) =
      chainsPushforward X R f ≫ transfer X R w := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ChainComplex.truncate_map_f,
    transfer_f, transfer_f, MFSet.chainsPushforward_f, chainsPushforward_f,
    ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp, intTransfer_comp_intChainsPushforward]

end Chains

end CircleMFSet

end SymplecticGeometry

end

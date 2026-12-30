/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Section

/-!
# Pairing equivariant maps with a section

Let `Y` be a circle MF-set and `X`, `F` spaces with actions of `Circle`; the product `X × F`
carries the diagonal action. Two equivariant maps `σ` to `X` and `τ` to `F` over the same index
of `Y.base` pair to an equivariant map to `X × F`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`): its first component is the pair of
the first components of `σ` and `τ`, and its second component, in `Y.space`, is that of `σ`.
Pairing commutes with the restriction to faces.

A section `e` of the family of equivariant maps to `F`
(`SymplecticGeometry.MFSet.Family.Section`) therefore gives a morphism of families
`SymplecticGeometry.CircleMFSet.pairSection e` from the family of equivariant maps to `X` to that
of equivariant maps to `X × F`, which pairs an equivariant map over an index with the element of
`e` over it. Followed by the morphism of families induced by the projection `X × F → X`
(`SymplecticGeometry.CircleMFSet.equivariantFamilyMap` of `ContinuousMap.fst`), it is the
identity.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`: the pair of two equivariant maps over
  an index.
* `SymplecticGeometry.CircleMFSet.pairSection`: the morphism of families that pairs with a
  section.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_pair`: pairing commutes with the
  restriction to faces.
* `SymplecticGeometry.CircleMFSet.pairSection_comp_equivariantFamilyMap_fst`: pairing with a
  section and then projecting to `X` is the identity.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {X F : Type w} [TopologicalSpace X] [TopologicalSpace F]
  [MulAction Circle X] [MulAction Circle F]

namespace EquivariantCellMap

/-- The **pair** of an equivariant map `σ` to `X` and an equivariant map `τ` to `F` over the same
index: the equivariant map to `X × F` whose map sends a point `p` of the total cell to
`(((σ.map p).1, (τ.map p).1), (σ.map p).2)`. -/
def pair {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (τ : Y.EquivariantCellMap F i) :
    Y.EquivariantCellMap (X × F) i where
  map := ((ContinuousMap.fst.comp σ.map).prodMk (ContinuousMap.fst.comp τ.map)).prodMk
    (ContinuousMap.snd.comp σ.map)
  map_add p a b := by
    simp only [ContinuousMap.prod_eval, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, σ.map_add, τ.map_add, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk]
  snd_map p := σ.snd_map p

/-- The map of the pair of `σ` and `τ` at a point `p` is `(((σ.map p).1, (τ.map p).1),
(σ.map p).2)`. -/
@[simp]
theorem pair_map_apply {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (τ : Y.EquivariantCellMap F i) (p : (Y.circleCell i).total) :
    (σ.pair τ).map p = (((σ.map p).1, (τ.map p).1), (σ.map p).2) :=
  (rfl)

/-- The restriction of the pair of `σ` and `τ` to the face at a stratum of the base cell is the
pair of their restrictions. -/
@[simp]
theorem faceAt_pair {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (τ : Y.EquivariantCellMap F i)
    (t : (Y.base.cell i).Idx) : (σ.pair τ).faceAt t = (σ.faceAt t).pair (τ.faceAt t) :=
  EquivariantCellMap.ext fun x => by
    rw [faceAt_map_apply, pair_map_apply, pair_map_apply, faceAt_map_apply, faceAt_map_apply]

/-- Pairing `σ` with any `τ` and then composing with the projection `X × F → X` gives `σ`. -/
@[simp]
theorem pair_postcomp_fst {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (τ : Y.EquivariantCellMap F i)
    (hfst : ∀ (c : Circle) (x : X × F), ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    (σ.pair τ).postcomp ContinuousMap.fst hfst = σ :=
  EquivariantCellMap.ext fun p => by
    rw [postcomp_map_apply, pair_map_apply, ContinuousMap.fst_apply]

end EquivariantCellMap

variable (X) in
/-- The **pairing with a section** `e` of the family of equivariant maps to `F`: the morphism of
families from the equivariant maps to `X` to the equivariant maps to `X × F` that pairs an
equivariant map over an index with the element of `e` over that index
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair`). It commutes with the restrictions
since pairing does (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_pair`) and `e` is a
section. -/
def pairSection (e : (Y.equivariantFamily F).Section) :
    Y.equivariantFamily X ⟶ Y.equivariantFamily (X × F) where
  app i σ := EquivariantCellMap.pair σ (e.val i)
  app_res i t σ := by
    rw [equivariantFamily_res, equivariantFamily_res, EquivariantCellMap.faceAt_pair,
      ← e.res_val i t, equivariantFamily_res]

/-- The pairing with a section is, over an index, the pair with the element of the section. -/
@[simp]
theorem pairSection_app (e : (Y.equivariantFamily F).Section) (i : Y.base.ι)
    (σ : (Y.equivariantFamily X).obj i) :
    (pairSection X e).app i σ = EquivariantCellMap.pair σ (e.val i) :=
  (rfl)

variable (X) in
/-- The pairing with a section, followed by the morphism of families induced by the projection
`X × F → X`, is the identity of the family of equivariant maps to `X`. -/
@[reassoc (attr := simp)]
theorem pairSection_comp_equivariantFamilyMap_fst (e : (Y.equivariantFamily F).Section)
    (hfst : ∀ (c : Circle) (x : X × F), ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    pairSection X e ≫ Y.equivariantFamilyMap ContinuousMap.fst hfst =
      𝟙 (Y.equivariantFamily X) := by
  ext i σ
  rw [MFSet.Family.comp_app, pairSection_app, equivariantFamilyMap_app,
    EquivariantCellMap.pair_postcomp_fst, MFSet.Family.id_app]

end CircleMFSet

end SymplecticGeometry

end

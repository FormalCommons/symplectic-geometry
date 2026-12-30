/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Map

/-!
# Equivariant chains of a circle MF-set: functoriality in equivariant maps of the space

This file continues `SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Basic`,
where the equivariant chains of a circle MF-set `Y` on a space `X` with an action of `Circle` are
defined as the chains of the family of equivariant maps
`SymplecticGeometry.CircleMFSet.equivariantFamily` over the MF-set of bases `Y.base`.

The equivariant chains are functorial in continuous `Circle`-equivariant maps `f : X → X'`
[Pardon2016, §8.7]. Such a map acts on an equivariant map `σ` over an index by composition with
`f × id` on `X × Y.space` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.postcomp`); the
result is again equivariant since `f` is, and its second component is unchanged. Composition
commutes with the restriction to faces, which only precomposes `σ`, so this is a morphism of
families `SymplecticGeometry.CircleMFSet.equivariantFamilyMap`.

The map of equivariant chains induced by `f` is the map of chains of that morphism of families:
`SymplecticGeometry.MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf)` over a commutative
ring `R`, and `SymplecticGeometry.MFSet.Family.intChainsMap` and
`SymplecticGeometry.MFSet.Family.intChainComplexMap` over `ℤ`. Its identity and composition laws
are those of `SymplecticGeometry.MFSet.Family.chainsMap` together with those of
`SymplecticGeometry.CircleMFSet.equivariantFamilyMap`; the composition law is also stated over
`R`, in the direction in which `simp` can use it.

The equivariant maps of spaces are given as a continuous map `f : C(X, X')` with the equivariance
`∀ c x, f (c • x) = c • f x` as a separate hypothesis, as Mathlib has no bundled continuous
equivariant maps. This follows the functoriality of the chains of an MF-set in continuous maps,
`SymplecticGeometry.MFSet.CellMapFamily.postcomp` and `SymplecticGeometry.MFSet.chainsMap` in
`SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map`.

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.postcomp`: the composite of an equivariant
  map over an index with a continuous equivariant map of spaces on the first component.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyMap`: the morphism of families of equivariant
  maps induced by a continuous equivariant map of spaces.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_postcomp`: the restriction to a face
  commutes with composition.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.pair_postcomp_fst`: pairing an equivariant
  map with another and composing with the projection `X × F → X` gives the first one back.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyMap_id`,
  `SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_equivariantFamilyMap`: the identity
  and composition laws of the induced morphisms of families.
* `SymplecticGeometry.CircleMFSet.chainsMap_comp_chainsMap_equivariantFamilyMap`: the composite
  of the maps of equivariant chains over `R` induced by `f` and `f'` is the map induced by
  `f'.comp f`.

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

variable {Y : CircleMFSet.{v}} {X X' X'' : Type w} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace X''] [MulAction Circle X] [MulAction Circle X'] [MulAction Circle X'']

namespace EquivariantCellMap

/-- The **composite** of an equivariant map `σ` over an index with a continuous equivariant map
`f : X → X'`: the equivariant map over the same index whose map is that of `σ` followed by `f` on
the first component of `X × Y.space`. -/
def postcomp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) {i : Y.base.ι}
    (σ : Y.EquivariantCellMap X i) : Y.EquivariantCellMap X' i where
  map := (f.prodMap (ContinuousMap.id Y.space)).comp σ.map
  map_add p a b := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, σ.map_add]
    exact Prod.ext (hf _ _) rfl
  snd_map p := σ.snd_map p

/-- The map of the composite of `σ` with `f` is the map of `σ` followed by `f` on the first
component. -/
@[simp]
theorem postcomp_map_apply (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (p : (Y.circleCell i).total) :
    (σ.postcomp f hf).map p = (f (σ.map p).1, (σ.map p).2) :=
  (rfl)

/-- The composite of an equivariant map with the identity is the map itself. -/
@[simp]
theorem postcomp_id (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • x)
    {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) : σ.postcomp (ContinuousMap.id X) hid = σ :=
  (rfl)

/-- Composing with `f` and then with `f'` is composing with `f'.comp f`. -/
@[simp]
theorem postcomp_postcomp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    (f' : C(X', X'')) (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) {i : Y.base.ι}
    (σ : Y.EquivariantCellMap X i) :
    (σ.postcomp f hf).postcomp f' hf' =
      σ.postcomp (f'.comp f) (fun c x => by simp only [ContinuousMap.comp_apply, hf, hf']) :=
  (rfl)

/-- The restriction of the composite of `σ` with `f` to the face at a stratum of the base cell is
the composite of the restriction of `σ` with `f`. -/
@[simp]
theorem faceAt_postcomp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (t : (Y.base.cell i).Idx) :
    (σ.postcomp f hf).faceAt t = (σ.faceAt t).postcomp f hf :=
  EquivariantCellMap.ext fun x => by
    rw [faceAt_map_apply, postcomp_map_apply, postcomp_map_apply, faceAt_map_apply]

/-- Pairing `σ` with any `τ` and then composing with the projection `X × F → X` gives `σ`. -/
@[simp]
theorem pair_postcomp_fst {F : Type w} [TopologicalSpace F] [MulAction Circle F] {i : Y.base.ι}
    (σ : Y.EquivariantCellMap X i) (τ : Y.EquivariantCellMap F i)
    (hfst : ∀ (c : Circle) (x : X × F), ContinuousMap.fst (c • x) = c • ContinuousMap.fst x) :
    (σ.pair τ).postcomp ContinuousMap.fst hfst = σ :=
  EquivariantCellMap.ext fun p => by
    rw [postcomp_map_apply, pair_map_apply, ContinuousMap.fst_apply]

end EquivariantCellMap

variable (Y) in
/-- The **morphism of families of equivariant maps** induced by a continuous equivariant map
`f : X → X'`: over each index, the composite with `f`
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.postcomp`). It commutes with the restrictions
by `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_postcomp`. -/
def equivariantFamilyMap (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    Y.equivariantFamily X ⟶ Y.equivariantFamily X' where
  app _ σ := EquivariantCellMap.postcomp f hf σ
  app_res _ t σ := (EquivariantCellMap.faceAt_postcomp f hf σ t).symm

/-- The morphism of families induced by `f` is, over an index, the composite with `f`. -/
@[simp]
theorem equivariantFamilyMap_app (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (i : Y.base.ι)
    (σ : (Y.equivariantFamily X).obj i) :
    (Y.equivariantFamilyMap f hf).app i σ = EquivariantCellMap.postcomp (Y := Y) f hf σ :=
  (rfl)

variable (Y) in
/-- The morphism of families induced by the identity of `X` is the identity. -/
@[simp]
theorem equivariantFamilyMap_id (hid : ∀ (c : Circle) (x : X), ContinuousMap.id X (c • x) = c • x) :
    Y.equivariantFamilyMap (ContinuousMap.id X) hid = 𝟙 (Y.equivariantFamily X) := by
  -- The type of `hid` is not that of the hypothesis of `equivariantFamilyMap_app` at
  -- `ContinuousMap.id X` up to reducible unfolding, so `simp` needs the lemma applied to it.
  ext; simp [equivariantFamilyMap_app _ hid]

variable (Y) in
/-- The composite of the morphisms of families induced by `f` and by `f'` is the morphism induced
by `f'.comp f`. -/
@[reassoc (attr := simp)]
theorem equivariantFamilyMap_comp_equivariantFamilyMap (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X''))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    Y.equivariantFamilyMap f hf ≫ Y.equivariantFamilyMap f' hf' =
      Y.equivariantFamilyMap (f'.comp f)
        (fun c x => by simp only [ContinuousMap.comp_apply, hf, hf']) := by
  ext; simp

section Chains

universe w'

variable {R : Type w'} [CommRing R]

variable (Y R) in
/-- The map of equivariant chains over `R` induced by `f`, followed by the one induced by `f'`, is
the map induced by `f'.comp f`. -/
@[reassoc (attr := simp)]
theorem chainsMap_comp_chainsMap_equivariantFamilyMap (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) (f' : C(X', X''))
    (hf' : ∀ (c : Circle) (x : X'), f' (c • x) = c • f' x) :
    MFSet.Family.chainsMap R (Y.equivariantFamilyMap f hf) ≫
        MFSet.Family.chainsMap R (Y.equivariantFamilyMap f' hf') =
      MFSet.Family.chainsMap R (Y.equivariantFamilyMap (f'.comp f)
        (fun c x => by simp only [ContinuousMap.comp_apply, hf, hf'])) := by
  rw [← MFSet.Family.chainsMap_comp, equivariantFamilyMap_comp_equivariantFamilyMap]

end Chains

end CircleMFSet

end SymplecticGeometry

end

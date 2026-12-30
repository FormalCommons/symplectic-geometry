/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Map
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.Pushforward
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Map
public import SymplecticGeometry.Topology.FiberBundle.Principal.OrbitProd

/-!
# Equivariant chains of a circle MF-set: the orbit map to the orbit space

Let `Y` be a circle MF-set and `X` a space with an action of `Circle`. An equivariant map `σ` over
an index `i` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap`) is a map from the total cell
`Y.base.cell i × S¹` to `X × Y.space` that commutes with the translations of the circle factor.
Since the circle acts on `X × Y.space` diagonally, the class of `σ (n, a)` in the orbit space
`(X × Y.space)/S¹` does not depend on `a`; so `σ` determines the continuous map
`n ↦ [σ (n, 0)]` from the base cell to the orbit space
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap`) [Pardon2016, §8.7].

The face identifications of the MF-set of total cells `Y.toMFSet` are those of `Y.base` on the
first coordinate and only shift the circle coordinate
(`SymplecticGeometry.CircleMFSet.toMFSet_faceIso_apply`), so the orbit map of the restriction of
`σ` to a face is the restriction of its orbit map.
Hence the orbit maps form a morphism of families over `Y.base`,
`SymplecticGeometry.CircleMFSet.orbitFamilyHom`, from the family of equivariant maps
`Y.equivariantFamily X` to the family of continuous maps from the base cells to the orbit space,
`Y.base.cellMapFamily (orbitRel.Quotient Circle (X × Y.space))`.

The orbit map of `σ` lies over the map `n ↦ [Y.map i n]` to `Y.space/S¹`, and determines `σ`:
two equivariant maps with the same orbit map agree at `(n, 0)` up to an element of the circle that
fixes `Y.map i n`, hence is `1`, since the circle acts freely on `Y.space`. When the action on `X`
is continuous, every continuous map `x` from the base cell to `X` gives the equivariant map
`(n, a) ↦ (a • x n, a • Y.map i n)` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofMap`),
whose orbit map is `n ↦ [x n, Y.map i n]`.

The orbit maps are natural in continuous equivariant maps `f : X → X'`: the morphism of families
`SymplecticGeometry.CircleMFSet.equivariantFamilyMap` induced by `f`, followed by the orbit maps,
is the orbit maps followed by the morphism of families of continuous maps
`SymplecticGeometry.MFSet.cellMapFamilyMap` of the map of orbit spaces induced by `f × id`
(`SymplecticGeometry.orbitProdMap`, in
`SymplecticGeometry/Topology/FiberBundle/Principal/OrbitProd.lean`).

## Main definitions

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap`: the orbit map of an equivariant map
  over an index, from the base cell to the orbit space of `X × Y.space`.
* `SymplecticGeometry.CircleMFSet.orbitFamilyHom`: the morphism of families over `Y.base` given by
  the orbit maps.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.ofMap`: the equivariant map over an index
  with a given first component at the circle coordinate `0`.

## Main results

* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.mk_map_eq_orbitMap`: the orbit of
  `σ (n, a)` is the value of the orbit map at `n`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_faceAt`: the orbit map of the
  restriction to a face is the restriction of the orbit map.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitRelQuotientMap_snd_orbitMap`: the orbit
  map lies over `n ↦ [Y.map i n]`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_injective`: an equivariant map is
  determined by its orbit map.
* `SymplecticGeometry.CircleMFSet.EquivariantFamily.generator_ext_orbitMap`: generators of the
  family of equivariant maps with the same index and the same orbit map are equal.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_postcomp`: the orbit map of the
  composite with a continuous equivariant map `f` is the orbit map followed by the map of orbit
  spaces induced by `f × id`.
* `SymplecticGeometry.CircleMFSet.equivariantFamilyMap_comp_orbitFamilyHom`: the naturality of the
  orbit maps in continuous equivariant maps of `X`.
* `SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_pushforward_apply`: the orbit map of
  the image of an equivariant map under a morphism of circle MF-sets, read through the isomorphism
  of base cells and the map of spaces of the morphism.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory MulAction

namespace SymplecticGeometry

universe v w

namespace CircleMFSet

variable {Y : CircleMFSet.{v}} {X X' : Type w} [TopologicalSpace X] [TopologicalSpace X']
  [MulAction Circle X] [MulAction Circle X']

namespace EquivariantCellMap

/-- The **orbit map** of an equivariant map `σ` over an index `i`: the continuous map from the
base cell of `i` to the orbit space `(X × Y.space)/S¹` that sends `n` to the orbit of
`σ (n, 0)`. -/
def orbitMap {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) :
    C(Y.base.cell i, orbitRel.Quotient Circle (X × Y.space)) where
  toFun n := Quotient.mk _ (σ.map ((n, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total))
  continuous_toFun := continuous_quot_mk.comp
    (σ.map.continuous.comp (continuous_id.prodMk continuous_const))

/-- The orbit map of `σ` sends `n` to the orbit of `σ (n, 0)`. -/
theorem orbitMap_apply {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (n : Y.base.cell i) :
    σ.orbitMap n = Quotient.mk _ (σ.map ((n, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)) :=
  (rfl)

/-- The orbit of `σ p`, for a point `p = (n, a)` of the total cell, is the value of the orbit map
of `σ` at `n`: translating the circle coordinate moves `σ p` along its orbit. -/
@[simp]
theorem mk_map_eq_orbitMap {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (p : (Y.circleCell i).total) :
    (Quotient.mk _ (σ.map p) : orbitRel.Quotient Circle (X × Y.space)) = σ.orbitMap p.1 := by
  obtain ⟨n, a⟩ := p
  have h := σ.map_add n 0 a
  rw [zero_add] at h
  rw [orbitMap_apply, h]
  exact orbitRel.Quotient.quotient_smul_eq

/-- The orbit map of the restriction of `σ` to the face at a stratum `t` of the base cell is the
orbit map of `σ`, read through the inverse of the face identification `Y.base.faceIso i t`. -/
theorem orbitMap_faceAt {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) (t : (Y.base.cell i).Idx) :
    (σ.faceAt t).orbitMap =
      (Y.base.cellMapFamily (orbitRel.Quotient Circle (X × Y.space))).res i t σ.orbitMap :=
  ContinuousMap.ext fun n => by
    rw [orbitMap_apply, faceAt_map_apply, mk_map_eq_orbitMap, toMFSet_faceIso,
      MFSet.inv_circleShearFaceIso_apply_fst,
      MFSet.cellMapFamily_res_apply]

/-- The orbit map of the composite of `σ` with a continuous equivariant map `f : X → X'` is the
orbit map of `σ` followed by the map of orbit spaces induced by `f × id`. -/
@[simp]
theorem orbitMap_postcomp (f : C(X, X')) (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x)
    {i : Y.base.ι} (σ : Y.EquivariantCellMap X i) :
    (σ.postcomp f hf).orbitMap = (orbitProdMap Y.space f hf).comp σ.orbitMap :=
  ContinuousMap.ext fun n => by
    rw [orbitMap_apply, ContinuousMap.comp_apply, orbitMap_apply, postcomp_map_apply,
      orbitProdMap_mk]

/-- The orbit map of an equivariant map `σ` over `i` lies over the map `n ↦ [Y.map i n]`: the map of
orbit spaces `(X × Y.space)/S¹ → Y.space/S¹` induced by the second projection sends
`σ.orbitMap n` to the orbit of `Y.map i n`. -/
@[simp]
theorem orbitRelQuotientMap_snd_orbitMap {i : Y.base.ι} (σ : Y.EquivariantCellMap X i)
    (n : Y.base.cell i) :
    (MulActionHom.snd Circle X Y.space).orbitRelQuotientMap (σ.orbitMap n) =
      Quotient.mk _ (Y.map i n) := by
  rw [orbitMap_apply, MulActionHom.orbitRelQuotientMap_mk, MulActionHom.snd_apply,
    σ.snd_map_mk_zero]

/-- **Equivariant maps are determined by their orbit maps**: two equivariant maps over an index
with the same orbit map are equal. Their values at `(n, 0)` lie in one orbit and have the same
second component `Y.map i n`, on which the circle acts freely. -/
theorem orbitMap_injective {i : Y.base.ι} :
    Function.Injective (orbitMap : Y.EquivariantCellMap X i → _) := by
  intro σ τ h
  have h0 (n : Y.base.cell i) :
      σ.map ((n, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total) =
        τ.map ((n, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total) := by
    have hn := congrArg (fun φ => φ n) h
    simp only [orbitMap_apply] at hn
    obtain ⟨c, hc⟩ := orbitRel_apply.mp (Quotient.exact hn)
    have hc2 := congrArg Prod.snd hc
    rw [Prod.smul_snd, σ.snd_map, τ.snd_map] at hc2
    obtain rfl : c = 1 := IsCancelSMul.right_cancel c 1 _ (hc2.trans (one_smul Circle _).symm)
    simp only [one_smul] at hc
    exact hc.symm
  refine EquivariantCellMap.ext fun ⟨n, a⟩ => ?_
  have hσ := σ.map_add n 0 a
  have hτ := τ.map_add n 0 a
  rw [zero_add] at hσ hτ
  rw [hσ, hτ, h0]

/-- **The orbit map of the image of an equivariant map** `σ` under a morphism of circle MF-sets
`f : Y ⟶ Z`, at a point `n` of the base cell of `(Hom.base f).map i`: the orbit of the value of
`σ` at `(m, 0)`, where `m` is the image of `n` under the inverse of the isomorphism of base cells
`(Hom.base f).iso i`, with the map of spaces of `f` applied to the second component. -/
theorem orbitMap_pushforward_apply {Z : CircleMFSet.{v}} (f : Y ⟶ Z) {i : Y.base.ι}
    (σ : Y.EquivariantCellMap X i) (n : Z.base.cell ((Hom.base f).map i)) :
    (σ.pushforward f).orbitMap n =
      Quotient.mk _ (Prod.map id (Hom.spaceMap f)
        (σ.map ((inv ((Hom.base f).iso i) n, (0 : AddCircle (1 : ℝ))) :
          (Y.circleCell i).total))) := by
  rw [orbitMap_apply, pushforward_map_apply, CircleCell.Hom.inv_totalIso,
    CircleCell.Hom.totalIso_apply, CircleCell.inv_baseIso, Hom.cellHom_baseIso]
  set b : AddCircle (1 : ℝ) := CircleCell.Hom.shift (inv (Hom.cellHom f i)) n + 0
  have h := σ.map_add (inv ((Hom.base f).iso i) n) 0 b
  rw [zero_add] at h
  dsimp only
  rw [h]
  exact Quotient.sound (orbitRel_apply.mpr
    ⟨b.toCircle, Prod.ext rfl (Hom.spaceMap_smul f _ _).symm⟩)

variable [ContinuousSMul Circle X]

/-- The **equivariant map over an index `i` with first component `x`** at the circle coordinate
`0`: for a continuous map `x` from the base cell of `i` to `X`, the equivariant map that sends
`(n, a)` to `(a • x n, a • Y.map i n)`. It is `ofFst` of the map of the circle cell `(base, x)`. -/
def ofMap {i : Y.base.ι} (x : C(Y.base.cell i, X)) : Y.EquivariantCellMap X i :=
  ofFst (CircleCell.totalMap ⟨Y.base.cell i, x⟩) (CircleCell.totalMap_add ⟨Y.base.cell i, x⟩)

/-- The equivariant map with first component `x` is `ofFst` of the map of the circle cell
`(base, x)`. -/
theorem ofMap_eq_ofFst {i : Y.base.ι} (x : C(Y.base.cell i, X)) :
    ofMap x =
      ofFst (CircleCell.totalMap ⟨Y.base.cell i, x⟩) (CircleCell.totalMap_add ⟨Y.base.cell i, x⟩) :=
  (rfl)

/-- The map of the equivariant map with first component `x` is the pair of the maps of the circle
cells `(base, x)` and `Y.circleCell i`. -/
theorem ofMap_map {i : Y.base.ι} (x : C(Y.base.cell i, X)) :
    (ofMap x).map = (CircleCell.totalMap ⟨Y.base.cell i, x⟩).prodMk (Y.circleCell i).totalMap :=
  ContinuousMap.ext fun p => by
    rw [ofMap_eq_ofFst, ofFst_map_apply, ContinuousMap.prod_eval]

/-- The equivariant map with first component `x` sends `(n, a)` to `(a • x n, a • Y.map i n)`. -/
@[simp]
theorem ofMap_map_apply {i : Y.base.ι} (x : C(Y.base.cell i, X)) (p : (Y.circleCell i).total) :
    (ofMap x).map p = ((AddCircle.toCircle p.2) • x p.1, (Y.circleCell i).totalMap p) := by
  rw [ofMap_eq_ofFst, ofFst_map_apply, CircleCell.totalMap_apply]

/-- The orbit map of the equivariant map with first component `x` sends `n` to the orbit of
`(x n, Y.map i n)`. -/
@[simp]
theorem orbitMap_ofMap_apply {i : Y.base.ι} (x : C(Y.base.cell i, X)) (n : Y.base.cell i) :
    (ofMap x).orbitMap n = Quotient.mk _ (x n, Y.map i n) := by
  rw [orbitMap_apply, ofMap_map_apply, CircleCell.totalMap_apply, AddCircle.toCircle_zero,
    one_smul, one_smul]
  rfl

end EquivariantCellMap

namespace EquivariantFamily

/-- Two generators of the family of equivariant maps are equal when their indices agree and their
orbit maps agree at each point, read in the base cell of the second index by the cast along that
equality: an equivariant map is determined by its orbit map
(`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap_injective`).

The point is cast as in `SymplecticGeometry.CircleMFSet.EquivariantFamily.generator_ext`: when the
indices agree by definition, the cast of a point is the point by definition. -/
theorem generator_ext_orbitMap {n : ℕ} {g g' : (Y.equivariantFamily X).Generator n}
    (hidx : g.idx = g'.idx)
    (horbit : ∀ x : Y.base.cell g.idx, EquivariantCellMap.orbitMap (X := X) g.val x =
      EquivariantCellMap.orbitMap (X := X) g'.val
        (cast (congrArg (fun i => (Y.base.cell i : Type _)) hidx) x)) :
    g = g' := by
  obtain ⟨i, _, σ⟩ := g
  obtain ⟨j, _, τ⟩ := g'
  obtain rfl : i = j := hidx
  exact MFSet.Family.Generator.ext rfl ((cast_eq _ σ).trans (EquivariantCellMap.orbitMap_injective
    (ContinuousMap.ext fun x => (horbit x).trans (congrArg _ (cast_eq _ x)))))

end EquivariantFamily

variable (Y X) in
/-- The **orbit maps** of a circle MF-set `Y` on a space `X` with an action of `Circle`: the
morphism of families over `Y.base` from the family of equivariant maps to the family of continuous
maps from the base cells to the orbit space `(X × Y.space)/S¹`, which sends an equivariant map `σ`
to `n ↦ [σ (n, 0)]` (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.orbitMap`). -/
def orbitFamilyHom :
    Y.equivariantFamily X ⟶ Y.base.cellMapFamily (orbitRel.Quotient Circle (X × Y.space)) where
  app _ σ := EquivariantCellMap.orbitMap σ
  app_res _ t σ := EquivariantCellMap.orbitMap_faceAt σ t

/-- The orbit maps send an equivariant map `σ` to its orbit map. -/
@[simp]
theorem orbitFamilyHom_app (i : Y.base.ι) (σ : (Y.equivariantFamily X).obj i) :
    (Y.orbitFamilyHom X).app i σ = EquivariantCellMap.orbitMap (Y := Y) σ :=
  (rfl)

/-- The orbit maps send an equivariant map `σ` to the map `n ↦ [σ (n, 0)]`. -/
theorem orbitFamilyHom_app_apply (i : Y.base.ι) (σ : (Y.equivariantFamily X).obj i)
    (n : Y.base.cell i) :
    (Y.orbitFamilyHom X).app i σ n =
      Quotient.mk _ (EquivariantCellMap.map (X := X) σ
        ((n, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)) :=
  (rfl)

variable (Y) in
/-- The orbit maps are natural in continuous equivariant maps `f : X → X'`: composing with `f` and
then taking orbit maps is taking orbit maps and then composing with the map of orbit spaces
induced by `f × id`. -/
@[reassoc]
theorem equivariantFamilyMap_comp_orbitFamilyHom (f : C(X, X'))
    (hf : ∀ (c : Circle) (x : X), f (c • x) = c • f x) :
    Y.equivariantFamilyMap f hf ≫ Y.orbitFamilyHom X' =
      Y.orbitFamilyHom X ≫ Y.base.cellMapFamilyMap (orbitProdMap Y.space f hf) :=
  MFSet.Family.hom_ext fun i σ => by
    rw [MFSet.Family.comp_app, MFSet.Family.comp_app, MFSet.cellMapFamilyMap_app,
      orbitFamilyHom_app, orbitFamilyHom_app, equivariantFamilyMap_app,
      EquivariantCellMap.orbitMap_postcomp]

end CircleMFSet

end SymplecticGeometry

end

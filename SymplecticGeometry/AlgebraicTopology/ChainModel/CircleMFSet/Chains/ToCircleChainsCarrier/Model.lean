/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TriangulatedTransfer
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Pair

/-!
# The model map from a base cell times `ℂ` to the Borel line bundle

For a circle pair `P` with ambient space $X$, the Borel line bundle
$L_X = E(X) \times_{S^1} \mathbb C$ over $B(X)$ is `SymplecticGeometry.circleBorel.lineBundle P`,
and `SymplecticGeometry.circleBorel.lineBundleMk P` is the continuous map sending a point `x` of
$E(X)$ and `z : ℂ` to the class $[x, z]$ over the orbit of `x`.

Let `Y` be a circle MF-set, $F = ES^1$, and `e` a section of the family of equivariant maps of `Y`
to `F` (`CircleMFSet/Chains/Section.lean`). For an index `i` of the base of `Y` and an equivariant
map `σ` over `i` to $X$, the **model map**
`SymplecticGeometry.CircleMFSet.lineBundleModelMap P e σ` is
$$K_\sigma : \mathrm{cell}(i) \times \mathbb C \to L_X, \qquad
  (p, z) \mapsto [(\sigma(p, 0)_1, e_i(p, 0)_1), z].$$
For a generator of degree `n` of the equivariant chains of the standard simplicial circle MF-set,
the base cell is the simplex $\Delta^n$. This file proves:

* the projection of $K_\sigma$ to $B(X)$ is the map
  $k_\sigma : p \mapsto [\sigma(p, 0)_1, e_i(p, 0)_1]$ of
  `SymplecticGeometry.CircleMFSet.pairSectionOrbitFamilyHom`, after the first projection
  (`SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`);
* on $\mathrm{cell}(i) \times \{0\}$, $K_\sigma$ is the zero section
  `SymplecticGeometry.circleBorel.lineBundleZeroSection` after $k_\sigma$
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_prodMk_zero`);
* $K_\sigma$ sends $\mathrm{cell}(i) \times \mathbb C^*$ to the nonzero vectors, and
  $\mathrm{cell}(i) \times \{0\}$ to the zero section
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_mem_zeroSectionCompl_iff`), so it is a map
  of pairs from $(\mathrm{cell}(i) \times \mathbb C, \mathrm{cell}(i) \times \mathbb C^*)$ to Tau
  Ceti's Thom pair $(L_X, L_X \setminus 0)$
  (`SymplecticGeometry.CircleMFSet.lineBundleModelPairMap`).

These are the properties of the model map of the proof of [Pardon2016, Lemma 8.7.10] on which the
comparison of the cocycle `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` with the
cap product by the Thom cocycle rests.

## Main definitions

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap`: the model map $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelPairMap`: $K_\sigma$ as a map of pairs into the
  Thom pair of $L_X$.

## Main results

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_apply`: the pointwise formula for $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`: its projection to $B(X)$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_prodMk_zero`: its restriction to the
  zero section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti

namespace SymplecticGeometry

namespace CircleMFSet

open circleBorel

attribute [local instance] CirclePair.mulAction

variable {Y : CircleMFSet.{0}} (P : CirclePair.{0})
  (e : (Y.equivariantFamily (ULift.{0} circleUniversalSpace)).Section) {i : Y.base.ι}
  (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj i)

/-- **The model map from a base cell times `ℂ` to the Borel line bundle.** For a circle pair `P`
with ambient space $X$, a section `e` of the family of equivariant maps of `Y` to $F = ES^1$ and an
equivariant map `σ` to $X$ over an index `i`: the continuous map
$K_\sigma : \mathrm{cell}(i) \times \mathbb C \to L_X$ sending `(p, z)` to the class
$[(\sigma(p, 0)_1, e_i(p, 0)_1), z]$ of the Borel line bundle `lineBundle P`
(`lineBundleModelMap_apply`). -/
def lineBundleModelMap : C(Y.base.cell i × ℂ, TotalSpace (ULift.{0} ℂ) (lineBundle P)) :=
  (lineBundleMk P).comp (ContinuousMap.prodMap
    ⟨fun p ↦ ((EquivariantCellMap.map (X := (CirclePair.forget.obj P).fst) σ
        ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1,
      (EquivariantCellMap.map (e.val i) ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1),
      ((continuous_fst.comp ((EquivariantCellMap.map σ).continuous.comp
          (continuous_id.prodMk continuous_const))).prodMk
        (continuous_fst.comp ((EquivariantCellMap.map (e.val i)).continuous.comp
          (continuous_id.prodMk continuous_const))))⟩
    ⟨ULift.up, continuous_uliftUp⟩)

/-- The model map sends `(p, z)` to the class $[(\sigma(p, 0)_1, e_i(p, 0)_1), z]$. -/
theorem lineBundleModelMap_apply (x : Y.base.cell i × ℂ) :
    lineBundleModelMap P e σ x =
      lineBundleMk P (((EquivariantCellMap.map (X := (CirclePair.forget.obj P).fst) σ
          ((x.1, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1,
        (EquivariantCellMap.map (e.val i)
          ((x.1, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1), ULift.up x.2) :=
  (rfl)

/-- The model map lies over the map $k_\sigma$ of `pairSectionOrbitFamilyHom` at the first
coordinate. -/
theorem proj_lineBundleModelMap (x : Y.base.cell i × ℂ) :
    (lineBundleModelMap P e σ x).proj = (pairSectionOrbitFamilyHom _ e).app i σ x.1 := by
  rw [lineBundleModelMap_apply, proj_lineBundleMk]
  exact (pairSectionOrbitFamilyHom_app_apply _ e i σ x.1).symm

/-- **The projection of the model map.** The model map $K_\sigma$ followed by the projection of
the Borel line bundle to $B(X)$ is the first projection of $\mathrm{cell}(i) \times \mathbb C$
followed by the map $k_\sigma$ of `pairSectionOrbitFamilyHom`. -/
theorem thomPairProj_comp_lineBundleModelMap :
    (thomPairProj (ULift.{0} ℂ) (lineBundle P)).hom.comp (lineBundleModelMap P e σ) =
      ((pairSectionOrbitFamilyHom _ e).app i σ).comp ContinuousMap.fst :=
  ContinuousMap.ext fun x ↦ (thomPairProj_apply _ _ _).trans (proj_lineBundleModelMap P e σ x)

/-- The model map sends `(p, 0)` to the zero vector over $k_\sigma(p)$. -/
theorem lineBundleModelMap_mk_zero (p : Y.base.cell i) :
    lineBundleModelMap P e σ (p, 0) =
      zeroSection (ULift.{0} ℂ) (lineBundle P) ((pairSectionOrbitFamilyHom _ e).app i σ p) := by
  rw [lineBundleModelMap_apply, pairSectionOrbitFamilyHom_app_apply]
  -- `ULift.up 0` is the zero of `ULift ℂ` by definition (`ULift.zero_down`).
  exact lineBundleMk_zero _

/-- **The model map on the zero section.** On $\mathrm{cell}(i) \times \{0\}$, the model map
$K_\sigma$ is the map $k_\sigma$ of `pairSectionOrbitFamilyHom` followed by the zero section
`lineBundleZeroSection` of the Borel line bundle. -/
theorem lineBundleModelMap_comp_prodMk_zero :
    (lineBundleModelMap P e σ).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (TopPair.Hom.fst (lineBundleZeroSection.app P)).hom.comp
        ((pairSectionOrbitFamilyHom _ e).app i σ) :=
  ContinuousMap.ext fun p ↦ (lineBundleModelMap_mk_zero P e σ p).trans
    (lineBundleZeroSection_app_fst_apply _).symm

/-- The model map sends `(p, z)` to a nonzero vector exactly when `z` is nonzero. -/
theorem lineBundleModelMap_mem_zeroSectionCompl_iff (x : Y.base.cell i × ℂ) :
    lineBundleModelMap P e σ x ∈ zeroSectionCompl (ULift.{0} ℂ) (lineBundle P) ↔ x.2 ≠ 0 := by
  rw [mem_zeroSectionCompl, lineBundleModelMap_apply, Ne, lineBundleMk_snd_eq_zero_iff,
    ULift.ext_iff, ULift.zero_down]

/-- **The model map as a map of pairs.** The model map $K_\sigma$ sends
$\mathrm{cell}(i) \times \mathbb C^*$ to the nonzero vectors of `lineBundle P`, so it is a map of
pairs from $(\mathrm{cell}(i) \times \mathbb C, \mathrm{cell}(i) \times \mathbb C^*)$ to Tau Ceti's
Thom pair $(L_X, L_X \setminus 0)$. -/
def lineBundleModelPairMap :
    TopPair.ofSubset (X := TopCat.of (Y.base.cell i × ℂ)) {x | x.2 ≠ 0} ⟶
      thomPair (ULift.{0} ℂ) (lineBundle P) :=
  TopPair.ofSubsetMap (TopCat.ofHom (lineBundleModelMap P e σ))
    fun x hx ↦ (lineBundleModelMap_mem_zeroSectionCompl_iff P e σ x).2 hx

/-- On ambient spaces, `lineBundleModelPairMap` is the model map. -/
theorem lineBundleModelPairMap_fst :
    TopPair.Hom.fst (lineBundleModelPairMap P e σ) = TopCat.ofHom (lineBundleModelMap P e σ) :=
  TopPair.ofSubsetMap_fst _ _

end CircleMFSet

end SymplecticGeometry

end

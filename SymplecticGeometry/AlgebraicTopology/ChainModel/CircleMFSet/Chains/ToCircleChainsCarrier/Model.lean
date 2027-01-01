/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TriangulatedTransfer
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberEquiv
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
* $K_\sigma(p, z)$ is a zero vector exactly when $z = 0$
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_snd_eq_zero_iff`,
  `SymplecticGeometry.CircleMFSet.lineBundleModelMap_mem_zeroSectionCompl_iff`). So Tau Ceti's
  `TauCeti.thomPairMapOfNeZero` makes $K_\sigma$ a map of pairs from
  $(\mathrm{cell}(i) \times \mathbb C, \mathrm{cell}(i) \times \mathbb C^*)$ to the Thom pair
  $(L_X, L_X \setminus 0)$.
* on the face at a stratum `t` of the base cell, the model map of the restriction of `σ` is
  $K_\sigma$ after the **face rotation**
  `SymplecticGeometry.CircleMFSet.faceRotation Y i t`, $(q, z) \mapsto (n, r z)$, where `n` is the
  point of the face at `t` that the face identification of the bases sends to `q` and `r` is the
  unit complex number of minus the face shift `Y.faceShift i t n`
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`). The sign comes from the
  face identification of total cells, `(n, u) ↦ (faceIso i t n, faceShift i t n + u)`, through
  which `SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt` reads `σ`
  (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.faceAt_map_apply_mk_zero`). The face rotation
  keeps $z = 0$ and $z \neq 0$
  (`SymplecticGeometry.CircleMFSet.faceRotation_snd_eq_zero_iff`) and commutes with the scaling
  of `z` by real numbers, hence with the radial homotopy $(s, (q, z)) \mapsto (q, s z)$
  (`SymplecticGeometry.CircleMFSet.faceRotation_mk_smul`).

These are the properties of the model map of the proof of [Pardon2016, Lemma 8.7.10] on which the
comparison of the cocycle `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` with the
cap product by the Thom cocycle rests.

## Main definitions

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap`: the model map $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.faceRotation`: the face rotation $\varphi_t \times r_t$.

## Main results

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_apply`: the pointwise formula for $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`: its projection to $B(X)$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_prodMk_zero`: its restriction to the
  zero section.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`: the model map of the
  restriction of `σ` to a face is $K_\sigma$ after the face rotation.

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
    (ContinuousMap.fst.comp ((σ.pair (e.val i)).map.comp
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : AddCircle (1 : ℝ))))))
    ⟨ULift.up, continuous_uliftUp⟩)

/-- The model map sends `(p, z)` to the class $[(\sigma(p, 0)_1, e_i(p, 0)_1), z]$. -/
theorem lineBundleModelMap_apply (x : Y.base.cell i × ℂ) :
    lineBundleModelMap P e σ x =
      lineBundleMk P (((EquivariantCellMap.map (X := (CirclePair.forget.obj P).fst) σ
          ((x.1, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1,
        (EquivariantCellMap.map (e.val i)
          ((x.1, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1), ULift.up x.2) :=
  -- The first coordinate of the argument of `lineBundleMk P` is, by the definitions of
  -- `ContinuousMap.comp`, `ContinuousMap.prodMk` and `ContinuousMap.fst`, the first coordinate of
  -- `(σ.pair (e.val i)).map (x.1, 0)`, which `pair_map_apply` computes.
  by
  have h := congrArg Prod.fst (EquivariantCellMap.pair_map_apply σ (e.val i)
    ((x.1, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total))
  exact congrArg (lineBundleMk P) (Prod.ext h rfl)

/-- The model map lies over the map $k_\sigma$ of `pairSectionOrbitFamilyHom` at the first
coordinate. -/
@[simp]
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
@[simp]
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

/-- The model map sends `(p, z)` to a zero vector exactly when `z = 0`. -/
@[simp]
theorem lineBundleModelMap_snd_eq_zero_iff (x : Y.base.cell i × ℂ) :
    (lineBundleModelMap P e σ x).snd = 0 ↔ x.2 = 0 := by
  rw [lineBundleModelMap_apply, lineBundleMk_snd_eq_zero_iff, ULift.ext_iff, ULift.zero_down]

/-- The model map sends `(p, z)` to a nonzero vector exactly when `z` is nonzero. -/
theorem lineBundleModelMap_mem_zeroSectionCompl_iff (x : Y.base.cell i × ℂ) :
    lineBundleModelMap P e σ x ∈ zeroSectionCompl (ULift.{0} ℂ) (lineBundle P) ↔ x.2 ≠ 0 := by
  rw [mem_zeroSectionCompl, Ne, lineBundleModelMap_snd_eq_zero_iff]

/-! ### The model map on the faces of the base cell -/

variable (Y) in
/-- **The face rotation** at a stratum `t` of the base cell of an index `i` of `Y`: the continuous
map $\varphi_t \times r_t$ from $\mathrm{cell}(i_t) \times \mathbb C$ to
$\mathrm{cell}(i) \times \mathbb C$, where $i_t$ is the face index `Y.base.faceIdx i t`, sending
`(q, z)` to `(n, r * z)`. Here `n` is the point of the face at `t` that the face identification of
the bases `Y.base.faceIso i t` sends to `q`, and `r` is the unit complex number of minus the face
shift `Y.faceShift i t n` (`faceRotation_apply`). -/
def faceRotation (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    C(Y.base.cell (Y.base.faceIdx i t) × ℂ, Y.base.cell i × ℂ) where
  toFun x := ((inv (Y.base.faceIso i t) x.1).val,
    ((-Y.faceShift i t (inv (Y.base.faceIso i t) x.1)).toCircle : ℂ) * x.2)
  continuous_toFun := by
    have hn : Continuous fun x : Y.base.cell (Y.base.faceIdx i t) × ℂ ↦
        inv (Y.base.faceIso i t) x.1 :=
      (ContinuousMap.ofClass (ConcreteCategory.hom (inv (Y.base.faceIso i t)))).continuous.comp
        continuous_fst
    exact (continuous_subtypeVal.comp hn).prodMk
      ((AddCircle.continuous_toCircle.comp
        ((Y.isPLMap_faceShift i t).continuous.comp hn).neg).subtypeVal.mul continuous_snd)

variable (Y) in
/-- The face rotation sends `(q, z)` to `(n, (-faceShift i t n).toCircle * z)`, where `n` is the
point of the face at `t` that `Y.base.faceIso i t` sends to `q`. -/
theorem faceRotation_apply (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (x : Y.base.cell (Y.base.faceIdx i t) × ℂ) :
    faceRotation Y i t x = ((inv (Y.base.faceIso i t) x.1).val,
      ((-Y.faceShift i t (inv (Y.base.faceIso i t) x.1)).toCircle : ℂ) * x.2) :=
  (rfl)

variable (Y) in
/-- The face rotation sends `(q, z)` to a point with second coordinate zero exactly when `z = 0`:
it maps $\mathrm{cell}(i_t) \times \{0\}$ and $\mathrm{cell}(i_t) \times \mathbb C^*$ into
$\mathrm{cell}(i) \times \{0\}$ and $\mathrm{cell}(i) \times \mathbb C^*$. -/
@[simp]
theorem faceRotation_snd_eq_zero_iff (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (x : Y.base.cell (Y.base.faceIdx i t) × ℂ) : (faceRotation Y i t x).2 = 0 ↔ x.2 = 0 := by
  simp only [faceRotation_apply, mul_eq_zero, Circle.coe_ne_zero, false_or]

variable (Y) in
/-- **The face rotation commutes with the radial homotopy**: scaling the fibre coordinate by a
real number `s` before or after the face rotation gives the same point. -/
theorem faceRotation_mk_smul (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (x : Y.base.cell (Y.base.faceIdx i t) × ℂ) (s : ℝ) :
    faceRotation Y i t (x.1, s • x.2) =
      ((faceRotation Y i t x).1, s • (faceRotation Y i t x).2) := by
  simp only [faceRotation_apply, mul_smul_comm]

/-- **The model map on a face.** The model map of the restriction of `σ` to the face at a stratum
`t` of the base cell is the model map of `σ` after the face rotation at `t`:
$K_{\sigma|_t}(q, z) = K_\sigma(n, r \cdot z)$, where `n` is the point of the face at `t` that
`Y.base.faceIso i t` sends to `q` and `r` is the rotation by minus the face shift at `n`. -/
theorem lineBundleModelMap_res_apply (t : (Y.base.cell i).Idx)
    (x : Y.base.cell (Y.base.faceIdx i t) × ℂ) :
    lineBundleModelMap P e ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ) x =
      lineBundleModelMap P e σ (faceRotation Y i t x) := by
  rw [lineBundleModelMap_apply, lineBundleModelMap_apply, faceRotation_apply, ← e.res_val i t,
    equivariantFamily_res, equivariantFamily_res, EquivariantCellMap.faceAt_map_apply_mk_zero,
    EquivariantCellMap.faceAt_map_apply_mk_zero, Prod.smul_fst, Prod.smul_fst]
  -- Moving both coordinates of a point of $E(X)$ by `g` moves the vector by `g`. The action of
  -- `Circle` on `totalSpace P` is that of the product (`totalSpace` is `TopCat.of` of it), so
  -- `g • (a, b)` is `(g • a, g • b)` by definition.
  have key (g : Circle) (a : (CirclePair.forget.obj P).fst) (b : ULift.{0} circleUniversalSpace)
      (z : ℂ) : lineBundleMk P (((g • a, g • b) : totalSpace P), ULift.up z) =
        lineBundleMk P (((a, b) : totalSpace P), ULift.up ((g : ℂ) * z)) :=
    (lineBundleMk_smul g ((a, b) : totalSpace P) (ULift.up z)).trans
      (congrArg (lineBundleMk P) (Prod.ext rfl (ULift.ext (Circle.smul_def g z))))
  exact key _ _ _ _

/-- **The model map on a face**, as an equality of continuous maps: the model map of the
restriction of `σ` to the face at `t` is the face rotation at `t` followed by the model map of
`σ`. -/
theorem lineBundleModelMap_comp_faceRotation (t : (Y.base.cell i).Idx) :
    (lineBundleModelMap P e σ).comp (faceRotation Y i t) =
      lineBundleModelMap P e ((Y.equivariantFamily (CirclePair.forget.obj P).fst).res i t σ) :=
  ContinuousMap.ext fun x ↦ (lineBundleModelMap_res_apply P e σ t x).symm

end CircleMFSet

end SymplecticGeometry

end

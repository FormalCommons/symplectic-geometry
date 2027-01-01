/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Chains.TriangulatedTransfer
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberEquiv
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.Homotopy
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
  $(L_X, L_X \setminus 0)$;
* on the unit circle, read through $(p, a) \mapsto (p, \mathrm{toCircle}(a))$
  (`SymplecticGeometry.CircleMFSet.totalCellUnitCircleMap`), $K_\sigma$ is the first component
  $\psi$ of `EquivariantCellMap.pair σ (e.val i)`, a map from the total cell
  $\mathrm{cell}(i) \times S^1$ to $E(X)$, followed by the inclusion
  `SymplecticGeometry.circleBorel.sphereBundleInclHom` of $E(X)$ as the unit circle bundle
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_totalCellUnitCircleMap`). Pointwise,
  $[\psi(p, a), 1] = [\psi(p, 0), \mathrm{toCircle}(a)]$: by equivariance $\psi(p, a)$ is
  $\psi(p, 0)$ moved by $\mathrm{toCircle}(a)$
  (`SymplecticGeometry.CircleMFSet.EquivariantCellMap.map_mk_eq_smul`), and then
  `SymplecticGeometry.circleBorel.coe_sphereBundleHomeomorph_smul` applies;
* $K_\sigma$ intertwines the radial homotopy
  $(t, (p, a)) \mapsto (p, t \cdot \mathrm{toCircle}(a))$
  (`SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy`) with the homotopy
  `SymplecticGeometry.circleBorel.sphereBundleHomotopy P` along $\psi$
  (`SymplecticGeometry.CircleMFSet.ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy`), in the
  form that Tau Ceti's `TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm` takes, so that
  the chain homotopies of the two homotopies commute with $\psi_*$ and $(K_\sigma)_*$. This uses
  that $K_\sigma$ is linear in the fibre coordinate
  (`SymplecticGeometry.CircleMFSet.lineBundleModelMap_smul`).

These are the properties of the model map of the proof of [Pardon2016, Lemma 8.7.10] on which the
comparison of the cocycle `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` with the
cap product by the Thom cocycle rests.

## Main definitions

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap`: the model map $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy`: the radial homotopy from
  $(p, a) \mapsto (p, 0)$ to $(p, a) \mapsto (p, \mathrm{toCircle}(a))$.

## Main results

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_apply`: the pointwise formula for $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`: its projection to $B(X)$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_prodMk_zero`: its restriction to the
  zero section.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_totalCellUnitCircleMap`: on the unit
  circle, it is the inclusion of the unit circle bundle after $\psi$.
* `SymplecticGeometry.CircleMFSet.ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy`: it
  intertwines the radial homotopy with `circleBorel.sphereBundleHomotopy`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.10
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory TauCeti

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

/-- The model map is linear in the fibre coordinate: $K_\sigma(p, t z)$ is `t` times
$K_\sigma(p, z)$ in the fibre over $k_\sigma(p)$, for a real number `t`. -/
theorem lineBundleModelMap_smul (t : ℝ) (x : Y.base.cell i × ℂ) :
    lineBundleModelMap P e σ (x.1, t • x.2) =
      TotalSpace.mk' (ULift.{0} ℂ) (lineBundleModelMap P e σ x).proj
        (t • (lineBundleModelMap P e σ x).snd) := by
  rw [lineBundleModelMap_apply, lineBundleModelMap_apply]
  exact lineBundleMk_smul (P := P) t (_, ULift.up x.2)

/-! ### The model map on the unit circle -/

variable (Y i) in
/-- The map $(p, a) \mapsto (p, 0)$ from the total cell $\mathrm{cell}(i) \times S^1$ to
$\mathrm{cell}(i) \times \mathbb C$. -/
def totalCellZeroMap : C((Y.circleCell i).total, Y.base.cell i × ℂ) :=
  ContinuousMap.fst.prodMk (ContinuousMap.const _ 0)

/-- The map `totalCellZeroMap` sends `(p, a)` to `(p, 0)`. -/
theorem totalCellZeroMap_apply (x : (Y.circleCell i).total) :
    totalCellZeroMap Y i x = (x.1, 0) :=
  (rfl)

variable (Y i) in
/-- The map $(p, a) \mapsto (p, \mathrm{toCircle}(a))$ from the total cell
$\mathrm{cell}(i) \times S^1$ onto $\mathrm{cell}(i)$ times the unit circle of $\mathbb C$, the
circle factor read through `AddCircle.toCircle`. -/
def totalCellUnitCircleMap : C((Y.circleCell i).total, Y.base.cell i × ℂ) :=
  ContinuousMap.fst.prodMk ((⟨fun a : AddCircle (1 : ℝ) ↦ (a.toCircle : ℂ), by fun_prop⟩ :
    C(AddCircle (1 : ℝ), ℂ)).comp ContinuousMap.snd)

/-- The map `totalCellUnitCircleMap` sends `(p, a)` to `(p, a.toCircle)`. -/
theorem totalCellUnitCircleMap_apply (x : (Y.circleCell i).total) :
    totalCellUnitCircleMap Y i x = (x.1, (x.2.toCircle : ℂ)) :=
  (rfl)

/-- **The model map on the unit circle, pointwise.** $K_\sigma(p, \mathrm{toCircle}(a))$ is the
point `sphereBundleHomeomorph P` of the first component $\psi(p, a)$ of the pair of `σ` and
$e_i$ at `(p, a)`, the class $[\psi(p, a), 1]$. Indeed
$\psi(p, a) = \mathrm{toCircle}(a) \cdot \psi(p, 0)$ by equivariance, and
$[u \cdot v, 1] = [v, u]$ for `u : Circle` (`coe_sphereBundleHomeomorph_smul`). -/
theorem lineBundleModelMap_mk_toCircle (p : Y.base.cell i) (a : AddCircle (1 : ℝ)) :
    lineBundleModelMap P e σ (p, (a.toCircle : ℂ)) =
      sphereBundleHomeomorph P ((σ.pair (e.val i)).map ((p, a) : (Y.circleCell i).total)).1 := by
  have h := coe_sphereBundleHomeomorph_smul (P := P) (((σ.pair (e.val i)).map
    ((p, (0 : AddCircle (1 : ℝ))) : (Y.circleCell i).total)).1) a.toCircle
  rw [EquivariantCellMap.map_mk_eq_smul, Prod.smul_fst]
  -- `h` states the goal's right side with the action of `Circle` on `totalSpace P`, which is by
  -- definition the action on the product that `Prod.smul_fst` leaves in the goal.
  refine Eq.trans ?_ h.symm
  rw [lineBundleModelMap_apply, lineBundleMk_apply, EquivariantCellMap.pair_map_apply]

/-- **The model map on the unit circle.** On $\mathrm{cell}(i) \times S^1$, read in
$\mathrm{cell}(i) \times \mathbb C$ through `totalCellUnitCircleMap`, the model map $K_\sigma$ is
the first component $\psi$ of the pair of `σ` and $e_i$, a map from the total cell to $E(X)$,
followed by the inclusion `sphereBundleInclHom P` of $E(X)$ as the unit circle bundle. -/
theorem lineBundleModelMap_comp_totalCellUnitCircleMap :
    (lineBundleModelMap P e σ).comp (totalCellUnitCircleMap Y i) =
      (sphereBundleInclHom P).hom.comp (ContinuousMap.fst.comp (σ.pair (e.val i)).map) :=
  ContinuousMap.ext fun x ↦ (congrArg (lineBundleModelMap P e σ)
    (totalCellUnitCircleMap_apply x)).trans <| (lineBundleModelMap_mk_toCircle P e σ x.1 x.2).trans
      (sphereBundleInclHom_apply _).symm

variable (Y i) in
/-- **The radial homotopy** $(t, (p, a)) \mapsto (p, t \cdot \mathrm{toCircle}(a))$ from
`totalCellZeroMap`, $(p, a) \mapsto (p, 0)$, to `totalCellUnitCircleMap`,
$(p, a) \mapsto (p, \mathrm{toCircle}(a))$: the straight line from the zero section to the unit
circle in the fibre $\mathbb C$ of $\mathrm{cell}(i) \times \mathbb C$. -/
def totalCellRadialHomotopy :
    TopCat.Homotopy (TopCat.ofHom (totalCellZeroMap Y i))
      (TopCat.ofHom (totalCellUnitCircleMap Y i)) where
  toFun p := (p.2.1, ((p.1 : ℝ) : ℂ) * (p.2.2.toCircle : ℂ))
  continuous_toFun := by fun_prop
  map_zero_left x := by simp [totalCellZeroMap_apply]
  map_one_left x := by simp [totalCellUnitCircleMap_apply]

/-- The radial homotopy sends `(t, (p, a))` to `(p, t * a.toCircle)`. -/
theorem totalCellRadialHomotopy_apply (p : unitInterval × (Y.circleCell i).total) :
    totalCellRadialHomotopy Y i p = (p.2.1, ((p.1 : ℝ) : ℂ) * (p.2.2.toCircle : ℂ)) :=
  (rfl)

/-- **The model map intertwines the two homotopies, pointwise.** The homotopy
`sphereBundleHomotopy P`, $(t, v) \mapsto t \cdot [v, 1]$, at the point $\psi(x)$, the first
component of the pair of `σ` and $e_i$ at `x`, is the model map $K_\sigma$ after the radial homotopy
`totalCellRadialHomotopy`: both send `(t, (p, a))` to
$[\psi(p, 0), t \cdot \mathrm{toCircle}(a)]$. -/
theorem sphereBundleHomotopy_fst_apply_pair_map_fst
    (p : unitInterval × (Y.circleCell i).total) :
    (sphereBundleHomotopy P).fst (p.1, ((σ.pair (e.val i)).map p.2).1) =
      lineBundleModelMap P e σ (totalCellRadialHomotopy Y i p) := by
  obtain ⟨t, q, a⟩ := p
  rw [sphereBundleHomotopy_fst_apply, totalCellRadialHomotopy_apply]
  -- Reduce the projections of the pairs `(t, (q, a))`.
  dsimp only
  rw [← lineBundleModelMap_mk_toCircle, ← lineBundleModelMap_smul, Complex.real_smul]

/-- **The model map intertwines the two homotopies.** The first component $\psi$ of the pair of
`σ` and $e_i$, from the total cell to $E(X)$, followed by the homotopy `sphereBundleHomotopy P`
from the zero section under the Borel projection to the inclusion of the unit circle bundle, is
the radial homotopy `totalCellRadialHomotopy` followed by the model map $K_\sigma$. This is the
hypothesis of Tau Ceti's `TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`, so the
chain homotopies of the two homotopies commute with $\psi_*$ and $(K_\sigma)_*$. -/
theorem ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy :
    TopCat.ofHom (X := TopCat.of (Y.circleCell i).total)
        (Y := ((circleBorel.total ⋙ CirclePair.forget).obj P).fst)
        (ContinuousMap.fst.comp (σ.pair (e.val i)).map) ▷ TopCat.I ≫
        (sphereBundleHomotopy P).fst.h =
      (totalCellRadialHomotopy Y i).h ≫
        TopCat.ofHom (Y := (lineBundlePair.obj P).fst) (lineBundleModelMap P e σ) := by
  ext p
  rw [TopCat.comp_app, TopCat.comp_app, TopCat.Homotopy.h_hom_apply,
    TopCat.Homotopy.h_hom_apply, TopCat.whiskerRight_apply, TopCat.ofHom_apply]
  exact (sphereBundleHomotopy_fst_apply_pair_map_fst P e σ (TopCat.I.homeomorph p.2, p.1)).trans
    (TopCat.ofHom_apply _ _).symm

end CircleMFSet

end SymplecticGeometry

end

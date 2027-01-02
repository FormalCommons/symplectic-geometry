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
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Comparison
import SymplecticGeometry.CategoryTheory.ConcreteCategory.EqToHom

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
  `SymplecticGeometry.CircleMFSet.pairSectionBorelFamilyHom`, after the first projection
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
  (`SymplecticGeometry.CircleMFSet.faceRotation_mk_smul`);
* as maps of pairs out of pairs with empty subspace
  (`SymplecticGeometry.CircleMFSet.lineBundleModelPairMap`,
  `SymplecticGeometry.CircleMFSet.pairSectionBorelPairMap`, with the first projection
  `TopPair.ofSubsetEmptyFst` and the zero section `TopPair.ofSubsetEmptyZeroSection` of
  $\mathrm{cell}(i) \times \mathbb C$),
  $K_\sigma$ lies over $k_\sigma$
  (`SymplecticGeometry.CircleMFSet.lineBundleModelPairMap_comp_lineBundleProj`) and is the zero
  section after $k_\sigma$ on $\mathrm{cell}(i) \times \{0\}$
  (`SymplecticGeometry.CircleMFSet.ofSubsetEmptyZeroSection_comp_lineBundleModelPairMap`), which is
  the form that the naturality of the cap product along $K_\sigma$ takes. As maps of pairs,
  `totalCellZeroMap` is the first projection followed by the zero section
  (`SymplecticGeometry.CircleMFSet.ofSubsetMap_totalCellZeroMap`), and the unit-circle form of
  $K_\sigma$ holds on ambient spaces
  (`ofSubsetMap_totalCellUnitCircleMap_fst_comp_lineBundleModelPairMap_fst`);
* capping with the pull-back $K_\sigma^*\tau$ of the Thom cochain
  `SymplecticGeometry.circleBorel.thomCochain R P` and pushing forward along the first projection
  is the chain map `SymplecticGeometry.CircleMFSet.modelThomCapMap`, from the chains of
  $\mathrm{cell}(i) \times \mathbb C$ to those of $\mathrm{cell}(i)$ placed two degrees higher.
  Pushing forward along $K_\sigma$, capping with the Thom cochain and projecting to $B(X)$ is
  `modelThomCapMap` followed by $(k_\sigma)_*$
  (`singularChainComplexMap_lineBundleModelPairMap_comp_absolutePushforwardCapChainMap`), and
  `modelThomCapMap` is natural along maps over maps of base cells that pull $K_\sigma$ back to
  $K_{\sigma'}$ (`SymplecticGeometry.CircleMFSet.modelThomCapMap_naturality`). Both are instances
  of `TopPair.absolutePushforwardCapChainMap_naturality`.

These are the properties of the model map of the proof of [Pardon2016, Lemma 8.7.10] on which the
comparison of the cocycle `SymplecticGeometry.CircleMFSet.transferTriangulationCocycle` with the
cap product by the Thom cocycle rests.

## Main definitions

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap`: the model map $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.totalCellRadialHomotopy`: the radial homotopy from
  $(p, a) \mapsto (p, 0)$ to $(p, a) \mapsto (p, \mathrm{toCircle}(a))$.
* `SymplecticGeometry.CircleMFSet.faceRotation`: the face rotation $\varphi_t \times r_t$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelPairMap`,
  `SymplecticGeometry.CircleMFSet.pairSectionBorelPairMap`: $K_\sigma$ and $k_\sigma$ as maps of
  pairs with empty subspaces.
* `SymplecticGeometry.CircleMFSet.modelThomCapMap`: the cap product with $K_\sigma^*\tau$
  followed by the push-forward along the first projection.

## Main results

* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_apply`: the pointwise formula for $K_\sigma$.
* `SymplecticGeometry.CircleMFSet.thomPairProj_comp_lineBundleModelMap`: its projection to $B(X)$.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_prodMk_zero`: its restriction to the
  zero section.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_totalCellUnitCircleMap`: on the unit
  circle, it is the inclusion of the unit circle bundle after $\psi$.
* `SymplecticGeometry.CircleMFSet.ofHom_pair_map_fst_whiskerRight_sphereBundleHomotopy`: it
  intertwines the radial homotopy with `circleBorel.sphereBundleHomotopy`.
* `SymplecticGeometry.CircleMFSet.lineBundleModelMap_comp_faceRotation`: the model map of the
  restriction of `σ` to a face is $K_\sigma$ after the face rotation.
* `singularChainComplexMap_lineBundleModelPairMap_comp_absolutePushforwardCapChainMap`:
  naturality of the cap product with the Thom cochain along $K_\sigma$ over $k_\sigma$.
* `SymplecticGeometry.CircleMFSet.modelThomCapMap_naturality`: naturality of `modelThomCapMap`
  along maps over maps of base cells.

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

/-- The model map lies over the map $k_\sigma$ of `pairSectionBorelFamilyHom` at the first
coordinate. -/
@[simp]
theorem proj_lineBundleModelMap (x : Y.base.cell i × ℂ) :
    (lineBundleModelMap P e σ x).proj = (pairSectionBorelFamilyHom P e).app i σ x.1 := by
  rw [lineBundleModelMap_apply, proj_lineBundleMk]
  exact (pairSectionBorelFamilyHom_app_apply P e i σ x.1).symm

/-- **The projection of the model map.** The model map $K_\sigma$ followed by the projection of
the Borel line bundle to $B(X)$ is the first projection of $\mathrm{cell}(i) \times \mathbb C$
followed by the map $k_\sigma$ of `pairSectionBorelFamilyHom`. -/
theorem thomPairProj_comp_lineBundleModelMap :
    (thomPairProj (ULift.{0} ℂ) (lineBundle P)).hom.comp (lineBundleModelMap P e σ) =
      ((pairSectionBorelFamilyHom P e).app i σ).comp ContinuousMap.fst :=
  ContinuousMap.ext fun x ↦ (thomPairProj_apply _ _ _).trans (proj_lineBundleModelMap P e σ x)

/-- The model map sends `(p, 0)` to the zero vector over $k_\sigma(p)$. -/
@[simp]
theorem lineBundleModelMap_mk_zero (p : Y.base.cell i) :
    lineBundleModelMap P e σ (p, 0) =
      zeroSection (ULift.{0} ℂ) (lineBundle P) ((pairSectionBorelFamilyHom P e).app i σ p) := by
  rw [lineBundleModelMap_apply, pairSectionBorelFamilyHom_app_apply]
  -- `ULift.up 0` is the zero of `ULift ℂ` by definition (`ULift.zero_down`).
  exact lineBundleMk_zero _

/-- **The model map on the zero section.** On $\mathrm{cell}(i) \times \{0\}$, the model map
$K_\sigma$ is the map $k_\sigma$ of `pairSectionBorelFamilyHom` followed by the zero section
`lineBundleZeroSection` of the Borel line bundle. -/
theorem lineBundleModelMap_comp_prodMk_zero :
    (lineBundleModelMap P e σ).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      (TopPair.Hom.fst (lineBundleZeroSection.app P)).hom.comp
        ((pairSectionBorelFamilyHom P e).app i σ) :=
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
  exact lineBundleMk_real_smul (P := P) t (_, ULift.up x.2)

/-! ### The model map on the unit circle -/

variable (Y i) in
/-- The map $(p, a) \mapsto (p, 0)$ from the total cell $\mathrm{cell}(i) \times S^1$ to
$\mathrm{cell}(i) \times \mathbb C$. -/
def totalCellZeroMap : C((Y.circleCell i).total, Y.base.cell i × ℂ) :=
  ContinuousMap.fst.prodMk (ContinuousMap.const _ 0)

/-- The map `totalCellZeroMap` sends `(p, a)` to `(p, 0)`. -/
@[simp]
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
@[simp]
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
  rw [lineBundleModelMap_apply, EquivariantCellMap.pair_map_apply]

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
    ContinuousMap.Homotopy (totalCellZeroMap Y i) (totalCellUnitCircleMap Y i) where
  toFun p := (p.2.1, ((p.1 : ℝ) : ℂ) * (p.2.2.toCircle : ℂ))
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- The radial homotopy sends `(t, (p, a))` to `(p, t * a.toCircle)`. -/
@[simp]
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
      TopCat.Homotopy.h (f₀ := TopCat.ofHom (X := TopCat.of (Y.circleCell i).total)
          (Y := TopCat.of (Y.base.cell i × ℂ)) (totalCellZeroMap Y i))
          (f₁ := TopCat.ofHom (totalCellUnitCircleMap Y i)) (totalCellRadialHomotopy Y i) ≫
        TopCat.ofHom (Y := (lineBundlePair.obj P).fst) (lineBundleModelMap P e σ) := by
  ext p
  rw [TopCat.comp_app, TopCat.comp_app, TopCat.Homotopy.h_hom_apply,
    TopCat.Homotopy.h_hom_apply, TopCat.whiskerRight_apply, TopCat.ofHom_apply]
  exact (sphereBundleHomotopy_fst_apply_pair_map_fst P e σ (TopCat.I.homeomorph p.2, p.1)).trans
    (TopCat.ofHom_apply _ _).symm

/-! ### The model map on the faces of the base cell -/

variable (Y) in
/-- **The face rotation** at a stratum `t` of the base cell of an index `i` of `Y`: the continuous
map $\varphi_t \times r_t$ from $\mathrm{cell}(i_t) \times \mathbb C$ to
$\mathrm{cell}(i) \times \mathbb C$, where $i_t$ is the face index `Y.base.faceIdx i t`, sending
`(q, z)` to `(n, r * z)`. Here `n` is the point of the face at `t` that the face identification of
the bases `Y.base.faceIso i t` sends to `q`, read in the base cell by the face map
`Y.base.cellFaceMap i t`, and `r` is the unit complex number of minus the face shift
`Y.faceShift i t n` (`faceRotation_apply`). -/
def faceRotation (i : Y.base.ι) (t : (Y.base.cell i).Idx) :
    C(Y.base.cell (Y.base.faceIdx i t) × ℂ, Y.base.cell i × ℂ) where
  toFun x := (Y.base.cellFaceMap i t x.1,
    ((-Y.faceShift i t (inv (Y.base.faceIso i t) x.1)).toCircle : ℂ) * x.2)
  continuous_toFun := by
    have hn : Continuous fun x : Y.base.cell (Y.base.faceIdx i t) × ℂ ↦
        inv (Y.base.faceIso i t) x.1 :=
      (ContinuousMap.ofClass (ConcreteCategory.hom (inv (Y.base.faceIso i t)))).continuous.comp
        continuous_fst
    exact ((Y.base.cellFaceMap i t).continuous.comp continuous_fst).prodMk
      ((AddCircle.continuous_toCircle.comp
        ((Y.isPLMap_faceShift i t).continuous.comp hn).neg).subtypeVal.mul continuous_snd)

variable (Y) in
/-- The face rotation sends `(q, z)` to the pair of `Y.base.cellFaceMap i t q` and
`(-faceShift i t n).toCircle * z`, where `n` is the point of the face at `t` that
`Y.base.faceIso i t` sends to `q`. -/
theorem faceRotation_apply (i : Y.base.ι) (t : (Y.base.cell i).Idx)
    (x : Y.base.cell (Y.base.faceIdx i t) × ℂ) :
    faceRotation Y i t x = (Y.base.cellFaceMap i t x.1,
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
  rw [lineBundleModelMap_apply, lineBundleModelMap_apply, faceRotation_apply,
    MFSet.cellFaceMap_apply, ← e.res_val i t, equivariantFamily_res, equivariantFamily_res,
    EquivariantCellMap.faceAt_map_apply_mk_zero, EquivariantCellMap.faceAt_map_apply_mk_zero,
    Prod.smul_fst, Prod.smul_fst]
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

/-- The model map of an equivariant map cast along an equality of indices `h : j = j'` is the model
map of the equivariant map, after the identification of the cells along `h`. -/
theorem lineBundleModelMap_cast {j j' : Y.base.ι} (h : j = j')
    (σ : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj j) (x : Y.base.cell j' × ℂ) :
    lineBundleModelMap P e
        (_root_.cast (congrArg (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj h) σ) x =
      lineBundleModelMap P e σ (eqToHom (congrArg Y.base.cell h.symm) x.1, x.2) := by
  subst h
  rw [cast_eq, eqToHom_apply_self]

/-! ### The model map and $k_\sigma$ as maps of pairs -/

/-- **The model map as a map of pairs**: $K_\sigma$ from $\mathrm{cell}(i) \times \mathbb C$ with
empty subspace to the pair of the Borel line bundle of `P`. -/
def lineBundleModelPairMap :
    TopPair.ofSubsetEmpty (Y.base.cell i × ℂ) ⟶
      lineBundlePair.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom (Y := (lineBundlePair.obj P).fst)
    (lineBundleModelMap P e σ)) (Set.mapsTo_empty _ _)

/-- On ambient spaces, `lineBundleModelPairMap` is the model map. -/
theorem lineBundleModelPairMap_fst :
    TopPair.Hom.fst (lineBundleModelPairMap P e σ) =
      TopCat.ofHom (Y := (lineBundlePair.obj P).fst) (lineBundleModelMap P e σ) :=
  TopPair.ofSubsetLift_fst _ _

/-- On ambient spaces, `lineBundleModelPairMap` is the model map, at a point. -/
@[simp]
theorem lineBundleModelPairMap_fst_apply (x : Y.base.cell i × ℂ) :
    TopPair.Hom.fst (lineBundleModelPairMap P e σ) x = lineBundleModelMap P e σ x :=
  (TopPair.ofSubsetLift_fst_apply _ _ x).trans (TopCat.ofHom_apply _ _)

/-- **The map $k_\sigma$ as a map of pairs**: from $\mathrm{cell}(i)$ with empty subspace to the
Borel base pair of `P`. -/
def pairSectionBorelPairMap :
    TopPair.ofSubsetEmpty (Y.base.cell i) ⟶
      circleBorel.base.obj P :=
  TopPair.ofSubsetLift (TopCat.ofHom ((pairSectionBorelFamilyHom P e).app i σ))
    (Set.mapsTo_empty _ _)

/-- On ambient spaces, `pairSectionBorelPairMap` is $k_\sigma$. -/
theorem pairSectionBorelPairMap_fst :
    TopPair.Hom.fst (pairSectionBorelPairMap P e σ) =
      TopCat.ofHom (Y := (circleBorel.base.obj P).fst) ((pairSectionBorelFamilyHom P e).app i σ) :=
  TopPair.ofSubsetLift_fst _ _

/-- On ambient spaces, `pairSectionBorelPairMap` is $k_\sigma$, at a point. -/
@[simp]
theorem pairSectionBorelPairMap_fst_apply (p : Y.base.cell i) :
    TopPair.Hom.fst (pairSectionBorelPairMap P e σ) p = (pairSectionBorelFamilyHom P e).app i σ p :=
  (TopPair.ofSubsetLift_fst_apply _ _ p).trans (TopCat.ofHom_apply _ _)

/-- **The model map lies over $k_\sigma$, as maps of pairs**: $K_\sigma$ followed by the projection
of the Borel line bundle pair is the first projection followed by $k_\sigma$. -/
theorem lineBundleModelPairMap_comp_lineBundleProj :
    lineBundleModelPairMap P e σ ≫ lineBundleProj.app P =
      TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ ≫ pairSectionBorelPairMap P e σ := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, lineBundleModelPairMap_fst,
    pairSectionBorelPairMap_fst, lineBundleProj_app_fst, TopPair.ofSubsetEmptyFst_fst]
  exact TopCat.hom_ext (thomPairProj_comp_lineBundleModelMap P e σ)

/-- **The model map on the zero section, as maps of pairs**: the zero section
$p \mapsto (p, 0)$ of $\mathrm{cell}(i) \times \mathbb C$ followed by $K_\sigma$ is $k_\sigma$
followed by the zero section of the Borel line bundle pair. -/
theorem ofSubsetEmptyZeroSection_comp_lineBundleModelPairMap :
    TopPair.ofSubsetEmptyZeroSection (Y.base.cell i) ℂ ≫ lineBundleModelPairMap P e σ =
      pairSectionBorelPairMap P e σ ≫ lineBundleZeroSection.app P := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, lineBundleModelPairMap_fst,
    pairSectionBorelPairMap_fst, TopPair.ofSubsetEmptyZeroSection_fst]
  exact TopCat.hom_ext (lineBundleModelMap_comp_prodMk_zero P e σ)

/-- **The zero map of the total cell as a map of pairs.** As maps of pairs with empty subspaces,
`totalCellZeroMap`, $(p, a) \mapsto (p, 0)$, is the first projection of the total cell followed by
the zero section `TopPair.ofSubsetEmptyZeroSection` of $\mathrm{cell}(i) \times \mathbb C$. -/
theorem ofSubsetMap_totalCellZeroMap :
    TopPair.ofSubsetMap (X := TopCat.of (Y.circleCell i).total)
        (B := (∅ : Set (Y.circleCell i).total)) (Y := TopCat.of (Y.base.cell i × ℂ))
        (B' := (∅ : Set (Y.base.cell i × ℂ)))
        (TopCat.ofHom (totalCellZeroMap Y i)) (Set.mapsTo_empty _ _) =
      TopPair.ofSubsetMap (X := TopCat.of (Y.circleCell i).total)
          (B := (∅ : Set (Y.circleCell i).total)) (Y := TopCat.of (Y.base.cell i))
          (B' := (∅ : Set (Y.base.cell i)))
          (TopCat.ofHom (ContinuousMap.fst : C((Y.circleCell i).total, Y.base.cell i)))
          (Set.mapsTo_empty _ _) ≫
        TopPair.ofSubsetEmptyZeroSection (Y.base.cell i) ℂ := by
  refine TopPair.hom_ext_of_fst _ ?_
  rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst,
    TopPair.ofSubsetEmptyZeroSection_fst, ← TopCat.ofHom_comp]
  exact congrArg TopCat.ofHom (ContinuousMap.ext fun x ↦ totalCellZeroMap_apply x)

/-- **The model map on the unit circle, on ambient spaces of pairs.** The map of pairs of
`totalCellUnitCircleMap` followed by `lineBundleModelPairMap`, on ambient spaces, is the first
component $\psi$ of the pair of `σ` and $e_i$ followed by the inclusion `sphereBundleIncl` of the
unit circle bundle: `lineBundleModelMap_comp_totalCellUnitCircleMap` for maps of pairs. -/
theorem ofSubsetMap_totalCellUnitCircleMap_fst_comp_lineBundleModelPairMap_fst :
    TopPair.Hom.fst
        (TopPair.ofSubsetMap (X := TopCat.of (Y.circleCell i).total)
          (B := (∅ : Set (Y.circleCell i).total)) (Y := TopCat.of (Y.base.cell i × ℂ))
          (B' := (∅ : Set (Y.base.cell i × ℂ)))
          (TopCat.ofHom (totalCellUnitCircleMap Y i)) (Set.mapsTo_empty _ _)) ≫
      TopPair.Hom.fst (lineBundleModelPairMap P e σ) =
        TopCat.ofHom (Y := ((circleBorel.total ⋙ CirclePair.forget).obj P).fst)
          (ContinuousMap.fst.comp (σ.pair (e.val i)).map) ≫
          TopPair.Hom.fst (sphereBundleIncl.app P) := by
  rw [TopPair.ofSubsetMap_fst, lineBundleModelPairMap_fst, sphereBundleIncl_app_fst]
  exact TopCat.hom_ext (lineBundleModelMap_comp_totalCellUnitCircleMap P e σ)

/-! ### Capping with the pulled-back Thom cochain -/

variable (R : Type) [CommRing R]

/-- **Capping with $K_\sigma^*\tau$ and projecting to the base cell.** The chain map from the
singular chains of $\mathrm{cell}(i) \times \mathbb C$ to those of $\mathrm{cell}(i)$, both
relative to the empty subspace, the target placed `finrank ℝ (ULift ℂ) = 2` degrees higher, that
caps with the pull-back $K_\sigma^*\tau$ of the Thom cochain `thomCochain R P` along the model map
and pushes forward along the first projection: `TopPair.absolutePushforwardCapChainMap` along
`TopPair.ofSubsetEmptyFst`. Its sign $(-1)^{2j}$ is `1`. -/
def modelThomCapMap :
    (TopPair.ofSubsetEmpty (Y.base.cell i × ℂ)).singularChainComplex
        (ModuleCat.of R R) ⟶
      ((TopPair.ofSubsetEmpty (Y.base.cell i)).singularChainComplex
        (ModuleCat.of R R)).extend
          (ComplexShape.embeddingDownAdd (Module.finrank ℝ (ULift.{0} ℂ))) :=
  TopPair.absolutePushforwardCapChainMap (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
    (ModuleCat.of R R) (Module.finrank ℝ (ULift.{0} ℂ))
    ((SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
      (ModuleCat.of R R)).f _ ≫ thomCochain R P)
    (HomologicalComplex.d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P))

/-- `modelThomCapMap` is `TopPair.absolutePushforwardCapChainMap` along the first projection for
the pull-back of `thomCochain R P` along the model map. -/
theorem modelThomCapMap_def :
    modelThomCapMap P e σ R =
      TopPair.absolutePushforwardCapChainMap (TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ)
        (ModuleCat.of R R) (Module.finrank ℝ (ULift.{0} ℂ))
        ((SSet.chainComplexMap
          (TopCat.toSSet.map (TopPair.Hom.fst (lineBundleModelPairMap P e σ)))
          (ModuleCat.of R R)).f _ ≫ thomCochain R P)
        (HomologicalComplex.d_comp_f_comp_eq_zero _ (d_comp_thomCochain R P)) :=
  (rfl)

/-- **Naturality of the cap product along the model map.** Pushing forward along $K_\sigma$,
capping with the Thom cochain `thomCochain R P` and pushing forward along the projection $\pi$ of
the Borel line bundle to $B(X)$ is `modelThomCapMap` followed by the push-forward along
$k_\sigma$: for the first projection $p$ of $\mathrm{cell}(i) \times \mathbb C$,
$\pi_*((K_\sigma)_* x ⌢ \tau) = (k_\sigma)_* \, p_*(x ⌢ K_\sigma^* \tau)$. -/
theorem singularChainComplexMap_lineBundleModelPairMap_comp_absolutePushforwardCapChainMap :
    TopPair.singularChainComplexMap (lineBundleModelPairMap P e σ) (ModuleCat.of R R) ≫
      TopPair.absolutePushforwardCapChainMap (lineBundleProj.app P) (ModuleCat.of R R) _
        (thomCochain R P) (d_comp_thomCochain R P) =
    modelThomCapMap P e σ R ≫
      HomologicalComplex.extendMap
        (TopPair.singularChainComplexMap (pairSectionBorelPairMap P e σ) (ModuleCat.of R R))
        (ComplexShape.embeddingDownAdd _) :=
  TopPair.absolutePushforwardCapChainMap_naturality _ _ _ _ _ _
    (lineBundleModelPairMap_comp_lineBundleProj P e σ) _ _

/-- **Naturality of the cap product with $K_\sigma^* \tau$ along maps of base cells.** Let `φ` be
a continuous map from the base cell of `j` to that of `i`, and `ρ` a continuous map from
$\mathrm{cell}(j) \times \mathbb C$ to $\mathrm{cell}(i) \times \mathbb C$ over `φ`, with
$K_\sigma \circ \rho = K_{\sigma'}$. Then, as maps of chain complexes of pairs with empty
subspaces, pushing forward along `ρ`, capping with $K_\sigma^* \tau$ and pushing forward to
$\mathrm{cell}(i)$ is capping with $K_{\sigma'}^* \tau$, pushing forward to $\mathrm{cell}(j)$ and
then along `φ`: $p_*(\rho_* x ⌢ K_\sigma^* \tau) = \varphi_* \, p_*(x ⌢ K_{\sigma'}^* \tau)$. -/
theorem modelThomCapMap_naturality {j : Y.base.ι}
    (σ' : (Y.equivariantFamily (CirclePair.forget.obj P).fst).obj j)
    (ρ : C(Y.base.cell j × ℂ, Y.base.cell i × ℂ)) (φ : C(Y.base.cell j, Y.base.cell i))
    (hK : (lineBundleModelMap P e σ).comp ρ = lineBundleModelMap P e σ')
    (hfst : ∀ x, (ρ x).1 = φ x.1) :
    TopPair.singularChainComplexMap (TopPair.ofSubsetMap (TopCat.ofHom ρ) (Set.mapsTo_empty _ _))
        (ModuleCat.of R R) ≫
      modelThomCapMap P e σ R =
    modelThomCapMap P e σ' R ≫
      HomologicalComplex.extendMap (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (TopCat.ofHom φ) (Set.mapsTo_empty _ _)) (ModuleCat.of R R))
        (ComplexShape.embeddingDownAdd _) := by
  have hsq : TopPair.ofSubsetMap (TopCat.ofHom ρ) (Set.mapsTo_empty _ _) ≫
      TopPair.ofSubsetEmptyFst (Y.base.cell i) ℂ =
      TopPair.ofSubsetEmptyFst (Y.base.cell j) ℂ ≫
        TopPair.ofSubsetMap (TopCat.ofHom φ) (Set.mapsTo_empty _ _) := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetEmptyFst_fst,
      TopPair.ofSubsetEmptyFst_fst, TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst]
    exact TopCat.hom_ext (ContinuousMap.ext hfst)
  have hKp : TopPair.ofSubsetMap (TopCat.ofHom ρ) (Set.mapsTo_empty _ _) ≫
      lineBundleModelPairMap P e σ = lineBundleModelPairMap P e σ' := by
    refine TopPair.hom_ext_of_fst _ ?_
    rw [TopPair.Hom.fst_comp, lineBundleModelPairMap_fst, lineBundleModelPairMap_fst,
      TopPair.ofSubsetMap_fst, ← hK]
    -- `TopCat.ofHom_comp` up to the topology of the Borel line bundle, which `rw` does not see
    -- through.
    rfl
  rw [modelThomCapMap_def, modelThomCapMap_def,
    TopPair.absolutePushforwardCapChainMap_naturality _ _ _ _ _ _ hsq]
  congr 2
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp,
    ← TopPair.Hom.fst_comp, hKp]

end CircleMFSet

end SymplecticGeometry

end

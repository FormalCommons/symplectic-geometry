/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic

/-!
# The free orbit circle pair

The free orbit circle pair `CirclePair.freeOrbit` is the circle pair $(S^1, \emptyset)$ of
`Circle` acting on itself by left multiplication, with empty subspace. Its ambient space is
`Circle` lifted to the universe of `CirclePair.{u}`, on which `Circle` acts through the lift
(Mathlib's `ULift.mulAction'`).

For a point $x$ of the ambient space of a circle pair `P`, the orbit map $u \mapsto u \cdot x$ is
a morphism `CirclePair.orbitMap P x` from the free orbit pair to `P`, by `CirclePair.ofSpaceLift`.
On the spaces $E(Y) = Y \times ES^1$ of the Borel construction, it sends the point
$(1, e)$ (`circleBorel.freeOrbitPoint e`) to $(x, e)$
(`circleBorel.totalSpaceMap_orbitMap_freeOrbitPoint`), so that every point of $E(Y)$ is the
image of a point of $E(S^1)$ under the map of some orbit morphism.

If the ambient space $Y$ of a circle pair is path connected, so are $E(Y)$ and the Borel space
$B(Y) = E(Y)/S^1$, since `circleUniversalSpace` is contractible, hence path connected, and
$B(Y)$ is the image of $E(Y)$ under the continuous quotient map. In particular the Borel space of
the free orbit pair is path connected; the example at the end of the file checks that the
instances give this.

## Main definitions

* `SymplecticGeometry.CirclePair.freeOrbit`: the free orbit circle pair $(S^1, \emptyset)$.
* `SymplecticGeometry.CirclePair.orbitMap`: the orbit map of a point, as a morphism of circle
  pairs from the free orbit pair.
* `SymplecticGeometry.circleBorel.freeOrbitPoint`: the point $(1, e)$ of $E(S^1)$.

## Main results

* `SymplecticGeometry.circleBorel.pathConnectedSpace_baseSpace`,
  `SymplecticGeometry.circleBorel.pathConnectedSpace_base_obj_fst`: the Borel space of a circle
  pair whose ambient space is path connected is path connected.
* `SymplecticGeometry.CirclePair.pathConnectedSpace_forget_obj_freeOrbit_fst`: the ambient space
  of the free orbit pair is path connected, so that the instances above apply to it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace CirclePair

/-- The free orbit circle pair $(S^1, \emptyset)$: `Circle`, lifted to the universe `u`, on which
`Circle` acts by left multiplication, with empty subspace. -/
abbrev freeOrbit : CirclePair.{u} :=
  ofSpace (TopCat.of (ULift.{u} Circle))

/-- In the free orbit pair, an element `g` of `Circle` acts on a point `u` of its ambient space by
left multiplication. -/
lemma freeOrbit_act_fst_apply (g : Circle) (u : (forget.obj freeOrbit.{u}).fst) :
    (ofSpaceHomeomorph _ (TopPair.Hom.fst (act freeOrbit.{u} g) u)).down =
      g * (ofSpaceHomeomorph _ u).down := by
  rw [ofSpace_act_fst_apply', Homeomorph.apply_symm_apply, ULift.smul_down, smul_eq_mul]

/-- The ambient space of the free orbit pair, `Circle` lifted to the universe `u`, is path
connected. -/
instance pathConnectedSpace_forget_obj_freeOrbit_fst :
    PathConnectedSpace (forget.obj freeOrbit.{u}).fst :=
  ((ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).trans
    Homeomorph.ulift).symm.pathConnectedSpace

variable (P : CirclePair.{u}) (x : (forget.obj P).fst)

/-- The orbit map $u \mapsto u \cdot x$ of a point $x$ of the ambient space of a circle pair `P`,
as a morphism of circle pairs from the free orbit pair to `P`. -/
def orbitMap : freeOrbit.{u} ⟶ P :=
  ofSpaceLift
    (TopCat.ofHom ⟨fun u : ULift.{u} Circle ↦ TopPair.Hom.fst (act P u.down) x,
      (continuous_act P).comp (continuous_uliftDown.prodMk continuous_const)⟩)
    fun g u ↦ by simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, ULift.smul_down, smul_eq_mul,
      act_mul_apply]

/-- On ambient spaces, the orbit morphism of `x` sends `u` to `u • x`. -/
@[simp]
lemma forget_map_orbitMap_fst_apply (u : (forget.obj freeOrbit.{u}).fst) :
    TopPair.Hom.fst (forget.map (orbitMap P x)) u =
      TopPair.Hom.fst (act P (ofSpaceHomeomorph _ u).down) x :=
  forget_map_ofSpaceLift_fst_apply' _ _ u

/-- The orbit morphism of `x` sends the unit of `Circle` to `x`. -/
lemma forget_map_orbitMap_fst_one :
    TopPair.Hom.fst (forget.map (orbitMap P x))
      ((ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).symm (ULift.up 1)) = x := by
  rw [forget_map_orbitMap_fst_apply, Homeomorph.apply_symm_apply, act_one_apply]

end CirclePair

namespace circleBorel

open CirclePair

/-- The point $(1, e)$ of the space $E(S^1) = S^1 \times ES^1$ of the free orbit pair. -/
def freeOrbitPoint (e : circleUniversalSpace) : totalSpace freeOrbit.{u} :=
  ((ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).symm (ULift.up 1), ULift.up e)

@[simp]
lemma freeOrbitPoint_fst (e : circleUniversalSpace) :
    (freeOrbitPoint.{u} e).1 =
      (ofSpaceHomeomorph (TopCat.of (ULift.{u} Circle))).symm (ULift.up 1) :=
  (rfl)

@[simp]
lemma freeOrbitPoint_snd (e : circleUniversalSpace) : (freeOrbitPoint.{u} e).2 = ULift.up e :=
  (rfl)

/-- The orbit morphism of the first coordinate of a point $v = (x, e)$ of $E(Y)$ sends the point
$(1, e)$ of $E(S^1)$ to $v$. -/
lemma totalSpaceMap_orbitMap_freeOrbitPoint {P : CirclePair.{u}} (v : totalSpace P) :
    totalSpaceMap (orbitMap P v.1) (freeOrbitPoint v.2.down) = v := by
  ext
  · rw [totalSpaceMap_fst, freeOrbitPoint_fst, forget_map_orbitMap_fst_one]
  · rw [totalSpaceMap_snd, freeOrbitPoint_snd]

variable (P : CirclePair.{u}) [PathConnectedSpace (forget.obj P).fst]

/-- The space $E(Y) = Y \times ES^1$ of a circle pair whose ambient space $Y$ is path connected is
path connected, since $ES^1$ is contractible. -/
instance pathConnectedSpace_totalSpace : PathConnectedSpace (totalSpace P) :=
  inferInstanceAs (PathConnectedSpace ((forget.obj P).fst × ULift.{u} circleUniversalSpace))

/-- The Borel space $B(Y) = E(Y)/S^1$ of a circle pair whose ambient space $Y$ is path connected is
path connected, as a quotient of $E(Y)$ (Mathlib's instance for `Quotient`). -/
instance pathConnectedSpace_baseSpace : PathConnectedSpace (baseSpace P) :=
  inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel Circle (totalSpace P))))

/-- The ambient space of the Borel pair `base.obj P` is path connected when the ambient space of
`P` is: it is the Borel space $B(Y)$. -/
instance pathConnectedSpace_base_obj_fst : PathConnectedSpace (base.obj P).fst :=
  inferInstanceAs (PathConnectedSpace (baseSpace P))

/-- The Borel space of the free orbit circle pair is path connected. -/
example : PathConnectedSpace (base.obj freeOrbit.{u}).fst :=
  inferInstance

end circleBorel

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Category.CirclePair.FreeOrbit
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Borel.Basic

/-!
# The Borel construction of the free orbit circle pair

On the spaces $E(Y) = Y \times ES^1$ of the Borel construction, the orbit morphism
`CirclePair.orbitMap P x` of a point $x$ of the ambient space of a circle pair `P` sends the point
$(1, e)$ (`circleBorel.freeOrbitPoint e`) of $E(S^1)$ to $(x, e)$
(`circleBorel.totalSpaceMap_orbitMap_freeOrbitPoint`), so that every point of $E(Y)$ is the
image of a point of $E(S^1)$ under the map of some orbit morphism.

The ambient space of the free orbit pair is path connected, so its Borel space is path connected
by `circleBorel.pathConnectedSpace_base_obj_fst`; the example at the end of the file checks that
the instances give this.

## Main definitions

* `SymplecticGeometry.circleBorel.freeOrbitPoint`: the point $(1, e)$ of $E(S^1)$.

## Main results

* `SymplecticGeometry.circleBorel.totalSpaceMap_orbitMap_freeOrbitPoint`: the orbit morphism of
  $x$ sends $(1, e)$ to $(x, e)$.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
-/

public noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace circleBorel

open CirclePair

/-- The point $(1, e)$ of the space $E(S^1) = S^1 \times ES^1$ of the free orbit pair. -/
def freeOrbitPoint (e : circleUniversalSpace) : totalSpace freeOrbit.{u} :=
  (freeOrbitOne, ULift.up e)

@[simp]
lemma freeOrbitPoint_fst (e : circleUniversalSpace) : (freeOrbitPoint.{u} e).1 = freeOrbitOne :=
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

/-- The Borel space of the free orbit circle pair is path connected. -/
example : PathConnectedSpace (base.obj freeOrbit.{u}).fst :=
  inferInstance

end circleBorel

end SymplecticGeometry

end

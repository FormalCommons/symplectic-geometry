/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Continuity of `Opens.map` for maps between spaces of the form `TopCat.of T`

For a continuous map `f : X ⟶ Y` of topological spaces, taking preimages of opens,
`TopologicalSpace.Opens.map f`, is a continuous functor for the Grothendieck topologies of open
covers: Mathlib's instance `instIsContinuousOpensCarrierMapGrothendieckTopology` in
`Mathlib.Topology.Sheaves.SheafCondition.Sites`. Instance search does not find that instance when
the source or the target of `f` is written `TopCat.of T`: the carrier of `TopCat.of T` reduces to
`T`, and the instance is keyed on `TopCat.carrier _`.

This file restates the instance for these three shapes of `f`, so that instance search finds it
for maps into, out of, and between spaces `TopCat.of T`, such as the inclusion of an open subset.
Each is Mathlib's instance itself.

## Main declarations

* `TopologicalSpace.Opens.isContinuous_map_of_source`: for `f : TopCat.of S ⟶ Y`.
* `TopologicalSpace.Opens.isContinuous_map_of_target`: for `f : X ⟶ TopCat.of T`.
* `TopologicalSpace.Opens.isContinuous_map_of_source_target`: for `f : TopCat.of S ⟶ TopCat.of T`.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {X Y : TopCat.{u}}

/-- Taking preimages of opens along a continuous map out of `TopCat.of S` is continuous for the
Grothendieck topologies of open covers. -/
instance isContinuous_map_of_source (f : TopCat.of S ⟶ Y) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology (TopCat.of S)) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology f

/-- Taking preimages of opens along a continuous map into `TopCat.of T` is continuous for the
Grothendieck topologies of open covers. -/
instance isContinuous_map_of_target (f : X ⟶ TopCat.of T) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology (TopCat.of T))
      (Opens.grothendieckTopology X) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology f

/-- Taking preimages of opens along a continuous map from `TopCat.of S` to `TopCat.of T` is
continuous for the Grothendieck topologies of open covers. -/
instance isContinuous_map_of_source_target (f : TopCat.of S ⟶ TopCat.of T) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology (TopCat.of T))
      (Opens.grothendieckTopology (TopCat.of S)) :=
  instIsContinuousOpensCarrierMapGrothendieckTopology f

end TopologicalSpace.Opens

end

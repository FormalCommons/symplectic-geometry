/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Continuity of functors on opens for spaces of the form `TopCat.of T`

For a continuous map `f : X ⟶ Y` of topological spaces, taking preimages of opens,
`TopologicalSpace.Opens.map f`, is a continuous functor for the Grothendieck topologies of open
covers: Mathlib's instance `instIsContinuousOpensCarrierMapGrothendieckTopology` in
`Mathlib.Topology.Sheaves.SheafCondition.Sites`. Instance search does not find that instance when
the source or the target of `f` is written `TopCat.of T`: the carrier of `TopCat.of T` reduces to
`T`, and the instance is keyed on `TopCat.carrier _`.

This file restates the instance for these three shapes of `f`, so that instance search finds it
for maps into, out of, and between spaces `TopCat.of T`, such as the inclusion of an open subset.
Each is Mathlib's instance itself.

In the other direction, for an open subset `U` of `X`, Mathlib's `Opens.sheafRestrict` writes the
inclusion of `U` as `TopCat.ofHom` of `Subtype.val`, and instance search does not identify it with
`U.inclusion'`. The file states that this map is an open embedding, by Mathlib's
`TopologicalSpace.Opens.isOpenEmbedding`, and that its image functor is continuous, by Mathlib's
`Topology.IsOpenEmbedding.functor_isContinuous`, as an instance in that form.

## Main declarations

* `TopologicalSpace.Opens.isContinuous_map_of_source`: for `f : TopCat.of S ⟶ Y`.
* `TopologicalSpace.Opens.isContinuous_map_of_target`: for `f : X ⟶ TopCat.of T`.
* `TopologicalSpace.Opens.isContinuous_map_of_source_target`: for `f : TopCat.of S ⟶ TopCat.of T`.
* `TopologicalSpace.Opens.isOpenEmbedding_ofHom_val`: the inclusion of an open `U`, in the form
  that `Opens.sheafRestrict` uses, is an open embedding.
* `TopologicalSpace.Opens.isContinuous_functor_isOpenEmbedding_ofHom_val`: its image functor is
  continuous for the Grothendieck topologies of open covers.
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

section Inclusion

variable (U : Opens X)

/-- The inclusion of an open subset `U` is an open embedding, with the inclusion written as
`TopCat.ofHom` of `Subtype.val`, as in the definition of `Opens.sheafRestrict`. -/
theorem isOpenEmbedding_ofHom_val :
    Topology.IsOpenEmbedding (TopCat.ofHom ⟨_, continuous_subtypeVal⟩ : TopCat.of U ⟶ X) :=
  U.isOpenEmbedding

/-- The image functor of the inclusion of an open subset `U`, in the form that
`Opens.sheafRestrict` uses, is continuous for the Grothendieck topologies of opens. Instance search
does not see through `U.inclusion'`, so `U.isOpenEmbedding.functor_isContinuous` does not apply
there. -/
instance isContinuous_functor_isOpenEmbedding_ofHom_val :
    U.isOpenEmbedding_ofHom_val.functor.IsContinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) :=
  U.isOpenEmbedding_ofHom_val.functor_isContinuous

end Inclusion

end TopologicalSpace.Opens

end

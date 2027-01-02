/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper morphisms of topological spaces

The inclusion of a closed subset, as a morphism of `TopCat`, is a proper map
(`IsClosed.isProperMap_ofHom_subtypeVal`). This is Mathlib's `IsClosed.isProperMap_subtypeVal`,
stated for the function underlying `TopCat.ofHom (ContinuousMap.subtypeVal s)`. The pushforward
of K-sheaves `TopCat.KSheaf.pushforward f hf` along a morphism `f` of `TopCat` takes a proof `hf`
of this type; given Mathlib's proof, whose type is that of the bare `Subtype.val`, the terms built
from it are well typed only by unfolding `TopCat.ofHom`, which `rw` does not do.
For the same reason, a homeomorphism `e`, as the morphism `TopCat.ofHom e.toContinuousMap`, is
proper (`Homeomorph.isProperMap_ofHom`), which is Mathlib's `Homeomorph.isProperMap` for that
function.
-/

public section

universe u

/-- The inclusion of a closed subset `s` of a space `X`, as the morphism
`TopCat.ofHom (ContinuousMap.subtypeVal s)` of `TopCat`, is a proper map. -/
theorem IsClosed.isProperMap_ofHom_subtypeVal {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : IsProperMap (TopCat.ofHom (ContinuousMap.subtypeVal s)) :=
  -- the function underlying `TopCat.ofHom (ContinuousMap.subtypeVal s)` is `Subtype.val`
  hs.isProperMap_subtypeVal

/-- A homeomorphism `e`, as the morphism `TopCat.ofHom e.toContinuousMap` of `TopCat`, is a proper
map. -/
theorem Homeomorph.isProperMap_ofHom {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsProperMap (TopCat.ofHom e.toContinuousMap) :=
  -- the function underlying `TopCat.ofHom e.toContinuousMap` is `e`
  e.isProperMap

end

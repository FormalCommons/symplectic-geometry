/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Isomorphisms of topological spaces are inducing

An isomorphism `f` of `TopCat` is an inducing map (`TopCat.isInducing_of_isIso`). This is
`Homeomorph.isInducing` for Mathlib's `TopCat.homeoOfIso (asIso f)`, stated for the function
underlying `f` itself. Lemmas such as the base change isomorphism of sheaves
`TopCat.Sheaf.pullbackPushforwardBaseChangeIso` (in this library) take an inducing hypothesis on
a morphism of `TopCat`; for a morphism `(TopCat.isoOfHomeo φ).hom`, the proof `φ.isInducing` has
the right type only up to unfolding `TopCat.isoOfHomeo`, which `rw` and `simp` do not do, while
this lemma states it for the morphism as it is written. Surjectivity of an isomorphism is
Mathlib's `ConcreteCategory.bijective_of_isIso`.
-/

public section

universe u

open CategoryTheory

namespace TopCat

/-- An isomorphism of `TopCat` is an inducing map. -/
theorem isInducing_of_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso f] :
    Topology.IsInducing f :=
  -- the function underlying `homeoOfIso (asIso f)` is that of `f`
  (homeoOfIso (asIso f)).isInducing

end TopCat

end

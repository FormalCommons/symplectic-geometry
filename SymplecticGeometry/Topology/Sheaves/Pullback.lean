/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import SymplecticGeometry.Topology.Sheaves.Pushforward

/-!
# Adjointness instances for the pullback of sheaves on topological spaces

Mathlib's sheaf pullback `TopCat.Sheaf.pullback A f` along a continuous map `f : X ⟶ Y` is left
adjoint to the pushforward `TopCat.Sheaf.pushforward A f`
(`TopCat.Sheaf.pullbackPushforwardAdjunction`), and Mathlib registers both halves as instances
for `X Y : TopCat`. The keys of these instances record the carrier of a space as the projection
`↑X`. For a space written `TopCat.of Z`, such as the domain and codomain of
`TopCat.ofHom (ContinuousMap.subtypeVal s)`, the carrier reduces to `Z`, so instance search does
not try them, and then does not see, for instance, that these functors preserve zero morphisms.

This file states the two instances again with the spaces written `TopCat.of X` and `TopCat.of Y`,
which unify with every space, as is done for `TopCat.Sheaf.isEquivalence_pushforward_of_isIso`:
`TopCat.Sheaf.isLeftAdjoint_pullback` and `TopCat.Sheaf.isRightAdjoint_pushforward`. It also
shows that the pullback is additive when the category of values is preadditive
(`TopCat.Sheaf.additive_pullback`), by Mathlib's `CategoryTheory.Adjunction.left_adjoint_additive`
applied to the additive pushforward `TopCat.Sheaf.additive_pushforward`.
-/

public section

open CategoryTheory Limits

universe w

namespace TopCat.Sheaf

variable (A : Type*) [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The pullback of sheaves along a continuous map is a left adjoint. This is Mathlib's instance
for `TopCat.Sheaf.pullback`, stated for spaces written `TopCat.of X` and `TopCat.of Y` so that
instance search finds it for every space. -/
instance isLeftAdjoint_pullback (f : TopCat.of X ⟶ TopCat.of Y) : (pullback A f).IsLeftAdjoint :=
  (pullbackPushforwardAdjunction A f).isLeftAdjoint

/-- The pushforward of sheaves along a continuous map is a right adjoint. This is Mathlib's
instance for `TopCat.Sheaf.pushforward`, stated for spaces written `TopCat.of X` and
`TopCat.of Y` so that instance search finds it for every space. -/
instance isRightAdjoint_pushforward (f : TopCat.of X ⟶ TopCat.of Y) :
    (pushforward A f).IsRightAdjoint :=
  (pullbackPushforwardAdjunction A f).isRightAdjoint

/-- The pullback of sheaves along a continuous map is additive when the category of values is
preadditive, since it is left adjoint to the pushforward, which is additive. -/
instance additive_pullback [Preadditive A] (f : TopCat.of X ⟶ TopCat.of Y) :
    (pullback A f).Additive :=
  -- instance search does not find `additive_pushforward` at spaces written `TopCat.of X`
  have := additive_pushforward (C := A) f
  (pullbackPushforwardAdjunction A f).left_adjoint_additive

end TopCat.Sheaf

end

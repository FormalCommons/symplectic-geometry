/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Isomorphisms of sheaves, tested on sections

A morphism of sheaves is an isomorphism exactly when it is an isomorphism on the sections over
every object of the site. When the sheaves take values in a concrete category whose forgetful
functor reflects isomorphisms, such as modules over a ring, it is enough that the morphism be
bijective on sections.

## Main declarations

* `CategoryTheory.Sheaf.isIso_iff_isIso_app`: `f` is an isomorphism if and only if each
  component `f.hom.app U` is.
* `CategoryTheory.Sheaf.isIso_of_bijective_app`: a morphism of sheaves with values in a concrete
  category whose forgetful functor reflects isomorphisms, bijective on every component, is an
  isomorphism.
-/

public section

namespace CategoryTheory.Sheaf

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Type*} [Category A]

/-- A morphism of sheaves `f` is invertible exactly when each of its components `f.hom.app U`,
one for every object `U` of the site, is invertible. -/
theorem isIso_iff_isIso_app {F G : Sheaf J A} (f : F ⟶ G) :
    IsIso f ↔ ∀ U, IsIso (f.hom.app U) :=
  (ObjectProperty.isIso_hom_iff f).symm.trans (NatTrans.isIso_iff_isIso_app _)

/-- A morphism of sheaves with values in a concrete category whose forgetful functor reflects
isomorphisms, for instance sheaves of modules, is an isomorphism if it is bijective on the
sections over every object of the site. -/
theorem isIso_of_bijective_app {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA]
    [(forget A).ReflectsIsomorphisms] {F G : Sheaf J A} (f : F ⟶ G)
    (h : ∀ U, Function.Bijective (f.hom.app U)) : IsIso f :=
  (isIso_iff_isIso_app f).2 fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h U)

end CategoryTheory.Sheaf

end

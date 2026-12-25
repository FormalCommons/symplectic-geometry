/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Transport along equalities in concrete categories, elementwise

Heterogeneous-equality forms of the behaviour of `eqToHom` on elements, for target categories
that are concrete.

* `CategoryTheory.Functor.map_apply_heq_of_eq`: two equal functors into a concrete category send
  heterogeneously equal elements to heterogeneously equal elements along the same morphism. It
  complements `CategoryTheory.Functor.map_apply_heq` of Tau Ceti, which is about one functor and
  two morphisms, and is the elementwise form of `CategoryTheory.Functor.hcongr_hom`.
-/

public section

open CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category* C] {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC]

namespace Functor

/-- Equal functors into a concrete category apply a morphism `g` to heterogeneously equal
elements with heterogeneously equal results. -/
theorem map_apply_heq_of_eq {B : Type*} [Category* B] {F G : B ⥤ C} (h : F = G) {X Y : B}
    (g : X ⟶ Y) {a : ToType (F.obj X)} {b : ToType (G.obj X)} (hab : a ≍ b) :
    F.map g a ≍ G.map g b := by
  subst h
  cases hab
  rfl

end Functor

end CategoryTheory

end

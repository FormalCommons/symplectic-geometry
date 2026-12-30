/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.NatIso

/-!
# The arrows of a functor with copied objects

Mathlib's `CategoryTheory.Functor.copyObj F obj e` is a functor isomorphic to `F` whose objects
are `obj X`, through the isomorphisms `e X : F.obj X ≅ obj X`; Mathlib states its objects
(`CategoryTheory.Functor.copyObj_obj`). This file states its arrows
(`CategoryTheory.Functor.copyObj_map`): the arrow `F.map f` conjugated by the isomorphisms `e`.
When `obj X` equals `F.obj X` and `e` is `eqToIso`, this transports the arrows of `F` along the
equalities (`CategoryTheory.Functor.copyObj_eqToIso_map`).
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (obj : C → D)

/-- The arrow of `f` under `F.copyObj obj e` is `F.map f` conjugated by the isomorphisms
`e X : F.obj X ≅ obj X`. -/
theorem copyObj_map (e : ∀ X, F.obj X ≅ obj X) {X Y : C} (f : X ⟶ Y) :
    (F.copyObj obj e).map f = (e X).inv ≫ F.map f ≫ (e Y).hom :=
  (rfl)

/-- When the objects of `F` are replaced by equal ones, the arrow of `f` under the copy is
`F.map f` transported along those equalities. -/
@[simp]
theorem copyObj_eqToIso_map (h : ∀ X, F.obj X = obj X) {X Y : C} (f : X ⟶ Y) :
    (F.copyObj obj fun X ↦ eqToIso (h X)).map f =
      eqToHom (h X).symm ≫ F.map f ≫ eqToHom (h Y) := by
  rw [copyObj_map, eqToIso.inv, eqToIso.hom]

end CategoryTheory.Functor

end

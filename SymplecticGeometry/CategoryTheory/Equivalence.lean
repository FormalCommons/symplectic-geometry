/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Transposing a morphism along an equivalence

For an equivalence `e : C ≌ D`, a morphism `g : e.functor.obj X ⟶ Y` in `D` corresponds to the
morphism `e.unit.app X ≫ e.inverse.map g : X ⟶ e.inverse.obj Y` in `C`, its transpose under the
adjunction `e.toAdjunction`. Applying `e.functor` to the transpose gives back `g`, followed by
the inverse of the counit at `Y`: this is
`CategoryTheory.Equivalence.functor_map_unit_app_comp_inverse_map`.
-/

public section

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category* C] [Category* D] (e : C ≌ D)

/-- Applying `e.functor` to the transpose `e.unit.app X ≫ e.inverse.map g` of a morphism
`g : e.functor.obj X ⟶ Y` gives `g` followed by the inverse of the counit at `Y`. -/
@[reassoc]
theorem functor_map_unit_app_comp_inverse_map {X : C} {Y : D} (g : e.functor.obj X ⟶ Y) :
    e.functor.map (e.unit.app X ≫ e.inverse.map g) = g ≫ e.counitInv.app Y := by
  simp

end CategoryTheory.Equivalence

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Integer multiples of morphisms of sheaves, on components

For sheaves with values in a preadditive category, the morphisms of sheaves form an abelian
group, as those of the underlying presheaves do. Mathlib's `CategoryTheory.Sheaf.Hom.add_app`
says that the component of a sum is the sum of the components. This file says the same of an
integer multiple.

## Main declarations

* `CategoryTheory.Sheaf.Hom.zsmul_app`: the component of `c • f` at `U` is `c` times that of `f`.
-/

public section

namespace CategoryTheory.Sheaf.Hom

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Type*} [Category A]
  [Preadditive A]

/-- The component at `U` of an integer multiple `c • f` of a morphism of sheaves with values in a
preadditive category is `c` times the component of `f`. -/
@[simp]
theorem zsmul_app {P Q : Sheaf J A} (c : ℤ) (f : P ⟶ Q) (U : Cᵒᵖ) :
    (c • f).hom.app U = c • f.hom.app U := by
  rw [← ObjectProperty.ι_map, Functor.map_zsmul, NatTrans.app_zsmul, ObjectProperty.ι_map]

end CategoryTheory.Sheaf.Hom

end

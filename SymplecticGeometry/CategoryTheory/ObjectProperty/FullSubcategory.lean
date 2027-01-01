/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Commuting squares in a full subcategory

A supplement to Mathlib's `Mathlib.CategoryTheory.ObjectProperty.FullSubcategory`.

## Main results

* `CategoryTheory.ObjectProperty.FullSubcategory.comp_comp_hom_eq_comp_hom_comp`: if the
  underlying morphism of `f` intertwines `a` with `b`, and that of `f'` intertwines `b` with `c`,
  then the underlying morphism of `f ≫ f'` intertwines `a` with `c`. It is Mathlib's
  `CategoryTheory.CommSq.vert_comp`, read through `FullSubcategory.comp_hom`.
-/

public section

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {C : Type*} [Category C] {P : ObjectProperty C}

/-- If `a ≫ f.hom = f.hom ≫ b` and `b ≫ f'.hom = f'.hom ≫ c` for morphisms `f : X ⟶ Y` and
`f' : Y ⟶ Z` of a full subcategory, then `a ≫ (f ≫ f').hom = (f ≫ f').hom ≫ c`. -/
theorem comp_comp_hom_eq_comp_hom_comp {X Y Z : P.FullSubcategory} {a : X.obj ⟶ X.obj}
    {b : Y.obj ⟶ Y.obj} {c : Z.obj ⟶ Z.obj} (f : X ⟶ Y) (f' : Y ⟶ Z)
    (hf : a ≫ f.hom = f.hom ≫ b) (hf' : b ≫ f'.hom = f'.hom ≫ c) :
    a ≫ (f ≫ f').hom = (f ≫ f').hom ≫ c := by
  rw [comp_hom]
  exact ((CommSq.mk hf).vert_comp (CommSq.mk hf')).w

end CategoryTheory.ObjectProperty.FullSubcategory

end

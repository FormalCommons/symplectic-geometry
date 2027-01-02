/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Components of composites of morphisms between biproducts

In a preadditive category, let `f : ⨁ F ⟶ ⨁ G` and `g : ⨁ G ⟶ ⨁ H` be morphisms between
biproducts, with `G` indexed by a finite type. The component of `f ≫ g` from the summand `F s` to
the summand `H u` is the sum, over the summands `G t` in between, of the composites of the
components of `f` and `g` (`CategoryTheory.Limits.biproduct.ι_comp_comp_π_eq_sum`): the product
formula for matrices. It follows from Mathlib's `CategoryTheory.Limits.biproduct.total`.

Unlike Mathlib's `CategoryTheory.Limits.biproduct.matrix`, whose index types lie in `Type`, the
index types here may lie in any universe, and the morphisms need not be given as matrices.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {J K L : Type*} [Fintype K] {F : J → C}
  {G : K → C} {H : L → C} [HasBiproduct F] [HasBiproduct G] [HasBiproduct H]

/-- The component of a composite `f ≫ g` of morphisms between biproducts from the summand `F s`
to the summand `H u` is the sum over `t` of the component of `f` from `F s` to `G t` followed by
the component of `g` from `G t` to `H u`. -/
@[reassoc]
theorem biproduct.ι_comp_comp_π_eq_sum (f : ⨁ F ⟶ ⨁ G) (g : ⨁ G ⟶ ⨁ H) (s : J) (u : L) :
    biproduct.ι F s ≫ f ≫ g ≫ biproduct.π H u =
      ∑ t, (biproduct.ι F s ≫ f ≫ biproduct.π G t) ≫ (biproduct.ι G t ≫ g ≫ biproduct.π H u) := by
  conv_lhs => rw [← Category.id_comp g, ← biproduct.total]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

end CategoryTheory.Limits

end

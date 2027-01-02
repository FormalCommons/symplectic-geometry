/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Composites through a biproduct

In a preadditive category, a composite `f ≫ g` of morphisms `f : X ⟶ ⨁ G` and `g : ⨁ G ⟶ Y`
through a biproduct indexed by a finite type is the sum, over the summands `G t`, of `f` followed
by the projection to `G t`, composed with the inclusion of `G t` followed by `g`
(`CategoryTheory.Limits.biproduct.comp_eq_sum`). It follows from Mathlib's
`CategoryTheory.Limits.biproduct.total`.

When `X = ⨁ F` and `Y = ⨁ H` are biproducts too, the component of `f ≫ g` from the summand `F s`
to the summand `H u` is the sum of the composites of the components of `f` and `g`
(`CategoryTheory.Limits.biproduct.ι_comp_comp_π_eq_sum`): the product formula for matrices.

In Mathlib's `CategoryTheory.Limits.biproduct.matrix`, the index type of the target lies in `Type`;
here the index types may lie in any universe, and the morphisms need not be given as matrices.
-/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {J K L : Type*} [Fintype K] {F : J → C}
  {G : K → C} {H : L → C} [HasBiproduct F] [HasBiproduct G] [HasBiproduct H]

/-- A composite `f ≫ g` through a biproduct `⨁ G` indexed by a finite type is the sum over `t` of
`f` followed by the projection to `G t`, composed with the inclusion of `G t` followed by `g`. -/
theorem biproduct.comp_eq_sum {X Y : C} (f : X ⟶ ⨁ G) (g : ⨁ G ⟶ Y) :
    f ≫ g = ∑ t, (f ≫ biproduct.π G t) ≫ (biproduct.ι G t ≫ g) := by
  conv_lhs => rw [← Category.id_comp g, ← biproduct.total]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

/-- The component of a composite `f ≫ g` of morphisms between biproducts from the summand `F s`
to the summand `H u` is the sum over `t` of the component of `f` from `F s` to `G t` followed by
the component of `g` from `G t` to `H u`. -/
@[reassoc]
theorem biproduct.ι_comp_comp_π_eq_sum (f : ⨁ F ⟶ ⨁ G) (g : ⨁ G ⟶ ⨁ H) (s : J) (u : L) :
    biproduct.ι F s ≫ f ≫ g ≫ biproduct.π H u =
      ∑ t, (biproduct.ι F s ≫ f ≫ biproduct.π G t) ≫ (biproduct.ι G t ≫ g ≫ biproduct.π H u) := by
  simpa only [Category.assoc] using
    biproduct.comp_eq_sum (biproduct.ι F s ≫ f) (g ≫ biproduct.π H u)

end CategoryTheory.Limits

end

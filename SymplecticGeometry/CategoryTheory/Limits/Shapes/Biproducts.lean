/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Composites of maps between biproducts

For families `f g h : J → C` with biproducts, the composite of `biproduct.map p` and
`biproduct.map q` is the map of biproducts of the componentwise composites
(`CategoryTheory.Limits.biproduct.map_comp_map`). It is a simp lemma, so that `simp` combines
two composed maps of biproducts into one.

The statement and proof follow Mathlib's `CategoryTheory.Limits.Pi.map_comp_map`, its analogue
for products.
-/

public section

namespace CategoryTheory.Limits

variable {J : Type*} {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- The composite of the maps of biproducts induced by `p` and `q` is the map induced by their
componentwise composites. -/
@[reassoc (attr := simp)]
theorem biproduct.map_comp_map {f g h : J → C} [HasBiproduct f] [HasBiproduct g]
    [HasBiproduct h] (p : ∀ j, f j ⟶ g j) (q : ∀ j, g j ⟶ h j) :
    biproduct.map p ≫ biproduct.map q = biproduct.map fun j ↦ p j ≫ q j := by
  ext; simp

end CategoryTheory.Limits

end

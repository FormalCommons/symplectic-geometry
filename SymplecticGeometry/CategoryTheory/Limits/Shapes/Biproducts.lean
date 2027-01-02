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

The map of biproducts induced by the identities of the summands is the identity
(`CategoryTheory.Limits.biproduct.map_id`). It is a simp lemma too, so that `simp` reduces a
composite whose components become identities, such as
`(biproduct.mapIso p).hom ≫ (biproduct.mapIso p).inv`, to the identity.

The statements and proofs follow Mathlib's `CategoryTheory.Limits.Pi.map_comp_map` and
`CategoryTheory.Limits.Pi.map_id`, their analogues for products.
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

/-- The map of biproducts induced by the identities of the summands is the identity. -/
@[simp]
theorem biproduct.map_id {f : J → C} [HasBiproduct f] :
    biproduct.map (fun j ↦ 𝟙 (f j)) = 𝟙 (⨁ f) := by
  ext; simp

end CategoryTheory.Limits

end

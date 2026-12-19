/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and finite biproducts

An additive functor `G` sends the decomposition `biproduct.total` of the identity of a finite
biproduct `⨁ F` to a decomposition of the identity of `G.obj (⨁ F)`. So the images
`G.map (biproduct.ι F s)` of the inclusions are jointly epimorphic:

* `CategoryTheory.Functor.map_biproduct_hom_ext`: two morphisms out of `G.obj (⨁ F)` agree once
  they agree after each `G.map (biproduct.ι F s)`.

Mathlib gets this from `isBilimitOfPreserves` and the instance that additive functors preserve
finite biproducts, but only for index types in `Type`; here the index type lives in any universe.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- Two morphisms out of the image under an additive functor `G` of a finite biproduct `⨁ F`
agree when they agree after the image `G.map (biproduct.ι F s)` of each inclusion. -/
theorem map_biproduct_hom_ext (G : C ⥤ D) [G.Additive] {σ : Type*} [Finite σ] {F : σ → C}
    [HasBiproduct F] {A : D} {f g : G.obj (⨁ F) ⟶ A}
    (h : ∀ s, G.map (biproduct.ι F s) ≫ f = G.map (biproduct.ι F s) ≫ g) : f = g := by
  have := Fintype.ofFinite σ
  rw [← Category.id_comp f, ← Category.id_comp g, ← G.map_id, ← biproduct.total, G.map_sum]
  simp only [Preadditive.sum_comp, G.map_comp, Category.assoc, h]

end CategoryTheory.Functor

end

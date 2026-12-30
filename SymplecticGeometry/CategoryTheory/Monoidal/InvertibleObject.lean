/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvertibleObject

/-!
# Currying along an invertible object

For an invertible object `X` of a monoidal category (`MonoidalCategory.IsInvertible X`) that is
closed, tensoring on the left with `X` is an equivalence, so the unit `ihom.coev X` of the
adjunction `tensorLeft X ⊣ ihom X` is an isomorphism. Since `MonoidalClosed.curry f` is that unit
followed by `(ihom X).map f` (`MonoidalClosed.curry_eq`), currying an isomorphism
`f : X ⊗ Y ⟶ Z` gives an isomorphism `Y ⟶ (X ⟶[C] Z)`.

This is a companion of Tau Ceti's `MonoidalCategory.IsInvertible.isIso_ihom_ev_app`, for the
counit, and of `CategoryTheory.isIso_curry_of_iso`, which curries an isomorphism `X ⊗ Y ≅ 𝟙_ C`
onto the unit.

## Main declarations

* `CategoryTheory.MonoidalCategory.IsInvertible.isIso_ihom_coev_app`: for an invertible object
  `X`, the coevaluation `Y ⟶ (X ⟶[C] X ⊗ Y)` is an isomorphism.
* `CategoryTheory.isIso_curry_of_isInvertible`: for an invertible object `X`, the curried form
  of an isomorphism `X ⊗ Y ⟶ Z` is an isomorphism.
-/

public section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- For an invertible object `X` of a closed monoidal category, the coevaluation
`Y ⟶ (X ⟶[C] X ⊗ Y)` is an isomorphism. -/
instance MonoidalCategory.IsInvertible.isIso_ihom_coev_app (X : C) [Closed X] [IsInvertible X]
    (Y : C) : IsIso ((ihom.coev X).app Y) := by
  rw [← ihom.ihom_adjunction_unit]
  infer_instance

/-- For an invertible object `X` of a closed monoidal category, currying an isomorphism
`f : X ⊗ Y ⟶ Z` gives an isomorphism `Y ⟶ (X ⟶[C] Z)`. -/
instance isIso_curry_of_isInvertible {X Y Z : C} [Closed X] [IsInvertible X] (f : X ⊗ Y ⟶ Z)
    [IsIso f] : IsIso (MonoidalClosed.curry f) := by
  rw [MonoidalClosed.curry_eq]
  infer_instance

end CategoryTheory

end

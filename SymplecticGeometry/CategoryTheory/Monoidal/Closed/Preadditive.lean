/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The internal hom of a closed preadditive monoidal category is additive

In a closed monoidal category `C` that is preadditive, with additive tensor products
(`MonoidalPreadditive C`), the internal hom functor `ihom X` is additive for every object `X`.
It is the right adjoint of `tensorLeft X`, which is additive, so this is an instance of
`CategoryTheory.Adjunction.right_adjoint_additive`.

This covers in particular `ModuleCat R` for a commutative ring `R`.

## Main declarations

* `CategoryTheory.ihom_additive`: the functor `ihom X` is additive.
-/

public section

namespace CategoryTheory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  [MonoidalClosed C]

/-- In a closed monoidal preadditive category, the internal hom functor `ihom X` is additive, as
the right adjoint of the additive functor `tensorLeft X`. -/
instance ihom_additive (X : C) : (ihom X).Additive :=
  (ihom.adjunction X).right_adjoint_additive

end CategoryTheory

end

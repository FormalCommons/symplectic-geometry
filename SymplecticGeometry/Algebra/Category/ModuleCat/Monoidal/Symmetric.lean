/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The braiding of modules as a linear map

The braiding `β_ M N` of the symmetric monoidal category `ModuleCat R` has as underlying linear
map the exchange of factors `TensorProduct.comm R M N`. Mathlib states this only on pure tensors
(`ModuleCat.MonoidalCategory.braiding_hom_apply`); the lemma here states it for the linear map
itself, as Tau Ceti's `TauCeti.GradedModuleCat.braiding_hom_hom` and Mathlib's
`CommAlgCat.braiding_hom_hom` do for other categories.

## Main results

* `ModuleCat.MonoidalCategory.braiding_hom_hom`: `(β_ M N).hom.hom = TensorProduct.comm R M N`.
-/

public section

universe u

open CategoryTheory MonoidalCategory

namespace ModuleCat.MonoidalCategory

variable {R : Type u} [CommRing R]

/-- The underlying linear map of the braiding `β_ M N` of `ModuleCat R` is the exchange of
factors `TensorProduct.comm R M N`. -/
@[simp]
theorem braiding_hom_hom (M N : ModuleCat.{u} R) :
    (β_ M N).hom.hom = (TensorProduct.comm R M N).toLinearMap :=
  (rfl)

end ModuleCat.MonoidalCategory

end

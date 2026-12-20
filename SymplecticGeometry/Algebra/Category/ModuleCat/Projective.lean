/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Tensor products of projective modules in `ModuleCat`

Mathlib's `Module.Projective.tensorProduct` says that the tensor product of two projective modules
is projective. This file records it for projective objects of the monoidal category
`ModuleCat R`: `ModuleCat.projective_tensorObj`.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- In `ModuleCat R`, the tensor product of two projective objects is projective. -/
instance projective_tensorObj (P Q : ModuleCat.{u} R) [Projective P] [Projective Q] :
    Projective (P ⊗ Q) :=
  have : Module.Projective R ((P ⊗ Q : ModuleCat.{u} R) : Type u) :=
    inferInstanceAs (Module.Projective R (TensorProduct R P Q))
  (P ⊗ Q).projective_of_categoryTheory_projective

end ModuleCat

end

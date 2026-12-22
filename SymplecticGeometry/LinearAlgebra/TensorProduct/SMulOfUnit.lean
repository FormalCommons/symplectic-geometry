/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Tensoring multiplication by a unit

Over a commutative semiring `R`, tensoring the multiplication by a unit `u` of `R` on one factor
with the identity on the other is multiplication by `u` on the tensor product:
`LinearEquiv.rTensor_smulOfUnit` and `LinearEquiv.lTensor_smulOfUnit`.
-/

public section

namespace LinearEquiv

open scoped TensorProduct

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (u : Rˣ)

/-- Multiplication by a unit `u` on the left factor, tensored with the identity of `N`, is
multiplication by `u` on `M ⊗ N`. -/
@[simp]
theorem rTensor_smulOfUnit :
    (smulOfUnit u : M ≃ₗ[R] M).rTensor N = smulOfUnit u :=
  toLinearMap_injective <| TensorProduct.ext' fun m n ↦ by
    simp [smulOfUnit_apply, TensorProduct.smul_tmul']

/-- The identity of `N` tensored with multiplication by a unit `u` on the right factor is
multiplication by `u` on `N ⊗ M`. -/
@[simp]
theorem lTensor_smulOfUnit :
    (smulOfUnit u : M ≃ₗ[R] M).lTensor N = smulOfUnit u :=
  toLinearMap_injective <| TensorProduct.ext' fun n m ↦ by
    simp [smulOfUnit_apply]

end LinearEquiv

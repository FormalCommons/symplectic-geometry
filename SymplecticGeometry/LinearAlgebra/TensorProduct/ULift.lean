/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Multiplication by `ULift R` on a base change

For a commutative semiring `R` and an `R`-module `M`, the lifted ring `ULift R` acts on `M`
through `R`, and `LinearMap.liftBaseChange (ULift R) LinearMap.id : ULift R ⊗[R] M → M` multiplies
a tensor `a ⊗ₜ m` out to `a.down • m`. This file shows that this multiplication commutes with the
base change to `ULift R` of an `R`-linear map (`LinearMap.liftBaseChange_id_baseChange_ulift`).
-/

public section

namespace LinearMap

open scoped TensorProduct

universe u

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- Multiplying out a tensor of `ULift R ⊗[R] M` after the base change of an `R`-linear map
`f : M →ₗ[R] N` is the same as multiplying it out in `M` and then applying `f`. -/
theorem liftBaseChange_id_baseChange_ulift (f : M →ₗ[R] N) (x : ULift.{u} R ⊗[R] M) :
    liftBaseChange (ULift.{u} R) LinearMap.id (f.baseChange (ULift.{u} R) x) =
      f (liftBaseChange (ULift.{u} R) LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp [ULift.smul_def]
  | add x y hx hy => simp [hx, hy]

end LinearMap

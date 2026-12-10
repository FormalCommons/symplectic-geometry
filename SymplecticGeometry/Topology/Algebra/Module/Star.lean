/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Star

/-!
# The self-adjoint part of a self-adjoint element, as a continuous linear map

This file complements Mathlib's `Mathlib.Topology.Algebra.Module.Star`. There Mathlib bundles
`selfAdjointPart` as the continuous linear map `selfAdjointPartL`, but generates for it only the
lemma `selfAdjointPartL_apply_coe` on the underlying element. This file adds the form of
`IsSelfAdjoint.selfAdjointPart_apply` for `selfAdjointPartL`.

## Main results

* `IsSelfAdjoint.selfAdjointPartL_apply`: `selfAdjointPartL R A x = ⟨x, hx⟩` for a self-adjoint
  element `x`.

## References

This is basic algebra; the file follows no source beyond Mathlib's API.
-/

public section

variable (R : Type*) {A : Type*} [Semiring R] [StarMul R] [TrivialStar R] [AddCommGroup A]
  [Module R A] [StarAddMonoid A] [StarModule R A] [Invertible (2 : R)] [TopologicalSpace A]
  [ContinuousAdd A] [ContinuousStar A] [ContinuousConstSMul R A]

/-- The self-adjoint part of a self-adjoint element `x`, taken by the continuous linear map
`selfAdjointPartL`, is `x` itself. -/
theorem IsSelfAdjoint.selfAdjointPartL_apply {x : A} (hx : IsSelfAdjoint x) :
    selfAdjointPartL R A x = ⟨x, hx⟩ :=
  Subtype.ext <| by
    rw [selfAdjointPartL_apply_coe, hx.star_eq, invOf_two_smul_add_invOf_two_smul]

end

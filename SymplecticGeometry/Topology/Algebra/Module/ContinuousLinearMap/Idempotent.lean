/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.LinearAlgebra.Projection

/-!
# Complements given by an idempotent continuous linear map

An idempotent continuous linear map `P` splits its domain into its range and its kernel. This
file states that splitting for subspaces given only by their underlying sets, the range of `P`
and the zeros of `P`, as they appear when a subspace is described by a condition on vectors.

## Main results

* `ContinuousLinearMap.IsIdempotentElem.isCompl_of_coe_eq`: subspaces whose underlying sets are
  the range and the zeros of an idempotent are complements.
-/

public section

open Set

namespace ContinuousLinearMap.IsIdempotentElem

/-- **The range and the kernel of an idempotent are complements**, for subspaces given by their
underlying sets: if `P` is idempotent, and `Eₛ` and `Eᵤ` have as underlying sets the range of `P`
and the zeros of `P`, then `Eₛ` and `Eᵤ` are complements. -/
theorem isCompl_of_coe_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] {P : M →L[R] M} (hP : IsIdempotentElem P) {Eₛ Eᵤ : Submodule R M}
    (hEₛ : (Eₛ : Set M) = range P) (hEᵤ : (Eᵤ : Set M) = {v | P v = 0}) :
    IsCompl Eₛ Eᵤ := by
  obtain rfl : Eₛ = P.range := SetLike.coe_injective (by
    rw [hEₛ, LinearMap.coe_range, ContinuousLinearMap.coe_coe])
  obtain rfl : Eᵤ = P.ker := SetLike.coe_injective (by rw [hEᵤ]; ext; simp)
  exact LinearMap.IsIdempotentElem.isCompl
    (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)

end ContinuousLinearMap.IsIdempotentElem

end

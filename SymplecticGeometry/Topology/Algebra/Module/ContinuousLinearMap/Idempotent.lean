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

An idempotent continuous linear map `P` splits its domain into its range and its kernel, which
are complements. This file states that, and that the images of the range and the kernel under a
linear equivalence are complements, as they appear when a splitting of one space is carried to
another. It also gives the kernel and the range of the complementary idempotent `1 - P` as a
continuous linear map: they are the range and the kernel of `P`. Mathlib states these
for linear maps (`LinearMap.IsIdempotentElem.isCompl`,
`LinearMap.IsIdempotentElem.ker_eq_range_one_sub`,
`LinearMap.IsIdempotentElem.range_eq_ker_one_sub`).

## Main results

* `ContinuousLinearMap.IsIdempotentElem.isCompl`: the range and the kernel of an idempotent `P`
  are complements.
* `ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub`: the kernel of an idempotent `P` is
  the range of `1 - P`.
* `ContinuousLinearMap.IsIdempotentElem.range_eq_ker_one_sub`: the range of an idempotent `P` is
  the kernel of `1 - P`.
* `ContinuousLinearMap.IsIdempotentElem.isCompl_map_range_ker`: the images of the range and the
  kernel of an idempotent under a linear equivalence are complements.
-/

public section

namespace ContinuousLinearMap.IsIdempotentElem

/-- The range and the kernel of an idempotent continuous linear map `P` are complements: this is
`LinearMap.IsIdempotentElem.isCompl` for the underlying linear map. -/
theorem isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    {P : M →L[R] M} (hP : IsIdempotentElem P) : IsCompl P.range P.ker :=
  LinearMap.IsIdempotentElem.isCompl (toLinearMap hP)

/-- The images of the range and the kernel of an idempotent continuous linear map `P` under a
linear equivalence `e` are complements. -/
theorem isCompl_map_range_ker {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [AddCommGroup N] [Module R N] {P : M →L[R] M} (hP : IsIdempotentElem P)
    (e : M ≃ₗ[R] N) : IsCompl (P.range.map e.toLinearMap) (P.ker.map e.toLinearMap) :=
  Submodule.isCompl_map e (isCompl hP)

section OneSub

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] {P : M →L[R] M}

/-- The kernel of an idempotent continuous linear map `P` is the range of `1 - P`. -/
theorem ker_eq_range_one_sub (hP : IsIdempotentElem P) : P.ker = (1 - P).range := by
  have h := LinearMap.IsIdempotentElem.ker_eq_range_one_sub
    (IsIdempotentElem.toLinearMap hP)
  rwa [← toLinearMap_one, ← toLinearMap_sub] at h

/-- The range of an idempotent continuous linear map `P` is the kernel of `1 - P`. -/
theorem range_eq_ker_one_sub (hP : IsIdempotentElem P) : P.range = (1 - P).ker := by
  have h := LinearMap.IsIdempotentElem.range_eq_ker_one_sub
    (IsIdempotentElem.toLinearMap hP)
  rwa [← toLinearMap_one, ← toLinearMap_sub] at h

end OneSub

end ContinuousLinearMap.IsIdempotentElem

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import SymplecticGeometry.LinearAlgebra.Projection

/-!
# Idempotent continuous linear maps

An idempotent continuous linear map `P` fixes each of its values. It splits its domain into its
range and its kernel, which are complements, and `v - P v` is the component of a vector `v` in the
kernel. This file states these facts, and gives the kernel and the range of the complementary
idempotent `1 - P` as a continuous linear map: they are the range and the kernel of `P`.
Mathlib states these for linear maps (`LinearMap.IsIdempotentElem.isCompl`,
`LinearMap.IsIdempotentElem.ker_eq_range_one_sub`,
`LinearMap.IsIdempotentElem.range_eq_ker_one_sub`).

## Main results

* `ContinuousLinearMap.IsIdempotentElem.apply_apply`: an idempotent `P` satisfies `P (P v) = P v`
  for every vector `v`.
* `ContinuousLinearMap.IsIdempotentElem.isCompl`: the range and the kernel of an idempotent `P`
  are complements.
* `ContinuousLinearMap.IsIdempotentElem.sub_apply_mem_ker`: an idempotent `P` kills `v - P v`.
* `ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub`: the kernel of an idempotent `P` is
  the range of `1 - P`.
* `ContinuousLinearMap.IsIdempotentElem.range_eq_ker_one_sub`: the range of an idempotent `P` is
  the kernel of `1 - P`.
-/

public section

namespace ContinuousLinearMap.IsIdempotentElem

/-- An idempotent continuous linear map fixes each of its values: `p (p x) = p x`. -/
theorem apply_apply {S V : Type*} [Semiring S] [TopologicalSpace V] [AddCommMonoid V]
    [Module S V] {p : V →L[S] V} (hp : IsIdempotentElem p) (x : V) : p (p x) = p x := by
  rw [← mul_apply_eq_comp, hp.eq]

/-- The range and the kernel of an idempotent continuous linear map `P` are complements: this is
`LinearMap.IsIdempotentElem.isCompl` for the underlying linear map. -/
theorem isCompl {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
    {P : M →L[R] M} (hP : IsIdempotentElem P) : IsCompl P.range P.ker :=
  LinearMap.IsIdempotentElem.isCompl (toLinearMap hP)

/-- An idempotent continuous linear map `P` kills `v - P v`: this vector is the component of `v`
in the kernel of `P`: this is `LinearMap.IsIdempotentElem.sub_apply_mem_ker` for the underlying
linear map. -/
theorem sub_apply_mem_ker {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] {P : M →L[R] M} (hP : IsIdempotentElem P) (v : M) : v - P v ∈ P.ker :=
  LinearMap.IsIdempotentElem.sub_apply_mem_ker (toLinearMap hP) v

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

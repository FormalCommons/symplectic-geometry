/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.LinearAlgebra.Projection
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Complements given by an idempotent continuous linear map

An idempotent continuous linear map `P` splits its domain into its range and its kernel. This
file states that splitting for subspaces given only by their underlying sets, the range of `P`
and the zeros of `P`, as they appear when a subspace is described by a condition on vectors, and
for the images of the range and the kernel under a linear equivalence, as they appear when a
splitting of one space is carried to another. It also gives the kernel and the range of
the complementary idempotent `1 - P` as a continuous linear map: they are the
range and the kernel of `P`. Mathlib states these for linear maps
(`LinearMap.IsIdempotentElem.ker_eq_range_one_sub`,
`LinearMap.IsIdempotentElem.range_eq_ker_one_sub`).

## Main results

* `ContinuousLinearMap.IsIdempotentElem.ker_eq_range_one_sub`: the kernel of an idempotent `P` is
  the range of `1 - P`.
* `ContinuousLinearMap.IsIdempotentElem.range_eq_ker_one_sub`: the range of an idempotent `P` is
  the kernel of `1 - P`.
* `ContinuousLinearMap.IsIdempotentElem.isCompl_map_range_ker`: the images of the range and the
  kernel of an idempotent under a linear equivalence are complements.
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
  obtain rfl := ContinuousLinearMap.eq_range_of_coe_eq hEₛ
  obtain rfl := ContinuousLinearMap.eq_ker_of_coe_eq hEᵤ
  exact LinearMap.IsIdempotentElem.isCompl
    (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)

/-- The images of the range and the kernel of an idempotent continuous linear map `P` under a
linear equivalence `e` are complements. -/
theorem isCompl_map_range_ker {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [AddCommGroup N] [Module R N] {P : M →L[R] M} (hP : IsIdempotentElem P)
    (e : M ≃ₗ[R] N) : IsCompl (P.range.map e.toLinearMap) (P.ker.map e.toLinearMap) :=
  Submodule.isCompl_map e (LinearMap.IsIdempotentElem.isCompl (toLinearMap hP))

section OneSub

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] {P : M →L[R] M}

/-- The kernel of an idempotent continuous linear map `P` is the range of `1 - P`. -/
theorem ker_eq_range_one_sub (hP : IsIdempotentElem P) : P.ker = (1 - P).range := by
  have h := LinearMap.IsIdempotentElem.ker_eq_range_one_sub
    (isIdempotentElem_toLinearMap_iff.2 hP)
  rwa [← toLinearMap_one, ← toLinearMap_sub] at h

/-- The range of an idempotent continuous linear map `P` is the kernel of `1 - P`. -/
theorem range_eq_ker_one_sub (hP : IsIdempotentElem P) : P.range = (1 - P).ker := by
  have h := LinearMap.IsIdempotentElem.range_eq_ker_one_sub
    (isIdempotentElem_toLinearMap_iff.2 hP)
  rwa [← toLinearMap_one, ← toLinearMap_sub] at h

end OneSub

end ContinuousLinearMap.IsIdempotentElem

end

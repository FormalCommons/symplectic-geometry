/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Endomorphisms of a free module of rank one

Over a commutative semiring `R`, every endomorphism of a module linearly equivalent to `R` is
multiplication by a scalar (`LinearEquiv.exists_eq_smul_id`). Unlike
`LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one`, this needs no rank condition on `R`.
-/

public section

namespace LinearEquiv

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- If `M` is linearly equivalent to `R`, every endomorphism of `M` is multiplication by a
scalar. -/
theorem exists_eq_smul_id (e : M ≃ₗ[R] R) (g : M →ₗ[R] M) : ∃ a : R, g = a • LinearMap.id := by
  refine ⟨e (g (e.symm 1)), LinearMap.ext fun y ↦ e.injective ?_⟩
  have hy : y = e y • e.symm 1 := by rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
  rw [hy]
  simp [mul_comm]

end LinearEquiv

end

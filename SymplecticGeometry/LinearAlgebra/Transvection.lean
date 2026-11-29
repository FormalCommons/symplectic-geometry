/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The inverse of a dilatransvection

Mathlib's `LinearEquiv.dilatransvection h`, for a linear form `f` and a vector `v` such that
`h : IsUnit (1 + f v)`, is the linear equivalence `x ↦ x + f x • v`. This file states its inverse
as a formula: it sends `x` to `x - f x • (1 + f v)⁻¹ • v`, where the inverse is taken in the group
of units of the ring.

## Main results

* `LinearEquiv.dilatransvection.symm_apply`: `(dilatransvection h).symm x` is
  `x - f x • (1 + f v)⁻¹ • v`.
-/

public section

namespace LinearEquiv.dilatransvection

open Module

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- The inverse of the dilatransvection `x ↦ x + f x • v` sends `x` to
`x - f x • (1 + f v)⁻¹ • v`. -/
theorem symm_apply {f : Dual R V} {v : V} (h : IsUnit (1 + f v)) (x : V) :
    (dilatransvection h).symm x = x - f x • ((h.unit⁻¹ : Rˣ) : R) • v := by
  have hu : ((h.unit⁻¹ : Rˣ) : R) * f v = 1 - ((h.unit⁻¹ : Rˣ) : R) := by
    rw [eq_sub_iff_add_eq, ← mul_add_one, add_comm (f v), h.val_inv_mul]
  rw [symm_apply_eq, dilatransvection.apply, map_sub, LinearMap.map_smul, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul, hu, mul_one_sub, sub_sub_cancel, smul_smul, sub_add_cancel]

end LinearEquiv.dilatransvection

end

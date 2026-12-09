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

* `LinearEquiv.dilatransvection.symm_toLinearMap`: as a linear map, `(dilatransvection h).symm`
  is `LinearMap.transvection f (-(1 + f v)⁻¹ • v)`, the counterpart of Mathlib's
  `LinearEquiv.dilatransvection.coe_toLinearMap`.
* `LinearEquiv.dilatransvection.symm_apply`: `(dilatransvection h).symm x` is
  `x - f x • (1 + f v)⁻¹ • v`.
-/

public section

namespace LinearEquiv.dilatransvection

open Module

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- As a linear map, the inverse of `dilatransvection h` is the transvection
`LinearMap.transvection f (-(1 + f v)⁻¹ • v)`, the inverse being taken in the group of units of
the ring. -/
@[simp]
theorem symm_toLinearMap {f : Dual R V} {v : V} (h : IsUnit (1 + f v)) :
    (dilatransvection h).symm.toLinearMap = LinearMap.transvection f (-h.unit⁻¹ • v) :=
  (rfl)

/-- The inverse of the dilatransvection `x ↦ x + f x • v` sends `x` to
`x - f x • (1 + f v)⁻¹ • v`. -/
theorem symm_apply {f : Dual R V} {v : V} (h : IsUnit (1 + f v)) (x : V) :
    (dilatransvection h).symm x = x - f x • ((h.unit⁻¹ : Rˣ) : R) • v := by
  rw [← LinearEquiv.coe_toLinearMap, symm_toLinearMap, LinearMap.transvection.apply,
    Units.smul_def, Units.val_neg, neg_smul, smul_neg, sub_eq_add_neg]

end LinearEquiv.dilatransvection

end

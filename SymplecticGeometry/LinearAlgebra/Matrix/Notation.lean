/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Vectors of length two in affine form

A vector `v : Fin 2 → K` whose second entry is nonzero is a multiple of `![v 0 / v 1, 1]`, and
one whose first entry is nonzero is a multiple of `![1, v 1 / v 0]`. These are the affine
coordinates of `v` in the two standard charts of the projective line. The lemmas hold in any
commutative group with zero, such as a field.

## Main results

* `Matrix.inv_smul_eq_vec2_div_one`: `(v 1)⁻¹ • v = ![v 0 / v 1, 1]` when `v 1 ≠ 0`.
* `Matrix.eq_smul_vec2_div_one`: `v = v 1 • ![v 0 / v 1, 1]` when `v 1 ≠ 0`.
* `Matrix.inv_smul_eq_vec2_one_div`: `(v 0)⁻¹ • v = ![1, v 1 / v 0]` when `v 0 ≠ 0`.
-/

public section

namespace Matrix

variable {K : Type*} [CommGroupWithZero K]

/-- **The affine coordinate of a vector with nonzero second entry.** Dividing `v` by `v 1` gives
`![v 0 / v 1, 1]`. -/
theorem inv_smul_eq_vec2_div_one {v : Fin 2 → K} (h : v 1 ≠ 0) :
    (v 1)⁻¹ • v = ![v 0 / v 1, 1] := by
  ext i
  fin_cases i <;> simp [div_eq_inv_mul, h]

/-- A vector with nonzero second entry is that entry times `![v 0 / v 1, 1]`. -/
theorem eq_smul_vec2_div_one {v : Fin 2 → K} (h : v 1 ≠ 0) :
    v = v 1 • ![v 0 / v 1, 1] := by
  rw [← inv_smul_eq_vec2_div_one h, smul_inv_smul₀ h]

/-- **The affine coordinate of a vector with nonzero first entry.** Dividing `v` by `v 0` gives
`![1, v 1 / v 0]`. -/
theorem inv_smul_eq_vec2_one_div {v : Fin 2 → K} (h : v 0 ≠ 0) :
    (v 0)⁻¹ • v = ![1, v 1 / v 0] := by
  ext i
  fin_cases i <;> simp [div_eq_inv_mul, h]

end Matrix

end

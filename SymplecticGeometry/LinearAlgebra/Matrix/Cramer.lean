/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Cramer's rule over a field

For a field, `Matrix.mulVec_cramer` shows that `(det A)⁻¹ • cramer A b` solves `A x = b` when
`det A ≠ 0`; multiplying `A` and `b` by the same nonzero scalar does not change it. Entrywise
bounds for `cramer A b` are Tau Ceti's `Matrix.abv_cramer_apply_le`, and its compatibility with
ring homomorphisms is Tau Ceti's `RingHom.map_cramer_apply`.

## Main results

* `Matrix.mulVec_inv_det_smul_cramer`: Cramer's rule in the form `A ((det A)⁻¹ • cramer A b) = b`.
* `Matrix.cramer_smul_smul`: over any commutative ring, scaling `A` and `b` by `r` scales
  `cramer A b` by `r ^ n`.
* `Matrix.inv_det_smul_cramer_smul_smul`: over a field, this solution does not change when `A`
  and `b` are both multiplied by the same nonzero scalar.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Cramer's rule.** If `det A ≠ 0`, then `x = (det A)⁻¹ • cramer A b` solves `A x = b`. -/
theorem mulVec_inv_det_smul_cramer {K : Type*} [Field K] (A : Matrix n n K) (b : n → K)
    (h : A.det ≠ 0) : A *ᵥ (A.det⁻¹ • cramer A b) = b := by
  rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Multiplying both `A` and `b` by the same scalar `r` multiplies `cramer A b` by `r ^ n`,
where `n` is the size of `A`. -/
theorem cramer_smul_smul (A : Matrix n n R) (b : n → R) (r : R) :
    cramer (r • A) (r • b) = r ^ Fintype.card n • cramer A b := by
  cases isEmpty_or_nonempty n
  · exact Subsingleton.elim _ _
  rw [cramer_smul, LinearMap.smul_apply, map_smul, smul_smul, ← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]

/-- Multiplying both `A` and `b` by the same nonzero scalar `r` does not change
`(det A)⁻¹ • cramer A b`. -/
theorem inv_det_smul_cramer_smul_smul {K : Type*} [Field K] (A : Matrix n n K) (b : n → K)
    {r : K} (hr : r ≠ 0) : (r • A).det⁻¹ • cramer (r • A) (r • b) = A.det⁻¹ • cramer A b := by
  rw [cramer_smul_smul, det_smul, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]

end Matrix

end

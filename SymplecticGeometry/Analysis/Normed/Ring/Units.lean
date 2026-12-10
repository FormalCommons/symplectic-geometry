/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Ring.Units

/-!
# Units of a normed algebra on a segment

Let `R` be a normed algebra over a normed field `𝕜` in which geometric series of elements of norm
less than one are summable (`HasSummableGeomSeries R`; a complete `R` has this property). Let `a`
be a unit and `b` an element with `‖a⁻¹ b - 1‖ < 1`. Then every point `(1 - s) a + s b` of
the segment from `a` to `b`, for a scalar `‖s‖ ≤ 1`, is a unit
(`Units.isUnit_one_sub_smul_add_smul_of_norm_lt_one`): it is `a + s (b - a)`, a unit by Tau Ceti's
`NormedRing.isUnit_add_of_norm_inv_mul_lt_one`.

## References

* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §2.1 (nearby clutching functions are
  homotopic).
-/

public section

namespace Units

variable {𝕜 R : Type*} [NormedField 𝕜] [NormedRing R] [NormedAlgebra 𝕜 R]
  [HasSummableGeomSeries R]

/-- If `a` is a unit of a normed algebra with summable geometric series (for instance a complete
normed algebra) and `‖a⁻¹ b - 1‖ < 1`, then `(1 - s) a + s b` is a unit for every scalar `s` with
`‖s‖ ≤ 1`. -/
theorem isUnit_one_sub_smul_add_smul_of_norm_lt_one (a : Rˣ) {b : R}
    (h : ‖(↑a⁻¹ : R) * b - 1‖ < 1) {s : 𝕜} (hs : ‖s‖ ≤ 1) :
    IsUnit ((1 - s) • (a : R) + s • b) := by
  have hD : ‖(↑a⁻¹ : R) * (s • (b - a))‖ < 1 := by
    rw [mul_smul_comm, mul_sub, Units.inv_mul]
    exact (norm_smul_le _ _).trans_lt (by nlinarith [norm_nonneg ((↑a⁻¹ : R) * b - 1)])
  have hfac : (1 - s) • (a : R) + s • b = a + s • (b - a) := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [hfac]
  exact NormedRing.isUnit_add_of_norm_inv_mul_lt_one a hD

end Units

end

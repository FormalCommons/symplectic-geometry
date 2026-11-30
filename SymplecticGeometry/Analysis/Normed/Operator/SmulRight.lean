/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The norm of a rank-one map valued in a normed algebra

Let `𝕜'` be a normed algebra over a nontrivially normed field `𝕜`, `F` a normed space over `𝕜'`,
`e : E →L[𝕜] 𝕜'` and `a : F`. The rank-one map `e.smulRight a : x ↦ e x • a` has norm exactly
`‖e‖ * ‖a‖`. Mathlib's `ContinuousLinearMap.norm_smulRight_apply` is this equality for
`𝕜' = 𝕜`, and Tau Ceti's `ContinuousLinearMap.norm_smulRight_le` is its upper half; the lower
half is what is new here. A typical case is a real-linear map `e` valued in `ℂ` and a vector `a`
of a complex normed space.

From the equality, if `A = γ • B + e.smulRight a`, the rank-one part is bounded by the other two:
`‖e‖ * ‖a‖ ≤ ‖A‖ + ‖γ‖ * ‖B‖`. This applies to the derivative of a product `f • u`, whose
derivative at a point `z` is `f z • fderiv u z + (fderiv f z).smulRight (u z)`.

## Main results

* `ContinuousLinearMap.norm_smulRight_eq`: `‖e.smulRight a‖ = ‖e‖ * ‖a‖`.
* `ContinuousLinearMap.norm_mul_norm_le_of_eq_smul_add_smulRight`: if
  `A = γ • B + e.smulRight a`, then `‖e‖ * ‖a‖ ≤ ‖A‖ + ‖γ‖ * ‖B‖`.

The proof of the lower half of `norm_smulRight_eq` follows that of Mathlib's
`ContinuousLinearMap.norm_smulRight_apply`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- The rank-one map `x ↦ e x • a`, for `e` valued in a normed algebra `𝕜'` over the scalars
and `a` in a normed `𝕜'`-space, has norm `‖e‖ * ‖a‖`. -/
theorem norm_smulRight_eq (e : E →L[𝕜] 𝕜') (a : F) : ‖e.smulRight a‖ = ‖e‖ * ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    rw [smulRight_apply, norm_smul, mul_right_comm]
    gcongr
    exact e.le_opNorm x
  · obtain ha | ha := (norm_nonneg a).eq_or_lt'
    · simp [ha]
    · rw [← le_div_iff₀ ha]
      refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ ha, ← norm_smul, ← smulRight_apply]
      exact le_opNorm _ x

/-- If `A = γ • B + e.smulRight a`, then the rank-one part is bounded by the other two:
`‖e‖ * ‖a‖ ≤ ‖A‖ + ‖γ‖ * ‖B‖`. -/
theorem norm_mul_norm_le_of_eq_smul_add_smulRight {A B : E →L[𝕜] F} {γ : 𝕜'}
    {e : E →L[𝕜] 𝕜'} {a : F} (h : A = γ • B + e.smulRight a) :
    ‖e‖ * ‖a‖ ≤ ‖A‖ + ‖γ‖ * ‖B‖ := by
  rw [← norm_smulRight_eq, eq_sub_of_add_eq' h.symm]
  exact (norm_sub_le _ _).trans (add_le_add_right (opNorm_smul_le γ B) _)

end ContinuousLinearMap

end

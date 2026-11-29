/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# A lower bound for a scaled map plus a rank-one error

Let `f : E →L[𝕜] F` be bounded below by `c` at a vector `v`, so `c * ‖v‖ ≤ ‖f v‖`, and let
`F` be a normed space over a normed `𝕜`-algebra `𝕜'`. For a scalar `γ : 𝕜'` with
`r ≤ ‖γ‖`, `0 < r`, a functional `e : E →L[𝕜] 𝕜'` with `‖e‖ ≤ K`, and a vector `a : F`, the
map `γ • f + e.smulRight a` sends `v` to `γ • f v + e v • a`. Its norm is at least
`‖γ‖ ‖f v‖ - ‖e v‖ ‖a‖`. When `γ • a` is small, `‖γ • a‖ ≤ c'`, with a constant `c'` such that
`c' * (r + K) ≤ r ^ 2 * c`, this is at least `c' * ‖v‖`.

This is the pointwise estimate behind the derivative of a product `g • u`, whose derivative at
`z` is `g z • fderiv u z + (fderiv g z).smulRight (u z)`.

## Main results

* `ContinuousLinearMap.mul_norm_le_norm_smul_add_smulRight_apply`: the lower bound
  `c' * ‖v‖ ≤ ‖(γ • f + e.smulRight a) v‖`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 𝕜' E F : Type*} [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]

/-- Let `0 < r ≤ ‖γ‖`, `‖e‖ ≤ K`, `c' * (r + K) ≤ r ^ 2 * c` and `‖γ • a‖ ≤ c'`. If
`c * ‖v‖ ≤ ‖f v‖`, then `c' * ‖v‖ ≤ ‖(γ • f + e.smulRight a) v‖`. -/
theorem mul_norm_le_norm_smul_add_smulRight_apply {f : E →L[𝕜] F} {a : F} {γ : 𝕜'}
    {e : E →L[𝕜] 𝕜'} {r K c c' : ℝ} (hr : 0 < r) (hγ : r ≤ ‖γ‖) (he : ‖e‖ ≤ K)
    (hc' : c' * (r + K) ≤ r ^ 2 * c) (ha : ‖γ • a‖ ≤ c') {v : E} (hf : c * ‖v‖ ≤ ‖f v‖) :
    c' * ‖v‖ ≤ ‖(γ • f + e.smulRight a) v‖ := by
  rw [norm_smul] at ha
  have hv := norm_nonneg v
  have hK : 0 ≤ K := (norm_nonneg e).trans he
  have hra : r * ‖a‖ ≤ c' := (mul_le_mul_of_nonneg_right hγ (norm_nonneg a)).trans ha
  have hc : 0 ≤ c := by
    have : 0 ≤ c' * (r + K) :=
      mul_nonneg ((by positivity : 0 ≤ r * ‖a‖).trans hra) (by positivity)
    exact nonneg_of_mul_nonneg_right (this.trans hc') (by positivity)
  have hev : ‖e v‖ ≤ K * ‖v‖ := e.le_of_opNorm_le he v
  have hlow : ‖γ‖ * ‖f v‖ - ‖e v‖ * ‖a‖ ≤ ‖(γ • f + e.smulRight a) v‖ := by
    rw [add_apply, smul_apply, smulRight_apply, ← norm_smul, ← norm_smul]
    simpa using norm_sub_norm_le (γ • f v) (-(e v • a))
  have h1 : r * (c * ‖v‖) ≤ ‖γ‖ * ‖f v‖ := mul_le_mul hγ hf (by positivity) (hr.le.trans hγ)
  have h2 : ‖e v‖ * (r * ‖a‖) ≤ K * ‖v‖ * c' :=
    mul_le_mul hev hra (by positivity) (by positivity)
  refine le_trans (le_of_mul_le_mul_left ?_ hr) hlow
  nlinarith [mul_le_mul_of_nonneg_left h1 hr.le, mul_le_mul_of_nonneg_right hc' hv]

end ContinuousLinearMap

end

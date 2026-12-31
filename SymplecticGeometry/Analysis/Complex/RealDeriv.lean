/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The real derivative of `z ↦ τ / z` on `ℂ`

For `τ : ℂ`, the map `z ↦ τ / z` has, at `z ≠ 0`, the real derivative multiplication by
`-(τ / z ^ 2)` (`Complex.hasFDerivAt_real_const_div`). Its operator norm is `‖τ‖ / ‖z‖ ^ 2`
(`Complex.norm_fderiv_real_const_div`), and it depends continuously on `z ≠ 0`
(`Complex.continuousOn_fderiv_real_const_div`). These are the real counterparts, through Mathlib's
`HasDerivAt.complexToReal_fderiv`, of the complex derivative of `z ↦ τ / z`.
-/

public section

open Set

namespace Complex

/-- The real derivative of `z ↦ τ / z` on `ℂ` at `z ≠ 0` is multiplication by `-(τ / z ^ 2)`. -/
theorem hasFDerivAt_real_const_div {z : ℂ} (τ : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun y : ℂ ↦ τ / y) (-(τ / z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) z := by
  have h : HasDerivAt (fun y : ℂ ↦ τ / y) (-(τ / z ^ 2)) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul τ
  exact h.complexToReal_fderiv

/-- At `z ≠ 0`, the real derivative of `z ↦ τ / z` on `ℂ` has operator norm `‖τ‖ / ‖z‖ ^ 2`. -/
theorem norm_fderiv_real_const_div {z : ℂ} (τ : ℂ) (hz : z ≠ 0) :
    ‖fderiv ℝ (fun y : ℂ ↦ τ / y) z‖ = ‖τ‖ / ‖z‖ ^ 2 := by
  rw [(hasFDerivAt_real_const_div τ hz).fderiv, norm_smul, norm_one, mul_one, norm_neg, norm_div,
    norm_pow]

/-- The real derivative of `z ↦ τ / z` on `ℂ` is continuous on the nonzero points. -/
theorem continuousOn_fderiv_real_const_div (τ : ℂ) :
    ContinuousOn (fun z ↦ fderiv ℝ (fun y : ℂ ↦ τ / y) z) {0}ᶜ :=
  ((continuousOn_const.div (continuousOn_id.pow 2) fun _ hz ↦
    pow_ne_zero 2 hz).neg.smul continuousOn_const).congr fun _ hz ↦
      (hasFDerivAt_real_const_div τ hz).fderiv

end Complex

end

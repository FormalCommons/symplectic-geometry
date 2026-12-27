/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The extension of an unbounded linear map is zero

Mathlib's `LinearMap.extendOfNorm f e` extends a linear map `f : E →ₛₗ[σ₁₂] F` along a dense map
`e : E →ₗ[𝕜] Eₗ`, given a bound `‖f x‖ ≤ C * ‖e x‖`. This file records its value when no such
bound exists: it is `0`, without any density assumption on `e`.

## Main results

* `LinearMap.extendOfNorm_eq_zero`: if no bound `‖f x‖ ≤ C * ‖e x‖` holds, then
  `f.extendOfNorm e = 0`.
-/

public section

namespace LinearMap

variable {𝕜 𝕜₂ E Eₗ F : Type*} [NormedDivisionRing 𝕜] [NormedDivisionRing 𝕜₂]
  {σ₁₂ : 𝕜 →+* 𝕜₂} [AddCommGroup E] [SeminormedAddCommGroup Eₗ] [NormedAddCommGroup F]
  [Module 𝕜 E] [Module 𝕜₂ F] [IsBoundedSMul 𝕜₂ F] [Module 𝕜 Eₗ] [IsBoundedSMul 𝕜 Eₗ]
  [CompleteSpace F] {f : E →ₛₗ[σ₁₂] F} {e : E →ₗ[𝕜] Eₗ}

/-- If there is no constant `C` with `‖f x‖ ≤ C * ‖e x‖` for all `x`, then the extension
`f.extendOfNorm e` is the zero map. -/
theorem extendOfNorm_eq_zero (h : ¬∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖) : f.extendOfNorm e = 0 := by
  simp only [extendOfNorm, compLeftInverse, h, ↓reduceDIte, ContinuousLinearMap.extend]
  split_ifs with hdi
  · ext y : 1
    exact congrFun ((hdi.2.isDenseInducing hdi.1).extend_unique (g := 0)
      (fun _ ↦ by simp) continuous_const) y
  · rfl

end LinearMap

end

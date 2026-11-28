/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.Bilinear

/-!
# The derivative of a centred quadratic form

For a symmetric continuous bilinear form `B` on a real normed space and a point `p`, the function
`x ↦ B (x - p) (x - p) / 2` has derivative `B (y - p)` at every `y`. It is the quadratic model of
a function with critical point `p` and second derivative `B` there. The statement follows from
Tau Ceti's `ContinuousLinearMap.hasFDerivAt_apply_self`, the derivative of `z ↦ B z z`, by the
chain rule and the symmetry of `B`.

## Main results

* `ContinuousLinearMap.hasFDerivAt_apply_sub_apply_sub_div_two`, and its `fderiv` form
  `ContinuousLinearMap.fderiv_apply_sub_apply_sub_div_two`.
-/

public section

namespace ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : F →L[ℝ] F →L[ℝ] ℝ}

/-- For a symmetric continuous bilinear form `B`, the function `x ↦ B (x - p) (x - p) / 2` has
derivative `B (y - p)` at every `y`. -/
theorem hasFDerivAt_apply_sub_apply_sub_div_two (hB : ∀ u v, B u v = B v u) (p y : F) :
    HasFDerivAt (fun x ↦ B (x - p) (x - p) / 2) (B (y - p)) y := by
  have h := ((B.hasFDerivAt_apply_self (y - p)).comp y
    (hasFDerivAt_sub_const (𝕜 := ℝ) p)).const_smul (2⁻¹ : ℝ)
  convert h using 1
  · ext x
    simp [div_eq_inv_mul]
  · ext v
    simp only [smul_apply, comp_apply, add_apply, flip_apply, hB v, id_apply, smul_eq_mul,
      ← two_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel_left₀]

/-- For a symmetric continuous bilinear form `B`, the differential of
`x ↦ B (x - p) (x - p) / 2` at `y` is `B (y - p)`. -/
theorem fderiv_apply_sub_apply_sub_div_two (hB : ∀ u v, B u v = B v u) (p y : F) :
    fderiv ℝ (fun x ↦ B (x - p) (x - p) / 2) y = B (y - p) :=
  (hasFDerivAt_apply_sub_apply_sub_div_two hB p y).fderiv

end ContinuousLinearMap

end

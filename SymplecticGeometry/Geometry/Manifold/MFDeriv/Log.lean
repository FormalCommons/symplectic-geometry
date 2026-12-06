/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The derivative of the logarithm of a function on a manifold

For a real function `g` on a manifold, differentiable at `x` with `g x ≠ 0`, the derivative of
`y ↦ log (g y)` at `x` is `(g x)⁻¹ • dg_x` (`mvfderiv_log_comp`), by Tau Ceti's chain rule
`TauCeti.mvfderiv_scalar_comp` and `Real.deriv_log`. So `log ∘ g` and `g` have the same critical
points away from the zeros of `g` (`mvfderiv_log_comp_eq_zero_iff`), as for the squared norm of a
section of a Hermitian line bundle and its logarithm. With a sign, the derivative of
`y ↦ -log (g y)` is `-(g x)⁻¹ • dg_x` (`mvfderiv_neg_log_comp`), so for a differentiable `g` with no
zero, `-log ∘ g` has the critical points of `g` (`TauCeti.criticalPoints_neg_log_comp`).
-/

public section

open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℝ} {x : M}

/-- The derivative of `y ↦ log (g y)` at a point `x` where `g` is differentiable and nonzero is
`(g x)⁻¹ • dg_x`. -/
theorem mvfderiv_log_comp (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hx : g x ≠ 0) :
    mvfderiv I (fun y ↦ Real.log (g y)) x = (g x)⁻¹ • mvfderiv I g x := by
  rw [← Real.deriv_log]
  exact TauCeti.mvfderiv_scalar_comp hg (Real.differentiableAt_log hx)

/-- The derivative of `y ↦ -log (g y)` at a point `x` where `g` is differentiable and nonzero
is `-(g x)⁻¹ • dg_x`. -/
theorem mvfderiv_neg_log_comp (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hx : g x ≠ 0) :
    mvfderiv I (fun y ↦ -Real.log (g y)) x = -(g x)⁻¹ • mvfderiv I g x := by
  rw [← Pi.neg_def, mvfderiv_neg, mvfderiv_log_comp hg hx, neg_smul]

/-- At a point `x` where `g` is differentiable and nonzero, `y ↦ log (g y)` is critical exactly
when `g` is. -/
theorem mvfderiv_log_comp_eq_zero_iff (hg : MDifferentiableAt I 𝓘(ℝ) g x) (hx : g x ≠ 0) :
    mvfderiv I (fun y ↦ Real.log (g y)) x = 0 ↔ mvfderiv I g x = 0 := by
  rw [mvfderiv_log_comp hg hx, smul_eq_zero, or_iff_right (inv_ne_zero hx)]

/-- If `g` is differentiable and has no zero, then `y ↦ -log (g y)` has the same critical points
as `g`. -/
theorem TauCeti.criticalPoints_neg_log_comp (hg : MDifferentiable I 𝓘(ℝ) g)
    (hg₀ : ∀ x, g x ≠ 0) :
    criticalPoints I (fun y ↦ -Real.log (g y)) = criticalPoints I g :=
  Set.ext fun x ↦ by
    rw [mem_criticalPoints, mem_criticalPoints, mvfderiv_neg_log_comp (hg x) (hg₀ x), smul_eq_zero,
      or_iff_right (neg_ne_zero.2 (inv_ne_zero (hg₀ x)))]

end

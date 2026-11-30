/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# `∂` of the inverse of a complex function

For a function `g : M → ℂ` on a manifold and a point `x` with `g x ≠ 0`, the derivative of
`y ↦ (g y)⁻¹` at `x` is `-(g x ^ 2)⁻¹ • dg_x` (`mvfderiv_fun_inv`), and so, for an almost
complex structure `j`, `∂ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂ g x`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`). Both hold also where `g` is not
differentiable at `x`, since `g⁻¹` is not differentiable there either and both sides vanish. In
particular `g⁻¹` and `g` have the same zeros of `∂` away from the zeros of `g`
(`TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv_eq_zero_iff`). The first result is
the counterpart for complex functions of `mvfderiv_log_comp`, which uses Tau Ceti's
`TauCeti.mvfderiv_comp_apply_of_differentiableAt` in the same way.

## Main results

* `mvfderiv_fun_inv`.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv`.
* `TauCeti.SmoothAlmostComplexStructure.delFunction_fun_inv_eq_zero_iff`.
-/

public section

open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {g : M → ℂ} {x : M}

/-- The derivative of `y ↦ (g y)⁻¹` at a point `x` with `g x ≠ 0` is `-(g x ^ 2)⁻¹ • dg_x`.
Where `g` is not differentiable at `x`, neither is `g⁻¹`, and both sides vanish. -/
theorem mvfderiv_fun_inv (hx : g x ≠ 0) :
    mvfderiv I (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ • mvfderiv I g x := by
  by_cases hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x
  · have hφ : HasFDerivAt (fun z : ℂ ↦ z⁻¹)
        (((1 : ℂ →L[ℂ] ℂ).smulRight (-(g x ^ 2)⁻¹)).restrictScalars ℝ) (g x) :=
      (hasDerivAt_inv hx).hasFDerivAt.restrictScalars ℝ
    ext v
    rw [show (fun y ↦ (g y)⁻¹) = (fun z : ℂ ↦ z⁻¹) ∘ g from rfl,
      TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hg, hφ.fderiv]
    rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm, neg_mul]
  · have hg' : ¬ MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ (g y)⁻¹) x := fun h ↦ hg (by
      simpa only [Function.comp_def, inv_inv] using
        ((differentiableAt_inv (inv_ne_zero hx) :
          DifferentiableAt ℂ (fun z : ℂ ↦ z⁻¹) (g x)⁻¹).restrictScalars ℝ).comp_mdifferentiableAt
          (f := fun y ↦ (g y)⁻¹) (x := x) h)
    simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hg,
      mfderiv_zero_of_not_mdifferentiableAt hg']

namespace TauCeti.SmoothAlmostComplexStructure

variable [IsManifold I ∞ M] (j : SmoothAlmostComplexStructure I M)

/-- At a point `x` with `g x ≠ 0`, `∂ (g⁻¹) x = -(g x ^ 2)⁻¹ • ∂ g x`. -/
theorem delFunction_fun_inv (hx : g x ≠ 0) :
    j.delFunction (fun y ↦ (g y)⁻¹) x = -(g x ^ 2)⁻¹ • j.delFunction g x := by
  ext v
  rw [smul_apply, delFunction_apply, delFunction_apply, mvfderiv_fun_inv hx, smul_apply,
    smul_apply]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- At a point `x` with `g x ≠ 0`, `∂` of `g⁻¹` vanishes exactly where `∂ g` does. -/
theorem delFunction_fun_inv_eq_zero_iff (hx : g x ≠ 0) :
    j.delFunction (fun y ↦ (g y)⁻¹) x = 0 ↔ j.delFunction g x = 0 := by
  rw [j.delFunction_fun_inv hx, smul_eq_zero, or_iff_right (by simpa using hx)]

end TauCeti.SmoothAlmostComplexStructure

end

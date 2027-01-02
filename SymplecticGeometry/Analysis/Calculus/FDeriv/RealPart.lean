/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Real derivatives of the real part of a complex differentiable function

For `H : E → ℂ` complex differentiable at `x`, the real derivative of `z ↦ Re (H z)` at `x` is the
real part of the complex derivative (`DifferentiableAt.fderiv_re`). Its second-order companion is
Tau Ceti's `TauCeti.fderiv_fderiv_re_apply`.

Since taking the real part does not increase the norm, the first and second real derivatives of
the real parts of two such functions differ by at most the difference of their complex
derivatives (`DifferentiableAt.norm_fderiv_re_sub_fderiv_re_le`,
`ContDiffAt.norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le`).
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G F : E → ℂ} {x : E}

/-- The real derivative of the real part of a complex differentiable function is the real part of
its complex derivative. -/
theorem DifferentiableAt.fderiv_re (hF : DifferentiableAt ℂ F x) :
    fderiv ℝ (fun z ↦ (F z).re) x = Complex.reCLM.comp ((fderiv ℂ F x).restrictScalars ℝ) :=
  (Complex.reCLM.hasFDerivAt.comp x (hF.hasFDerivAt.restrictScalars ℝ)).fderiv

/-- The real derivatives of the real parts of two complex differentiable functions differ by at
most the difference of their complex derivatives. -/
theorem DifferentiableAt.norm_fderiv_re_sub_fderiv_re_le (hG : DifferentiableAt ℂ G x)
    (hF : DifferentiableAt ℂ F x) :
    ‖fderiv ℝ (fun z ↦ (G z).re) x - fderiv ℝ (fun z ↦ (F z).re) x‖ ≤
      ‖fderiv ℂ G x - fderiv ℂ F x‖ := by
  rw [hG.fderiv_re, hF.fderiv_re]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simpa using (Complex.abs_re_le_norm _).trans ((fderiv ℂ G x - fderiv ℂ F x).le_opNorm v)

/-- The real second derivatives of the real parts of two complex `C²` functions differ by at most
the difference of their complex second derivatives. -/
theorem ContDiffAt.norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le (hG : ContDiffAt ℂ 2 G x)
    (hF : ContDiffAt ℂ 2 F x) :
    ‖fderiv ℝ (fderiv ℝ fun z ↦ (G z).re) x - fderiv ℝ (fderiv ℝ fun z ↦ (F z).re) x‖ ≤
      ‖fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  have h : (fderiv ℝ (fderiv ℝ fun z ↦ (G z).re) x - fderiv ℝ (fderiv ℝ fun z ↦ (F z).re) x) v w =
      ((fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x) v w).re := by
    simp [TauCeti.fderiv_fderiv_re_apply hG, TauCeti.fderiv_fderiv_re_apply hF]
  rw [h, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    ((fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x).le_opNorm₂ v w)

end

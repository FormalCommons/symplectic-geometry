/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.RCLike.Extend
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Nondegenerate critical points of the real part of a holomorphic function

Let `g : E → ℂ` be complex `C²` at a point `x` of a finite-dimensional complex normed space, with
`fderiv ℂ g x = 0`. By Tau Ceti's `TauCeti.fderiv_fderiv_re_apply`, the real Hessian of `Re ∘ g`
at `x` is `(v, w) ↦ Re (g''(x) v w)`, where `g''(x) = fderiv ℂ (fderiv ℂ g) x` is the complex
Hessian. Taking the real part of a complex-linear functional is injective, as it is the inverse
of Mathlib's equivalence `StrongDual.extendRCLikeL`, so the real Hessian is injective exactly
when the complex one is, and `x` is a nondegenerate critical point of `Re ∘ g` exactly when the
complex Hessian of `g` at `x` is injective.

This generalizes the library's
`ContinuousLinearMap.isNondegenerateCriticalPoint_re_apply_self_of_ker_eq_bot`, the case of a
quadratic form `g z = q z z`, whose complex Hessian is `q.flip + q`.

## Main results

* `DifferentiableAt.fderiv_re_eq_zero_iff`: at a point where `g` is complex differentiable, the
  real part of `g` has zero real derivative exactly when `g` has zero complex derivative.
* `ContDiffAt.isNondegenerateCriticalPoint_re_iff`: at a critical point `x` of a function `g`
  that is complex `C²` at `x`, the real part of `g` has a nondegenerate critical point exactly
  when the complex Hessian of `g` at `x` is injective.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Filter Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ} {x : E}

/-- **Critical points of the real part.** At a point `x` where `g : E → ℂ` is complex
differentiable, the real derivative of `z ↦ Re (g z)` vanishes exactly when the complex
derivative of `g` does: the former is the real part of the latter, and a complex-linear
functional vanishes exactly when its real part does. -/
theorem DifferentiableAt.fderiv_re_eq_zero_iff (hg : DifferentiableAt ℂ g x) :
    fderiv ℝ (fun z ↦ (g z).re) x = 0 ↔ fderiv ℂ g x = 0 := by
  have h := (Complex.reCLM.hasFDerivAt.comp x (hg.hasFDerivAt.restrictScalars ℝ)).fderiv
  simp only [Function.comp_def, Complex.reCLM_apply] at h
  have hΦ : Complex.reCLM.comp ((fderiv ℂ g x).restrictScalars ℝ) =
      (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm (fderiv ℂ g x) := by
    ext v
    simp [StrongDual.extendRCLikeL_symm_apply]
  rw [h, hΦ, ContinuousLinearEquiv.map_eq_zero_iff]

/-- **Nondegeneracy of the real part of a holomorphic function.** Let `g : E → ℂ` be complex `C²`
at a critical point `x` of a finite-dimensional complex normed space. Then `x` is a nondegenerate
critical point of `z ↦ Re (g z)` if and only if the complex Hessian
`fderiv ℂ (fderiv ℂ g) x : E →L[ℂ] E →L[ℂ] ℂ` is injective. -/
theorem ContDiffAt.isNondegenerateCriticalPoint_re_iff [FiniteDimensional ℂ E]
    (hg : ContDiffAt ℂ 2 g x) (hcrit : fderiv ℂ g x = 0) :
    IsNondegenerateCriticalPoint (fun z ↦ (g z).re) x ↔
      Function.Injective (fderiv ℂ (fderiv ℂ g) x) := by
  -- `Φ L` is the real part `Re ∘ L` of a complex-linear functional `L`.
  let Φ := (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := E)).symm
  have hR : ContDiffAt ℝ 2 (fun z ↦ (g z).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (hg.restrict_scalars ℝ)
  have hd1 : fderiv ℝ (fun z ↦ (g z).re) x = 0 :=
    (hg.differentiableAt two_ne_zero).fderiv_re_eq_zero_iff.2 hcrit
  have hd2 : fderiv ℝ (fderiv ℝ fun z ↦ (g z).re) x =
      (Φ : (E →L[ℂ] ℂ) →L[ℝ] E →L[ℝ] ℝ).comp ((fderiv ℂ (fderiv ℂ g) x).restrictScalars ℝ) := by
    ext v w
    simpa [Φ, StrongDual.extendRCLikeL_symm_apply] using fderiv_fderiv_re_apply hg v w
  rw [isNondegenerateCriticalPoint_iff_separatingLeft,
    ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective, hd2, hd1]
  simp only [hR, true_and, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.coe_restrictScalars']
  exact Φ.injective.of_comp_iff _

end

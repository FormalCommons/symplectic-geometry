/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.Analysis.Complex.RealFunctional

/-!
# Nondegenerate critical points of the real part of a holomorphic function

Let `g : E → ℂ` be complex `C²` at a point `x` of a finite-dimensional complex normed space, with
`fderiv ℂ g x = 0`. Near `x` the real derivative of `z ↦ Re (g z)` is the real part of the complex
derivative of `g`, so the real Hessian of `Re ∘ g` at `x` is `(v, w) ↦ Re (g''(x) v w)`, where
`g''(x) = fderiv ℂ (fderiv ℂ g) x` is the complex Hessian. A complex-linear functional vanishes
exactly when its real part does (`ContinuousLinearMap.reCLM_comp_restrictScalars_eq_zero_iff`),
so the real Hessian is injective exactly when the complex one is, and `x` is a nondegenerate
critical point of `Re ∘ g` exactly when the complex Hessian of `g` at `x` is injective.

This generalizes the library's
`ContinuousLinearMap.isNondegenerateCriticalPoint_re_apply_self_of_ker_eq_bot`, the case of a
quadratic form `g z = q z z`, whose complex Hessian is `q.flip + q`.

## Main results

* `ContDiffAt.isNondegenerateCriticalPoint_re_iff`: at a critical point `x` of a function `g`
  that is complex `C²` at `x`, the real part of `g` has a nondegenerate critical point exactly
  when the complex Hessian of `g` at `x` is injective.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Filter Topology TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ} {x : E}

/-- **Nondegeneracy of the real part of a holomorphic function.** Let `g : E → ℂ` be complex `C²`
at a critical point `x` of a finite-dimensional complex normed space. Then `x` is a nondegenerate
critical point of `z ↦ Re (g z)` if and only if the complex Hessian
`fderiv ℂ (fderiv ℂ g) x : E →L[ℂ] E →L[ℂ] ℂ` is injective. -/
theorem ContDiffAt.isNondegenerateCriticalPoint_re_iff [FiniteDimensional ℂ E]
    (hg : ContDiffAt ℂ 2 g x) (hcrit : fderiv ℂ g x = 0) :
    IsNondegenerateCriticalPoint (fun z ↦ (g z).re) x ↔
      Function.Injective (fderiv ℂ (fderiv ℂ g) x) := by
  -- `Φ L` is the real part of a complex-linear functional `L`, as a real-linear functional.
  let Φ : (E →L[ℂ] ℂ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E ℂ ℝ Complex.reCLM).comp
      (ContinuousLinearMap.restrictScalarsL ℂ E ℂ ℝ ℝ)
  have hΦ (L : E →L[ℂ] ℂ) : Φ L = Complex.reCLM.comp (L.restrictScalars ℝ) := rfl
  have hd1 {z : E} (hz : DifferentiableAt ℂ g z) :
      fderiv ℝ (fun z ↦ (g z).re) z = Φ (fderiv ℂ g z) := by
    rw [hΦ]
    exact (Complex.reCLM.hasFDerivAt.comp z (hz.hasFDerivAt.restrictScalars ℝ)).fderiv
  have hR : ContDiffAt ℝ 2 (fun z ↦ (g z).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x (hg.restrict_scalars ℝ)
  have hd : fderiv ℝ (fun z ↦ (g z).re) =ᶠ[𝓝 x] fun z ↦ Φ (fderiv ℂ g z) := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hd1 (hz.differentiableAt two_ne_zero)
  have hd2 : fderiv ℝ (fderiv ℝ fun z ↦ (g z).re) x =
      Φ.comp ((fderiv ℂ (fderiv ℂ g) x).restrictScalars ℝ) := by
    rw [hd.fderiv_eq]
    have h2 : DifferentiableAt ℂ (fderiv ℂ g) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (Φ.hasFDerivAt.comp x (h2.hasFDerivAt.restrictScalars ℝ)).fderiv
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun L hL ↦
    L.reCLM_comp_restrictScalars_eq_zero_iff.1 ((hΦ L).symm.trans hL)
  rw [isNondegenerateCriticalPoint_iff_separatingLeft,
    ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective, hd2,
    hd1 (hg.differentiableAt two_ne_zero), hcrit, map_zero]
  simp only [hR, true_and, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_restrictScalars']
  exact hinj.of_comp_iff _

end

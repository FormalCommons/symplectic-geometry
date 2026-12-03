/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Heat kernel smoothings are real analytic

On `EuclideanSpace ℝ ι`, the convolution `heatKernel t ⋆ h` of Tau Ceti's heat kernel with a
continuous compactly supported map `h` into a finite-dimensional real normed space is real
analytic on the whole space.

The proof extends the Gaussian integral to complex arguments. For a continuous compactly
supported `g : EuclideanSpace ℝ ι → ℂ` and `c : ℂ`, the map
`z ↦ ∫ y, g y * exp (-c ∑ⱼ (z j - y j)²)` on `ι → ℂ` is complex differentiable everywhere, by
differentiation under the integral sign over the fixed compact support of `g`; on a
finite-dimensional complex space it is therefore analytic. At the real points `z j = x j` its
value is a multiple of the real heat kernel smoothing, and restricting scalars to `ℝ` gives the
real analyticity of `heatKernel t ⋆ h` for real-valued `h`. A basis of the target reduces the
general case to this one.

This follows, in several variables, Tau Ceti's one-variable argument:
`TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul_sub_sq`
(`TauCeti/Analysis/Complex/GaussianTransform.lean`), as it is used in the proof of
`ContDiff.exists_analyticOnNhd_abs_sub_lt` (`TauCeti/Analysis/Analytic/Approximation.lean`).
Heat kernel smoothing is the analytic approximation step of the proof of Theorem 5.53 in
Cieliebak–Eliashberg.

No hypothesis on `t` is needed: for `t ≤ 0` the kernel is still `A * exp (-‖x‖² / (4t))` for a
constant `A` given by Mathlib's conventions, and the argument goes through unchanged.

## Main declarations

* `TauCeti.differentiable_integral_mul_cexp_neg_mul_sum_sub_sq`: Gaussian transforms of
  continuous compactly supported functions on `EuclideanSpace ℝ ι` extend to entire functions on
  `ι → ℂ`.
* `TauCeti.analyticOnNhd_heatKernel_convolution`: heat kernel smoothings of continuous
  compactly supported maps are real analytic.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 5.53.
-/

public section

namespace TauCeti

open MeasureTheory Complex Set
open scoped Convolution

variable {ι : Type*} [Fintype ι]

/-- **Gaussian transforms on a Euclidean space are entire.** For a continuous compactly supported
`g : EuclideanSpace ℝ ι → ℂ` and `c : ℂ`, the map `z ↦ ∫ y, g y * exp (-c ∑ⱼ (z j - y j)²)` is
complex differentiable on all of `ι → ℂ`. -/
theorem differentiable_integral_mul_cexp_neg_mul_sum_sub_sq {g : EuclideanSpace ℝ ι → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g) (c : ℂ) :
    Differentiable ℂ fun z : ι → ℂ ↦ ∫ y, g y * cexp (-c * ∑ j, (z j - y j) ^ 2) := by
  set Φ : (ι → ℂ) × (ι → ℂ) → ℂ := fun p ↦ cexp (-c * ∑ j, (p.1 j - p.2 j) ^ 2)
  have hΦ : ContDiff ℂ 1 Φ := by fun_prop
  let emb : EuclideanSpace ℝ ι → ι → ℂ := fun y j ↦ (y j : ℂ)
  have hemb : Continuous emb := by fun_prop
  intro z₀
  refine (hasFDerivAt_integral_of_compact_support (μ := volume) (U := univ) (K := tsupport g)
    (D := fun z y ↦ g y * Φ (z, emb y))
    (D₁ := fun z y ↦ g y • (fderiv ℂ Φ (z, emb y)).comp (ContinuousLinearMap.inl ℂ _ _))
    Filter.univ_mem hgs (fun z _ ↦ ?_) ?_ (fun z _ y ↦ ?_) (fun z _ y hy ↦ ?_)).differentiableAt
  · exact hg.mul (hΦ.continuous.comp (continuous_const.prodMk hemb))
  · exact ((hg.comp continuous_snd).smul (((hΦ.continuous_fderiv one_ne_zero).comp
      (continuous_fst.prodMk (hemb.comp continuous_snd))).clm_comp continuous_const)).continuousOn
  · exact ((hΦ.differentiable one_ne_zero (z, emb y)).hasFDerivAt_slice_fst).const_mul (g y)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- The real-valued case of `analyticOnNhd_heatKernel_convolution`. -/
private theorem analyticAt_heatKernel_convolution_of_real {h : EuclideanSpace ℝ ι → ℝ}
    (hc : Continuous h) (hs : HasCompactSupport h) (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    AnalyticAt ℝ (heatKernel t ⋆ h) x₀ := by
  set A := (4 * Real.pi * t) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2)
  set c : ℂ := (((4 * t)⁻¹ : ℝ) : ℂ)
  set G : (ι → ℂ) → ℂ := fun z ↦ ∫ y, ((A * h y : ℝ) : ℂ) * cexp (-c * ∑ j, (z j - y j) ^ 2)
  let emb : EuclideanSpace ℝ ι →L[ℝ] ι → ℂ :=
    ContinuousLinearMap.pi fun j ↦ ofRealCLM.comp (EuclideanSpace.proj j)
  have hGd : Differentiable ℂ G := differentiable_integral_mul_cexp_neg_mul_sum_sub_sq
    (by fun_prop) (hs.mul_left.comp_left Complex.ofReal_zero) c
  have hG : AnalyticAt ℂ G (emb x₀) :=
    hGd.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ _ (mem_univ _)
  have key : heatKernel t ⋆ h = fun x ↦ (G (emb x)).re := by
    funext x
    rw [convolution_lsmul_swap]
    have hy (y : EuclideanSpace ℝ ι) :
        ((A * h y : ℝ) : ℂ) * cexp (-c * ∑ j, (emb x j - y j) ^ 2) =
          ((heatKernel t (x - y) • h y : ℝ) : ℂ) := by
      rw [heatKernel_apply, smul_eq_mul, EuclideanSpace.norm_sq_eq]
      simp only [emb, c, A, ContinuousLinearMap.pi_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, PiLp.proj_apply, ofRealCLM_apply, PiLp.sub_apply,
        Real.norm_eq_abs, sq_abs]
      push_cast
      rw [mul_right_comm]
      congr 2
      ring_nf
    simp_rw [G, hy]
    rw [integral_complex_ofReal, ofReal_re]
  rw [key]
  exact (reCLM.analyticAt _).comp (hG.restrictScalars.comp (emb.analyticAt x₀))

/-- **Heat kernel smoothings are real analytic.** For a continuous compactly supported map `h`
from `EuclideanSpace ℝ ι` to a finite-dimensional real normed space and any `t`, the convolution
`heatKernel t ⋆ h` is real analytic on the whole space. -/
theorem analyticOnNhd_heatKernel_convolution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {h : EuclideanSpace ℝ ι → F} (hc : Continuous h)
    (hs : HasCompactSupport h) (t : ℝ) :
    AnalyticOnNhd ℝ (heatKernel t ⋆ h) univ := by
  intro x₀ _
  let L := (Module.finBasis ℝ F).equivFunL
  have hL (i) (x) : L ((heatKernel t ⋆ h) x) i = (heatKernel t ⋆ fun y ↦ L (h y) i) x := by
    let P : F →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (L : F →L[ℝ] _)
    have hint := hs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      ((contDiff_heatKernel t (k := 0)).continuous.locallyIntegrable (μ := volume)) hc x
    rw [convolution_def, convolution_def]
    simpa [P] using (P.integral_comp_comm hint).symm
  have hfun : heatKernel t ⋆ h =
      (L.symm : (_ → ℝ) →L[ℝ] F) ∘ fun x i ↦ (heatKernel t ⋆ fun y ↦ L (h y) i) x := by
    funext x
    simp [← hL]
  rw [hfun]
  exact (ContinuousLinearMap.analyticAt _ _).comp (AnalyticAt.pi fun i ↦
    analyticAt_heatKernel_convolution_of_real (h := fun y ↦ L (h y) i) (by fun_prop)
      (hs.comp_left (g := fun v ↦ L v i) (by simp)) t x₀)

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport

/-!
# Gaussian transforms in several variables

For a continuous compactly supported `g : EuclideanSpace ℝ ι → ℂ` and `c : ℂ`, the Gaussian
transform `z ↦ ∫ y, g y * exp (-c ∑ⱼ (z j - y j)²)` extends to a complex differentiable function
on all of `ι → ℂ`. The proof differentiates under the integral sign over the compact support of
`g`, with Tau Ceti's `hasFDerivAt_integral_of_compact_support`.

This is the several-variable form of Tau Ceti's
`TauCeti.differentiable_intervalIntegral_mul_cexp_neg_mul_sub_sq`
(`TauCeti/Analysis/Complex/GaussianTransform.lean`).

## Main declarations

* `TauCeti.differentiable_integral_mul_cexp_neg_mul_sum_sub_sq`: Gaussian transforms of
  continuous compactly supported functions on `EuclideanSpace ℝ ι` are entire on `ι → ℂ`.
-/

public section

namespace TauCeti

open MeasureTheory Complex Set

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

end TauCeti

end

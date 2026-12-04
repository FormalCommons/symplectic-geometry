/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Weak conjugate Wirtinger derivatives in several variables: the `C¹` case

For a complex-valued function `v` on a finite-dimensional complex normed space with an additive
Haar measure, integration by parts moves the conjugate Wirtinger derivative from a compactly
supported `C¹` test function `θ` onto `v`, as long as `v` is `C¹` near the support of `θ`.
On the coordinate space `ι → ℂ`, this gives the case of Weyl's lemma for `∂̄` in which the
function is already `C¹`: a function `C¹` on an open set `U` whose conjugate Wirtinger
derivatives along the coordinate directions vanish in the sense of distributions on `U` is
complex differentiable on `U`.

The test functions are smooth, complex-valued and compactly supported in `U`, and the equation
is tested in each coordinate direction `Pi.single j 1` separately; this is the form of the
hypothesis of Weyl's lemma for a locally integrable function.

## Main results

* `TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`: integration by parts,
  `∫ v * ∂̄θ(e) = -∫ θ * ∂̄v(e)`.
* `TauCeti.differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero`: a `C¹` function on an
  open subset of `ι → ℂ` that satisfies `∂̄v = 0` in the sense of distributions is complex
  differentiable there.

The second result is the several-variable form of Tau Ceti's
`TauCeti.hasWeakConjWirtingerDerivOn_zero_iff_of_contDiffOn`
(`TauCeti/Analysis/Complex/Wirtinger/Weak.lean`), and its proof follows the same steps: the weak
and the classical derivative agree almost everywhere by the fundamental lemma of the calculus of
variations, hence everywhere on `U` by continuity, and the vanishing of the classical
derivatives characterizes complex differentiability. The integration by parts is
`TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport` in the two real
directions `e` and `I • e`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.
-/

public section

open Complex MeasureTheory
open scoped ContDiff

namespace TauCeti

/-- **Integration by parts for the conjugate Wirtinger derivative.** Against a compactly supported
`C¹` function `θ` on a finite-dimensional complex normed space with an additive Haar measure,
the conjugate Wirtinger derivative in a direction `e` moves onto a function `v` that is `C¹` at
every point of the support of `θ`, with a change of sign:
`∫ v * ∂̄θ(e) = -∫ θ * ∂̄v(e)`. Nothing is assumed about `v` away from the support of `θ`. -/
theorem integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {v θ : E → ℂ}
    (hv : ∀ x ∈ tsupport θ, ContDiffAt ℝ 1 v x) (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ) (e : E) :
    ∫ z, v z * conjWirtingerDeriv θ z e ∂μ = -∫ z, θ z * conjWirtingerDeriv v z e ∂μ := by
  -- A globally `C¹` function `F` agreeing with `v` near the support of `θ`.
  obtain ⟨F, hF, -, hFv⟩ := hθc.isCompact.exists_contDiff_eventuallyEq 1 hv
  have h₁ : ∀ z, v z * conjWirtingerDeriv θ z e = F z * conjWirtingerDeriv θ z e := fun z ↦ by
    by_cases hz : z ∈ tsupport θ
    · rw [(hFv z hz).eq_of_nhds]
    · simp [conjWirtingerDeriv_of_notMem_tsupport hz]
  have h₂ : ∀ z, θ z * conjWirtingerDeriv v z e = θ z * conjWirtingerDeriv F z e := fun z ↦ by
    by_cases hz : z ∈ tsupport θ
    · rw [(hFv z hz).symm.conjWirtingerDeriv_eq]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hL : (fun z ↦ F z * conjWirtingerDeriv θ z e) = fun z ↦
      (2 : ℂ)⁻¹ * (F z * fderiv ℝ θ z e + I * (F z * fderiv ℝ θ z (I • e))) := by
    ext z; rw [conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  have hR : (fun z ↦ θ z * conjWirtingerDeriv F z e) = fun z ↦
      (2 : ℂ)⁻¹ * (θ z * fderiv ℝ F z e + I * (θ z * fderiv ℝ F z (I • e))) := by
    ext z; rw [conjWirtingerDeriv_apply, smul_eq_mul, smul_eq_mul]; ring
  simp only [h₁, h₂, hL, hR]
  have hdF (w : E) : Continuous fun z ↦ fderiv ℝ F z w :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdθ (w : E) : Continuous fun z ↦ fderiv ℝ θ z w :=
    (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi₁ (w : E) : Integrable (fun z ↦ F z * fderiv ℝ θ z w) μ :=
    (hF.continuous.mul (hdθ w)).integrable_of_hasCompactSupport
      (hθc.fderiv_apply (𝕜 := ℝ) w).mul_left
  have hi₂ (w : E) : Integrable (fun z ↦ θ z * fderiv ℝ F z w) μ :=
    (hθ.continuous.mul (hdF w)).integrable_of_hasCompactSupport hθc.mul_right
  have hibp (w : E) : ∫ z, F z * fderiv ℝ θ z w ∂μ = -∫ z, θ z * fderiv ℝ F z w ∂μ := by
    have h := integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport (μ := μ)
      (ContinuousLinearMap.mul ℝ ℂ) (fun x _ ↦ hF.contDiffAt) hθ hθc w
    simpa [mul_comm (fderiv ℝ F _ w)] using h
  rw [integral_const_mul, integral_const_mul, integral_add (hi₁ e) ((hi₁ (I • e)).const_mul I),
    integral_add (hi₂ e) ((hi₂ (I • e)).const_mul I), integral_const_mul, integral_const_mul,
    hibp, hibp]
  ring

/-- **The `C¹` case of Weyl's lemma for `∂̄` in several variables.** Let `U` be an open subset of
`ι → ℂ` with an additive Haar measure, and `v` a function that is `C¹` on `U` and satisfies
`∫ v * ∂̄θ(Pi.single j 1) = 0` for every coordinate `j` and every smooth complex-valued `θ` with
compact support in `U`. Then `v` is complex differentiable on `U`. -/
theorem differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {U : Set (ι → ℂ)}
    (hU : IsOpen U) {v : (ι → ℂ) → ℂ} (hv : ContDiffOn ℝ 1 v U)
    (h : ∀ j (θ : (ι → ℂ) → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, v z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0) :
    DifferentiableOn ℂ v U := by
  have hvU (z : ι → ℂ) (hz : z ∈ U) : ContDiffAt ℝ 1 v z := hv.contDiffAt (hU.mem_nhds hz)
  intro z hz
  refine (((differentiableAt_iff_forall_conjWirtingerDeriv_apply_single_eq_zero
    ((hvU z hz).differentiableAt one_ne_zero)).2 fun j ↦ ?_).differentiableWithinAt)
  -- The classical derivative `g` along the `j`-th coordinate is continuous on `U` and vanishes
  -- in the sense of distributions, hence almost everywhere on `U`, hence on `U`.
  set g : (ι → ℂ) → ℂ := fun z ↦ conjWirtingerDeriv v z (Pi.single j 1) with hg_def
  have hD := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hg : ContinuousOn g U := by
    simp only [hg_def, conjWirtingerDeriv_apply, smul_eq_mul]
    exact continuousOn_const.mul ((hD.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hD.clm_apply continuousOn_const)))
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    (hg.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU ↦ by
      have hθ : ContDiff ℝ ∞ (fun z ↦ (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
      have hθU : tsupport (fun z ↦ (φ z : ℂ)) ⊆ U := by
        simpa [tsupport, Function.support] using hφU
      have hibp := integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (μ := μ)
        (fun x hx ↦ hvU x (hθU hx)) (hθ.of_le (by simp))
        (hφc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero) (Pi.single j 1)
      rw [h j _ hθ (hφc.comp_left ofReal_zero) hθU, zero_eq_neg] at hibp
      simpa [hg_def, Complex.real_smul] using hibp
  exact Measure.eqOn_open_of_ae_eq (μ := μ) ((ae_restrict_iff' hU.measurableSet).2 hae) hU hg
    continuousOn_const hz

end TauCeti

end

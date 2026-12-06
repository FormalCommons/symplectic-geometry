/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration by parts for the conjugate Wirtinger derivative

For a complex-valued function `v` on a finite-dimensional complex normed space with an additive
Haar measure, integration by parts moves the conjugate Wirtinger derivative from a compactly
supported `C¹` test function `θ` onto `v`, as long as `v` is `C¹` near the support of `θ`.
Conjugating gives the same rule for the Wirtinger derivative paired with the conjugate of a
function.

## Main results

* `TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`: integration by parts,
  `∫ v * ∂̄θ(e) = -∫ θ * ∂̄v(e)`.
* `TauCeti.integral_wirtingerDeriv_apply_mul_conj_eq_neg`: the conjugate statement for `∂`,
  `∫ ∂ₑg * conj w = -∫ g * conj (∂̄ₑw)` for `C¹` functions `g`, `w`, one of them compactly
  supported, through Tau Ceti's `TauCeti.conjWirtingerDeriv_conj_comp_apply`.
* `TauCeti.setIntegral_mul_conjWirtingerDeriv_eq_neg_iff`: for `θ` supported in `D`, the equation
  `∫_D g ∂̄θ(e) = -∫_D h θ` holds if and only if it holds with integrals over the whole space.

The proof of the first applies Tau Ceti's
`TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport`
(`TauCeti/Analysis/Calculus/LineDeriv/IntegrationByParts.lean`) in the two real directions `e`
and `I • e`. The first step, which replaces `v` by a globally `C¹` function agreeing with it near
the support of `θ`, adapts the proof of that same lemma.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990.
-/

public section

open Complex ComplexConjugate MeasureTheory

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

/-- **Integration by parts for the Wirtinger derivative against a conjugate.** For `C¹`
functions `g` and `w`, one of them compactly supported, `∫ ∂ₑg * conj w = -∫ g * conj (∂̄ₑw)`. -/
theorem integral_wirtingerDeriv_apply_mul_conj_eq_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {g w : E → ℂ} (hg : ContDiff ℝ 1 g) (hw : ContDiff ℝ 1 w)
    (h : HasCompactSupport g ∨ HasCompactSupport w) (e : E) :
    ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ =
      -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
  have hcg : ContDiff ℝ 1 (fun y ↦ conj (g y)) := conjCLE.contDiff.comp hg
  have key : ∫ z, w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e ∂μ =
      -∫ z, conj (g z) * conjWirtingerDeriv w z e ∂μ := by
    rcases h with hgc | hwc
    · exact integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hw.contDiffAt) hcg (hgc.comp_left (map_zero _)) e
    · rw [integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul
        (fun x _ ↦ hcg.contDiffAt) hw hwc e, neg_neg]
  calc ∫ z, wirtingerDeriv g z e * conj (w z) ∂μ
      = ∫ z, conj (w z * conjWirtingerDeriv (fun y ↦ conj (g y)) z e) ∂μ := by
        congr 1; ext z; simp [conjWirtingerDeriv_conj_comp_apply, mul_comm]
    _ = -∫ z, g z * conj (conjWirtingerDeriv w z e) ∂μ := by
        rw [integral_conj, key, map_neg, ← integral_conj]; simp

/-- For a test function `θ` supported in `D`, the equation `∫_D g ∂̄θ(e) = -∫_D h θ` holds if and
only if the same equation with both integrals over the whole space does, since both integrands
vanish off the support of `θ`. -/
theorem setIntegral_mul_conjWirtingerDeriv_eq_neg_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [MeasurableSpace E] {μ : Measure E} {D : Set E} {g h θ : E → ℂ}
    (hD : tsupport θ ⊆ D) (e : E) :
    (∫ z in D, g z * conjWirtingerDeriv θ z e ∂μ = -∫ z in D, h z * θ z ∂μ) ↔
      ∫ z, g z * conjWirtingerDeriv θ z e ∂μ = -∫ z, h z * θ z ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hz (hD h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hD h), mul_zero]]

end TauCeti

end

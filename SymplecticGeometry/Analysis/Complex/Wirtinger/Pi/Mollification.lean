/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Analysis.Convolution
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.TestFunction.Translation

/-!
# Mollifying the weak `∂̄`-equation in several variables

Let `u : E → ℂ` be locally integrable on a complex normed space `E`, for a left invariant
measure `μ`, and satisfy `∂̄ u = 0` weakly in a direction `v` on a set `V`: for each smooth
compactly supported `θ` with support in `V`, `∫ z, u z * ∂̄θ(z) v ∂μ = 0`, where
`∂̄θ(z) v = conjWirtingerDeriv θ z v`. Convolving `u` with a smooth compactly supported real kernel
`ρ` then gives a function whose conjugate Wirtinger derivative in the direction `v` vanishes, in the
classical sense, at every point `x` such that `x - tsupport ρ ⊆ V`. On `ι → ℂ`, when this holds in
every coordinate direction, the convolution is complex differentiable at such points.

The proof differentiates under the convolution (Tau Ceti's
`HasCompactSupport.fderiv_convolution_right_apply`) and tests the weak equation against the
reflected translate `z ↦ ρ (x - z)` of the kernel (Tau Ceti's
`TauCeti.reflectTranslateTestFunction`, composed with the inclusion `ℝ → ℂ`). It adapts Tau Ceti's
one-variable `TauCeti.conjWirtingerDeriv_convolution_right_of_integral_eq`
(`TauCeti/Analysis/Complex/Wirtinger/Mollification.lean`) to a complex normed space `E`, with
complex test functions in place of real ones.

## Main results

* `TauCeti.conjWirtingerDeriv_convolution_right_eq_zero_of_integral_eq_zero`: the convolution of
  a weak solution of `∂̄ u = 0` in the direction `v` with a smooth compactly supported real kernel
  has vanishing conjugate Wirtinger derivative in the direction `v` wherever the reflected kernel
  fits in `V`.
* `TauCeti.differentiableOn_convolution_right_of_integral_eq_zero`: on `ι → ℂ`, if the weak
  equation holds in every coordinate direction, the convolution is complex differentiable on every
  set of points at which the reflected kernel fits in `V`.

## References

* L. C. Evans, *Partial Differential Equations*, second edition, §5.3.1.
* L. Hörmander, *An introduction to complex analysis in several variables*, Chapter II.
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap Complex
open scoped ContDiff Convolution

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [SFinite μ] [μ.IsAddLeftInvariant] {V : Set E} {u : E → ℂ}

/-- Let `μ` be a left invariant measure on a complex normed space `E`, and `u` locally integrable
for `μ` with `∫ z, u z * conjWirtingerDeriv θ z v ∂μ = 0` for every smooth compactly supported `θ`
with `tsupport θ ⊆ V`. If `ρ` is a smooth compactly supported real kernel and `x - y ∈ V` for every
`y ∈ tsupport ρ`, then the convolution `u ⋆ ρ` has vanishing conjugate Wirtinger derivative at `x`
in the direction `v`. -/
theorem conjWirtingerDeriv_convolution_right_eq_zero_of_integral_eq_zero
    (hu : LocallyIntegrable u μ) {v : E}
    (h : ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ V →
      ∫ z, u z * conjWirtingerDeriv θ z v ∂μ = 0)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {x : E}
    (hx : ∀ y ∈ tsupport ρ, x - y ∈ V) :
    conjWirtingerDeriv (u ⋆[(lsmul ℝ ℝ).flip, μ] ρ) x v = 0 := by
  -- the reflected translate `z ↦ ρ (x - z)` of the kernel, made complex-valued
  let φ := reflectTranslateTestFunction (Omega := ⊤) ρ x hρ hρc fun _ _ ↦ trivial
  have hφd (z : E) : fderiv ℝ φ z = -fderiv ℝ ρ (x - z) :=
    fderiv_reflectTranslateTestFunction ..
  set θ : E → ℂ := ofRealCLM ∘ φ
  have hθ : ContDiff ℝ ∞ θ := ofRealCLM.contDiff.comp φ.contDiff
  have hθc : HasCompactSupport θ := φ.hasCompactSupport.comp_left ofReal_zero
  have hθV : tsupport θ ⊆ V := fun z hz ↦ by
    have hz' := tsupport_comp_subset ofReal_zero _ hz
    rw [show ⇑φ = fun t ↦ ρ (x - t) from coe_reflectTranslateTestFunction ..] at hz'
    simpa using hx _ (tsupport_comp_subset_preimage ρ (Homeomorph.subLeft x).continuous hz')
  have hθd (z w : E) : fderiv ℝ θ z w = -(fderiv ℝ ρ (x - z) w : ℂ) := by
    rw [ofRealCLM.fderiv_comp_left (φ.contDiff.differentiable (by simp) z), comp_apply,
      ofRealCLM_apply, hφd, neg_apply, ofReal_neg]
  -- the derivative of the convolution
  have hD (w : E) : fderiv ℝ (u ⋆[(lsmul ℝ ℝ).flip, μ] ρ) x w =
      ∫ z, (fderiv ℝ ρ (x - z) w : ℂ) * u z ∂μ := by
    rw [hρc.fderiv_convolution_right_apply _ hu (hρ.of_le (by simp))]
    simp [convolution_def, Complex.real_smul]
  have hint (w : E) : Integrable (fun z ↦ (fderiv ℝ ρ (x - z) w : ℂ) * u z) μ := by
    have := (hρc.fderiv_apply (𝕜 := ℝ) w).convolutionExists_right (lsmul ℝ ℝ).flip hu
      ((hρ.continuous_fderiv (by simp)).clm_apply continuous_const) x
    simpa [ConvolutionExistsAt, Complex.real_smul] using this
  have hweak := h θ hθ hθc hθV
  simp only [conjWirtingerDeriv_apply, hθd, smul_eq_mul] at hweak
  rw [conjWirtingerDeriv_apply, hD, hD, smul_eq_mul, smul_eq_mul, ← integral_const_mul,
    ← integral_add (hint _)
    ((hint _).const_mul _), ← integral_const_mul, ← neg_eq_zero, ← integral_neg, ← hweak]
  congr 1 with z
  ring

end General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℂ)} [SFinite μ]
  [μ.IsAddLeftInvariant] {V : Set (ι → ℂ)} {u : (ι → ℂ) → ℂ}

/-- Let `μ` be a left invariant measure on `ι → ℂ`, and `u` locally integrable for `μ` with
`∫ z, u z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0` for every `j` and every smooth compactly
supported `θ` with `tsupport θ ⊆ V`. If `ρ` is a smooth compactly supported real kernel, then the
convolution `u ⋆ ρ` is complex differentiable on every set `S` of points `x` with
`x - y ∈ V` for every `y ∈ tsupport ρ`. -/
theorem differentiableOn_convolution_right_of_integral_eq_zero (hu : LocallyIntegrable u μ)
    (h : ∀ θ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ V →
      ∀ j, ∫ z, u z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0)
    {ρ : (ι → ℂ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {S : Set (ι → ℂ)}
    (hSV : ∀ x ∈ S, ∀ y ∈ tsupport ρ, x - y ∈ V) :
    DifferentiableOn ℂ (u ⋆[(lsmul ℝ ℝ).flip, μ] ρ) S := fun x hx ↦
  ((differentiableAt_iff_forall_conjWirtingerDeriv_apply_single_eq_zero
    (hρc.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hu (hρ.of_le (by simp))
      x).differentiableAt).2 fun j ↦
        conjWirtingerDeriv_convolution_right_eq_zero_of_integral_eq_zero hu
          (fun θ hθ hθc hθV ↦ h θ hθ hθc hθV j) hρ hρc (hSV x hx)).differentiableWithinAt

end TauCeti

end

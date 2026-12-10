/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Differentiating parametric interval integrals

Let `A B : ℝ × ℝ → F`, with `A` of class `C¹` on an open set `U` that contains the segment
`{s₀} × [a, b]`, and suppose that the partial derivative of `A` in the first variable is the
partial derivative of `B` in the second one along that segment. Then
`s ↦ ∫ t in a..b, A (s, t)` has derivative `B (s₀, b) - B (s₀, a)` at `s₀`: differentiate under
the integral sign (Tau Ceti's `TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`), and integrate
`∂_t B` by the fundamental theorem of calculus.

In terms of forms: if `B ds + A dt` is a closed one-form on `ℝ × ℝ`, that is `∂_t B = ∂_s A`,
its integral `∫ t in a..b, A (s, t)` along the segment from `(s, a)` to `(s, b)` has derivative
`B (s, b) - B (s, a)` in `s`.

For an iterated integral `s ↦ ∫ t in a..b, ∫ θ in c..d, G (s, t, θ)` of a `C¹` function `G`,
differentiating twice under the integral sign (Tau Ceti's
`TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt`) gives the iterated integral of `∂_s G`.

## Main results

* `intervalIntegral.hasDerivAt_integral_integral_of_contDiff`: differentiation under an iterated
  integral `s ↦ ∫ t in a..b, ∫ θ in c..d, G (s, t, θ)` of a `C¹` function.
* `intervalIntegral.hasDerivAt_integral_of_hasDerivAt_snd`: the derivative of
  `s ↦ ∫ t in a..b, A (s, t)` at `s₀` is `B (s₀, b) - B (s₀, a)` when `∂_s A = ∂_t B` on
  `{s₀} × [a, b]`.
-/

public section

open scoped Interval

namespace intervalIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Differentiation under an iterated integral.** For `G : ℝ × ℝ × ℝ → F` of class `C¹`, the
iterated integral `s ↦ ∫ t in a..b, ∫ θ in c..d, G (s, t, θ)` has derivative at `s₀` the iterated
integral of the partial derivative of `G` in its first variable. -/
theorem hasDerivAt_integral_integral_of_contDiff {G : ℝ × ℝ × ℝ → F}
    (hG : ContDiff ℝ 1 G) (a b c d s₀ : ℝ) :
    HasDerivAt (fun s ↦ ∫ t in a..b, ∫ θ in c..d, G (s, t, θ))
      (∫ t in a..b, ∫ θ in c..d, fderiv ℝ G (s₀, t, θ) (1, 0, 0)) s₀ := by
  have hGd := hG.differentiable one_ne_zero
  -- the derivative at `s₀` of the slice `s ↦ G (s, t, θ)`
  have hd (t θ : ℝ) :
      HasDerivAt (fun s ↦ G (s, t, θ)) (fderiv ℝ G (s₀, t, θ) (1, 0, 0)) s₀ := by
    simpa [Prod.mk_zero_zero] using hasDerivAt_parameterCurve (hGd (s₀, t, θ))
  have hin (t : ℝ) : HasDerivAt (fun s ↦ ∫ θ in c..d, G (s, t, θ))
      (∫ θ in c..d, fderiv ℝ G (s₀, t, θ) (1, 0, 0)) s₀ :=
    TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt (G := fun q ↦ G (q.1, t, q.2))
      (fun _ _ ↦ (hG.comp (by fun_prop)).contDiffAt) fun θ _ ↦ hd t θ
  have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ∫ θ in c..d, G (p.1, p.2, θ)) :=
    contDiffOn_univ.mp <| ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
      (f := fun (p : ℝ × ℝ) θ ↦ G (p.1, p.2, θ)) isOpen_univ (hG.comp (by fun_prop)).contDiffOn
  exact TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt
    (G := fun p ↦ ∫ θ in c..d, G (p.1, p.2, θ)) (fun _ _ ↦ hcd.contDiffAt) fun t _ ↦ hin t

variable [CompleteSpace F]

/-- Let `A : ℝ × ℝ → F` be of class `C¹` on an open set `U` that contains `{s₀} × [a, b]`, and
let `B : ℝ × ℝ → F` be such that for each `t` in `[a, b]` the curve `τ ↦ B (s₀, τ)` has at `t`
the derivative `∂_s A (s₀, t)`. Then `s ↦ ∫ t in a..b, A (s, t)` has derivative
`B (s₀, b) - B (s₀, a)` at `s₀`. -/
theorem hasDerivAt_integral_of_hasDerivAt_snd {A B : ℝ × ℝ → F} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U) {s₀ a b : ℝ} (hsub : {s₀} ×ˢ [[a, b]] ⊆ U)
    (hB : ∀ t ∈ [[a, b]], HasDerivAt (fun τ ↦ B (s₀, τ)) (fderiv ℝ A (s₀, t) (1, 0)) t) :
    HasDerivAt (fun s ↦ ∫ t in a..b, A (s, t)) (B (s₀, b) - B (s₀, a)) s₀ := by
  obtain ⟨hi, h⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hA hsub
  rwa [integral_eq_sub_of_hasDerivAt hB hi] at h

end intervalIntegral

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Sobolev.Strip.SliceAverage
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# The derivative of the slice average in `s`

For a `C¹` map `ξ : ℝ × ℝ → E`, the slice average `s ↦ ∫₀¹ ξ (s, t) dt` of Tau Ceti
(`TauCeti.StripSobolev.sliceAverage`) is differentiable, and its derivative is the slice average
of `∂s ξ = fderiv ℝ ξ · (1, 0)`: averaging over the slices commutes with `∂s`. This is
differentiation under the integral sign, Tau Ceti's
`TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn`.

## Main results

* `TauCeti.StripSobolev.hasDerivAt_sliceAverage`: the derivative of `s ↦ sliceAverage ξ (s, t)`
  at `s` is `sliceAverage (fun z ↦ fderiv ℝ ξ z (1, 0)) (s, t)`.
* `TauCeti.StripSobolev.deriv_sliceAverage`: the same, stated with `deriv`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Chapter 10, on the Fourier decomposition of operators on
  cylindrical ends.
-/

public section

namespace TauCeti.StripSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ξ : ℝ × ℝ → E}

/-- For a `C¹` map `ξ : ℝ × ℝ → E`, the slice average `s ↦ ∫₀¹ ξ (s, t) dt` has derivative the
slice average of `∂s ξ = fderiv ℝ ξ · (1, 0)`, at every `s`. -/
theorem hasDerivAt_sliceAverage (hξ : ContDiff ℝ 1 ξ) (s t : ℝ) :
    HasDerivAt (fun s ↦ sliceAverage ξ (s, t))
      (sliceAverage (fun z ↦ fderiv ℝ ξ z (1, 0)) (s, t)) s := by
  simp only [sliceAverage_apply]
  exact (hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hξ.contDiffOn
    (Set.subset_univ _)).2

/-- For a `C¹` map `ξ : ℝ × ℝ → E`, the derivative of the slice average `s ↦ ∫₀¹ ξ (s, t) dt` is
the slice average of `∂s ξ = fderiv ℝ ξ · (1, 0)`. -/
theorem deriv_sliceAverage (hξ : ContDiff ℝ 1 ξ) (s t : ℝ) :
    deriv (fun s ↦ sliceAverage ξ (s, t)) s =
      sliceAverage (fun z ↦ fderiv ℝ ξ z (1, 0)) (s, t) :=
  (hasDerivAt_sliceAverage hξ s t).deriv

end TauCeti.StripSobolev

end

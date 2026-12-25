/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap
public import TauCeti.Topology.Instances.AddCircle.Coe
public import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Parseval's identity for continuous loops as an integral over a period

Tau Ceti's `TauCeti.CircleSobolev.ofContinuousMap T` sends a continuous loop on `AddCircle T` to
its sequence of Fourier coefficients in `CircleSobolev 0 F`, and `real_inner_ofContinuousMap`
writes the inner product of two such classes as a mean over the circle. This file writes that
mean as `T⁻¹` times an integral over `[0, T]`, and states the result for the loops
`AddCircle.liftCurry ζ hζ hper y`, the slices `ζ (y, ·)` of a map `ζ : Y × ℝ → F` of period `T`
in the second variable.

## Main results

* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_eq_intervalIntegral`: the inner product in
  `CircleSobolev 0 F` of two continuous loops of period `T` is `T⁻¹ * ∫ t in 0..T, Re ⟪f t, g t⟫`.
* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_liftCurry`,
  `TauCeti.CircleSobolev.norm_ofContinuousMap_liftCurry_sq`: the same for slices, and the squared
  norm of a slice.
* `TauCeti.CircleSobolev.hasDerivAt_real_inner_ofContinuousMap_liftCurry`: for a `C¹` map `ζ` on
  `ℝ × ℝ`, the inner product of a fixed continuous loop with the slice `ζ (s, ·)` is
  differentiable in `s`, with derivative its inner product with the slice of `∂ₛζ`. The proof
  differentiates under the integral over a period, by
  `intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv`.

The passage from the mean over the circle to an integral over a period follows Tau Ceti's
`TauCeti.CircleSobolev.integral_norm_sq_eq_mul_norm_ofContinuousMap_sq`.
-/

public section

open MeasureTheory

namespace TauCeti.CircleSobolev

variable (T : ℝ) [Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F]

/-- **Parseval's identity on a period.** The real inner product in `H⁰` of the Fourier
coefficient sequences of continuous loops `f`, `g` of period `T` is
`T⁻¹ * ∫ t in 0..T, Re ⟪f t, g t⟫`. -/
theorem real_inner_ofContinuousMap_eq_intervalIntegral (f g : C(AddCircle T, F)) :
    inner ℝ (ofContinuousMap T f) (ofContinuousMap T g) =
      T⁻¹ * ∫ t in 0..T, (inner ℂ (f t) (g t)).re := by
  have h := AddCircle.intervalIntegral_preimage T 0 fun x ↦ (inner ℂ (f x) (g x)).re
  rw [zero_add] at h
  rw [real_inner_ofContinuousMap, AddCircle.integral_haarAddCircle, smul_eq_mul, h]

variable {T} {Y : Type*} [TopologicalSpace Y] {ζ η : Y × ℝ → F}

/-- **Parseval's identity for slices.** For continuous maps `ζ`, `η` on `Y × ℝ` of period `T` in
the second variable, the real inner product in `H⁰` of their slices at `y` is
`T⁻¹ * ∫ t in 0..T, Re ⟪ζ (y, t), η (y, t)⟫`. -/
theorem real_inner_ofContinuousMap_liftCurry (hζ : Continuous ζ)
    (hζper : ∀ y t, ζ (y, t + T) = ζ (y, t)) (hη : Continuous η)
    (hηper : ∀ y t, η (y, t + T) = η (y, t)) (y : Y) :
    inner ℝ (ofContinuousMap T (AddCircle.liftCurry ζ hζ hζper y))
        (ofContinuousMap T (AddCircle.liftCurry η hη hηper y)) =
      T⁻¹ * ∫ t in 0..T, (inner ℂ (ζ (y, t)) (η (y, t))).re := by
  simp [real_inner_ofContinuousMap_eq_intervalIntegral]

/-- **Parseval's identity for a slice.** For a continuous map `ζ` on `Y × ℝ` of period `T` in the
second variable, the squared norm in `H⁰` of its slice at `y` is
`T⁻¹ * ∫ t in 0..T, ‖ζ (y, t)‖ ^ 2`. -/
theorem norm_ofContinuousMap_liftCurry_sq (hζ : Continuous ζ)
    (hper : ∀ y t, ζ (y, t + T) = ζ (y, t)) (y : Y) :
    ‖ofContinuousMap T (AddCircle.liftCurry ζ hζ hper y)‖ ^ 2 =
      T⁻¹ * ∫ t in 0..T, ‖ζ (y, t)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_ofContinuousMap_liftCurry]
  simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

/-- **Differentiating the slice pairing.** For a continuous loop `g` of period `T` and a `C¹` map
`ζ` on `ℝ × ℝ` of period `T` in the second variable, the real inner product in `H⁰` of `g` with the
slice `ζ (s, ·)` is differentiable in `s`, with derivative the inner product of `g` with the slice
of `∂ₛζ = fderiv ℝ ζ · (1, 0)`. -/
theorem hasDerivAt_real_inner_ofContinuousMap_liftCurry (g : C(AddCircle T, F)) {ζ : ℝ × ℝ → F}
    (hζ : ContDiff ℝ 1 ζ) (hper : ∀ s t, ζ (s, t + T) = ζ (s, t)) (s : ℝ) :
    HasDerivAt (fun s ↦ inner ℝ (ofContinuousMap T g)
        (ofContinuousMap T (AddCircle.liftCurry ζ hζ.continuous hper s)))
      (inner ℝ (ofContinuousMap T g) (ofContinuousMap T (AddCircle.liftCurry
        (fun z ↦ fderiv ℝ ζ z (1, 0)) ((hζ.continuous_fderiv one_ne_zero).clm_apply
          continuous_const) (fun s t ↦ by rw [fderiv_add_snd_of_periodic_snd hper]) s))) s := by
  simp only [real_inner_ofContinuousMap_eq_intervalIntegral, AddCircle.liftCurry_apply_coe]
  have hg : Continuous fun t : ℝ ↦ g t := g.continuous.comp (AddCircle.continuous_mk' T)
  refine HasDerivAt.const_mul _ (intervalIntegral.hasDerivAt_integral_of_continuousOn_deriv
    (f := fun s t ↦ (inner ℂ (g t) (ζ (s, t))).re)
    (f' := fun s t ↦ (inner ℂ (g t) (fderiv ℝ ζ (s, t) (1, 0))).re)
    Filter.univ_mem ?_ (fun t _ s _ ↦ ?_) ?_)
  · exact (Complex.continuous_re.comp ((hg.comp continuous_snd).inner hζ.continuous)).continuousOn
  · simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s (g t : F)).inner ℂ
        (hasDerivAt_slice_left ((hζ.differentiable one_ne_zero) (s, t))))
  · exact (Complex.continuous_re.comp ((hg.comp continuous_snd).inner
      ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const))).continuousOn

end TauCeti.CircleSobolev

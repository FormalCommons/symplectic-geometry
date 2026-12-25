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
# Parseval's identity and norm bounds for continuous loops

Tau Ceti's `TauCeti.CircleSobolev.ofContinuousMap T` sends a continuous loop on `AddCircle T` to
its sequence of Fourier coefficients in `CircleSobolev 0 F`, and `real_inner_ofContinuousMap`
writes the inner product of two such classes as a mean over the circle. This file writes that
mean as `T⁻¹` times an integral over `[0, T]`, and states the result for the loops
`AddCircle.liftCurry ζ hζ hper y`, the slices `ζ (y, ·)` of a map `ζ : Y × ℝ → F` of period `T`
in the second variable. It also compares the norms in `CircleSobolev 0` of loops through
pointwise bounds on their values: equal pointwise norms, a constant bound, and Minkowski's
inequality.

## Main results

* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_eq_intervalIntegral`: the inner product in
  `CircleSobolev 0 F` of two continuous loops of period `T` is `T⁻¹ * ∫ t in 0..T, Re ⟪f t, g t⟫`.
* `TauCeti.CircleSobolev.real_inner_ofContinuousMap_liftCurry`,
  `TauCeti.CircleSobolev.norm_ofContinuousMap_liftCurry_sq`: the same for slices, and the squared
  norm of a slice.
* `TauCeti.CircleSobolev.norm_ofContinuousMap_eq_of_forall_norm_eq`: two loops, possibly with
  values in different spaces, with the same pointwise norms have the same norm in `H⁰`.
* `TauCeti.CircleSobolev.norm_ofContinuousMap_le_of_forall_norm_le_const`: a loop bounded by `K`
  has norm at most `K` in `H⁰`.
* `TauCeti.CircleSobolev.norm_ofContinuousMap_le_mul_add`: Minkowski's inequality in the form
  `‖f‖ ≤ ε ‖g‖ + K` in `H⁰`, for continuous loops with `‖f x‖ ≤ ε ‖g x‖ + K` pointwise.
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

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']

/-- The norm in `H⁰` of a continuous loop depends only on its pointwise norms: loops `f`, `g`,
possibly with values in different spaces, with `‖f x‖ = ‖g x‖` for every `x` have Fourier
coefficient sequences of the same norm. -/
theorem norm_ofContinuousMap_eq_of_forall_norm_eq {f : C(AddCircle T, F)}
    {g : C(AddCircle T, F')} (h : ∀ x, ‖f x‖ = ‖g x‖) :
    ‖ofContinuousMap T f‖ = ‖ofContinuousMap T g‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_ofContinuousMap_sq,
    norm_ofContinuousMap_sq]
  simp only [h]

/-- A continuous loop bounded by `K` has norm at most `K` in `H⁰`, since Haar measure on the
circle is a probability measure. -/
theorem norm_ofContinuousMap_le_of_forall_norm_le_const {f : C(AddCircle T, F)} {K : ℝ}
    (h : ∀ x, ‖f x‖ ≤ K) : ‖ofContinuousMap T f‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero, norm_ofContinuousMap_sq]
  calc ∫ x, ‖f x‖ ^ 2 ∂AddCircle.haarAddCircle ≤ ∫ _, K ^ 2 ∂AddCircle.haarAddCircle :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) (integrable_const _)
          (ae_of_all _ fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
    _ = K ^ 2 := by simp

/-- **Minkowski's inequality for a pointwise affine bound.** If continuous loops `f`, `g` satisfy
`‖f x‖ ≤ ε * ‖g x‖ + K` for every `x`, with `0 ≤ ε` and `0 ≤ K`, then their Fourier coefficient
sequences satisfy `‖f‖ ≤ ε * ‖g‖ + K` in `H⁰`. -/
theorem norm_ofContinuousMap_le_mul_add {f : C(AddCircle T, F)} {g : C(AddCircle T, F')}
    {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K) (h : ∀ x, ‖f x‖ ≤ ε * ‖g x‖ + K) :
    ‖ofContinuousMap T f‖ ≤ ε * ‖ofContinuousMap T g‖ + K := by
  -- Pass to the complex-valued loops of the pointwise norms, where the bound splits as a sum.
  let nf : C(AddCircle T, ℂ) := ⟨fun x ↦ (‖f x‖ : ℂ), by fun_prop⟩
  let ng : C(AddCircle T, ℂ) := ⟨fun x ↦ (‖g x‖ : ℂ), by fun_prop⟩
  let w : C(AddCircle T, ℂ) := ⟨fun x ↦ ((max (‖f x‖ - ε * ‖g x‖) 0 : ℝ) : ℂ), by fun_prop⟩
  have hnf : ‖ofContinuousMap T f‖ = ‖ofContinuousMap T nf‖ :=
    norm_ofContinuousMap_eq_of_forall_norm_eq fun x ↦ by simp [nf]
  have hng : ‖ofContinuousMap T g‖ = ‖ofContinuousMap T ng‖ :=
    norm_ofContinuousMap_eq_of_forall_norm_eq fun x ↦ by simp [ng]
  have hw : ‖ofContinuousMap T w‖ ≤ K :=
    norm_ofContinuousMap_le_of_forall_norm_le_const fun x ↦ by
      simp only [w, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [h x]) hK
  have hsum : ‖ofContinuousMap T nf‖ ≤ 1 * ‖ofContinuousMap T ((ε : ℂ) • ng + w)‖ :=
    norm_ofContinuousMap_le_of_forall_norm_le T zero_le_one fun x ↦ by
      have h0 : 0 ≤ ε * ‖g x‖ + max (‖f x‖ - ε * ‖g x‖) 0 := by positivity
      have hx : ((ε : ℂ) • ng + w) x = ((ε * ‖g x‖ + max (‖f x‖ - ε * ‖g x‖) 0 : ℝ) : ℂ) := by
        simp [ng, w]
      rw [hx, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, one_mul]
      simp only [nf, ContinuousMap.coe_mk, Complex.norm_real, norm_norm]
      linarith [le_max_left (‖f x‖ - ε * ‖g x‖) 0]
  rw [hnf, hng]
  refine (hsum.trans_eq (one_mul _)).trans ?_
  rw [map_add, map_smul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hw)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]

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

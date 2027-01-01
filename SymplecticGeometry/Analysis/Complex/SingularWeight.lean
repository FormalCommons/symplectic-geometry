/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import SymplecticGeometry.Analysis.Complex.MeanValue
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Holomorphic functions square-integrable against `‖z - x‖ ^ (-2 (n + 1))`

Let `E` be a complex normed space of finite dimension `n`, with an additive Haar measure `μ`. If
`f` is holomorphic on `ball x r` and `‖f‖ ^ 2 / ‖z - x‖ ^ (2 * (n + 1))` has finite integral on
that ball, then `f x = 0` and `fderiv ℂ f x = 0`
(`DifferentiableOn.eq_zero_and_fderiv_eq_zero_of_setLIntegral_div_ne_top`).

## The argument

On `ball x s`, `0 < s < r`, the weight is at least `s ^ (-2 (n + 1))`, so the integral of
`‖f‖ ^ 2` over that ball is at most `s ^ (2 (n + 1))` times the weighted integral `I s` over it.
The ball has measure a constant times `s ^ (2 n)`, so the average of `‖f‖ ^ 2` over it is at most
a constant times `s ^ 2 * I s`. The `L²` sub-mean-value inequality and Cauchy estimate
(`DiffContOnCl.norm_sq_le_setAverage_ball`, `DiffContOnCl.norm_fderiv_sq_le_setAverage_ball`)
bound `‖f x‖ ^ 2` and `‖fderiv ℂ f x‖ ^ 2` by constant multiples of `I s`. As `s → 0`, `I s` tends
to the weighted measure of `{x}`, which is zero since `μ` has no atoms when `n ≥ 1`. In dimension
zero, the weight at the only point `x` is infinite, so the integral is finite only if `f x = 0`.

## References

* [L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990][Hormander1990], §5.2: the solution of the Levi problem there uses
  this vanishing step.
-/

public section

open MeasureTheory Metric Module Set Filter
open scoped ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- The step on one ball: the average of `‖f‖ ^ 2` over `ball x s` is at most
`s ^ 2 / μ.real (ball 0 1)` times the integral of `‖f‖ ^ 2 / ‖z - x‖ ^ (2 * (n + 1))` over it. -/
private theorem setAverage_norm_sq_le_of_setLIntegral_div [Nontrivial E] {f : E → F} {x : E}
    {s : ℝ} (hs : 0 < s) (hfc : ContinuousOn f (closedBall x s))
    (hI : ∫⁻ z in ball x s, ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (finrank ℂ E + 1)) ∂μ ≠ ∞) :
    ⨍ z in ball x s, ‖f z‖ ^ 2 ∂μ ≤ s ^ 2 / μ.real (ball (0 : E) 1) *
      (∫⁻ z in ball x s, ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (finrank ℂ E + 1)) ∂μ).toReal := by
  set n := finrank ℂ E
  set I := ∫⁻ z in ball x s, ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (n + 1)) ∂μ
  have hv : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  -- The unweighted integral is at most `s ^ (2 (n + 1))` times the weighted one.
  have hlint : ∫⁻ z in ball x s, ‖f z‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (s ^ (2 * (n + 1))) * I := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
    have hzs : ‖z - x‖ₑ ^ (2 * (n + 1)) ≤ ENNReal.ofReal (s ^ (2 * (n + 1))) := by
      rw [ENNReal.ofReal_pow hs.le, ← ofReal_norm]
      gcongr
      exact (mem_ball_iff_norm.1 hz).le
    have ht : ENNReal.ofReal (s ^ (2 * (n + 1))) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    calc ‖f z‖ₑ ^ 2 = ENNReal.ofReal (s ^ (2 * (n + 1))) *
          (‖f z‖ₑ ^ 2 / ENNReal.ofReal (s ^ (2 * (n + 1)))) :=
          (ENNReal.mul_div_cancel ht ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr
  have hint : ∫ z in ball x s, ‖f z‖ ^ 2 ∂μ ≤ s ^ (2 * (n + 1)) * I.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun z ↦ ‖f z‖ ^ 2)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (((hfc.mono ball_subset_closedBall).norm.pow 2).aestronglyMeasurable measurableSet_ball)]
    refine (ENNReal.toReal_mono (b := ENNReal.ofReal (s ^ (2 * (n + 1))) * I)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) ?_).trans_eq ?_
    · simpa [← ofReal_norm, ENNReal.ofReal_pow] using hlint
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hball : μ.real (ball x s) = s ^ (2 * n) * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball μ x hs.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_real_of_complex, ← measureReal_def]
  rw [setAverage_eq, smul_eq_mul, hball]
  calc (s ^ (2 * n) * μ.real (ball (0 : E) 1))⁻¹ * ∫ z in ball x s, ‖f z‖ ^ 2 ∂μ
      ≤ (s ^ (2 * n) * μ.real (ball (0 : E) 1))⁻¹ * (s ^ (2 * (n + 1)) * I.toReal) := by
        gcongr
    _ = s ^ 2 / μ.real (ball (0 : E) 1) * I.toReal := by
        field_simp
        ring

/-- **A holomorphic function square-integrable against `‖z - x‖ ^ (-2 (n + 1))` vanishes to
first order at `x`.** Let `E` be a complex normed space of finite dimension `n` with an additive
Haar measure `μ`, and let `f : E → F` be complex differentiable on `ball x r`, `0 < r`. If the
integral of `‖f z‖ ^ 2 / ‖z - x‖ ^ (2 * (n + 1))` over `ball x r` is finite, then `f x = 0` and
`fderiv ℂ f x = 0`. The values of `f` may lie in any complex Banach space. -/
theorem DifferentiableOn.eq_zero_and_fderiv_eq_zero_of_setLIntegral_div_ne_top {f : E → F}
    {x : E} {r : ℝ} (hf : DifferentiableOn ℂ f (ball x r)) (hr : 0 < r)
    (hI : ∫⁻ z in ball x r, ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (finrank ℂ E + 1)) ∂μ ≠ ∞) :
    f x = 0 ∧ fderiv ℂ f x = 0 := by
  set n := finrank ℂ E
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero, the weight is infinite at the only point `x`.
    refine ⟨?_, Subsingleton.elim _ _⟩
    have hconst : ∀ z : E, ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (n + 1)) =
        ‖f x‖ₑ ^ 2 / 0 := fun z ↦ by
      rw [Subsingleton.elim z x, sub_self, eNorm_zero, zero_pow (by positivity)]
    simp_rw [hconst, lintegral_const] at hI
    have hpos : μ.restrict (ball x r) univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]; exact (measure_ball_pos μ x hr).ne'
    have : ‖f x‖ₑ ^ 2 / 0 ≠ ∞ := fun h ↦ hI (by rw [h, ENNReal.top_mul hpos])
    simpa [ENNReal.div_zero, pow_eq_zero_iff] using this
  -- The weighted measure `ν`, and the weighted integrals `ν (ball x s) → ν {x} = 0`.
  set g : E → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ 2 / ‖z - x‖ₑ ^ (2 * (n + 1))
  set ν := μ.withDensity g
  have hν (s : ℝ) : ν (ball x s) = ∫⁻ z in ball x s, g z ∂μ :=
    withDensity_apply _ measurableSet_ball
  have hlim : Tendsto (fun s ↦ (ν (ball x s)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_measure_biInter_gt (μ := ν) (s := fun s ↦ ball x s) (a := (0 : ℝ))
      (fun _ _ ↦ measurableSet_ball.nullMeasurableSet)
      (fun _ _ _ hij ↦ ball_subset_ball hij) ⟨r, hr, by rw [hν]; exact hI⟩
    have hx : ν (⋂ s > (0 : ℝ), ball x s) = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_)
        (withDensity_absolutelyContinuous μ g (measure_singleton x))
      refine mem_singleton_iff.2 (dist_le_zero.1 (le_of_forall_gt fun ε hε ↦ ?_))
      exact mem_ball.1 (mem_iInter₂.1 hz ε hε)
    rw [hx] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  set v := μ.real (ball (0 : E) 1)
  have hv : 0 < v := Metric.measureReal_ball_pos μ 0 one_pos
  -- For `0 < s < r`, both quantities are bounded by a constant times `ν (ball x s)`.
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖f x‖ ^ 2 ≤ r ^ 2 / v * (ν (ball x s)).toReal ∧
      ‖fderiv ℂ f x‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ E / v * (ν (ball x s)).toReal := by
    filter_upwards [Ioo_mem_nhdsGT hr] with s ⟨hs, hsr⟩
    have hh : DiffContOnCl ℂ f (ball x s) := hf.diffContOnCl_ball (closedBall_subset_ball hsr)
    have hIs : ν (ball x s) ≠ ∞ :=
      ne_top_of_le_ne_top (by rw [hν]; exact hI) (measure_mono (ball_subset_ball hsr.le))
    have havg := setAverage_norm_sq_le_of_setLIntegral_div (μ := μ) hs
      (hh.continuousOn.mono (closure_ball x hs.ne').symm.subset) (by rwa [← hν])
    rw [← hν] at havg
    refine ⟨(hh.norm_sq_le_setAverage_ball (μ := μ) hs).trans (havg.trans (by gcongr)),
      (hh.norm_fderiv_sq_le_setAverage_ball (μ := μ) hs).trans ?_⟩
    calc 16 * 2 ^ finrank ℝ E * s⁻¹ ^ 2 * ⨍ z in ball x s, ‖f z‖ ^ 2 ∂μ
        ≤ 16 * 2 ^ finrank ℝ E * s⁻¹ ^ 2 * (s ^ 2 / v * (ν (ball x s)).toReal) := by gcongr
      _ = 16 * 2 ^ finrank ℝ E / v * (ν (ball x s)).toReal := by
          field_simp
  have hzero {a C : ℝ} (h : ∀ᶠ s in 𝓝[>] (0 : ℝ), a ≤ C * (ν (ball x s)).toReal) : a ≤ 0 := by
    simpa using ge_of_tendsto (hlim.const_mul C) h
  have h₁ := hzero (hbound.mono fun _ h ↦ h.1)
  have h₂ := hzero (hbound.mono fun _ h ↦ h.2)
  exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (by positivity))),
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₂ (by positivity)))⟩

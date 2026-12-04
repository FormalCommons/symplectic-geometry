/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import SymplecticGeometry.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cauchy estimates in `L²` on balls

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`h : V → F` be complex differentiable on the closed ball `closedBall c r`, with values in a complex
Banach space. This file bounds `h c` and `fderiv ℂ h c` by averages of `h` over `ball c r`. For
`V = ι → ℂ` with its sup norm, these balls are the polydiscs `∏ i, ball (c i) r`, and `μ` may be
Lebesgue measure `volume`.

## Main results

* `DifferentiableOn.eq_setAverage_ball`: the mean value property, `h c = ⨍ z in ball c r, h z ∂μ`.
* `DifferentiableOn.norm_le_setAverage_ball`, `DifferentiableOn.norm_sq_le_setAverage_ball`: the
  sub-mean-value inequalities for `‖h‖` and `‖h‖ ^ 2`.
* `DifferentiableOn.norm_fderiv_le_ball`: the Cauchy estimate in `L²`,
  `‖fderiv ℂ h c‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ`.

## The argument

Multiplication by a complex number of norm one preserves `μ` and the balls centred at `0`
(`MeasureTheory.Measure.measurePreserving_smul_of_norm_eq_one`). Averaging the integral of `h` over
`ball c r` over these rotations about `c`, and exchanging the two integrals, gives the integral
over the ball of the circle averages `θ ↦ h (c + exp (θ * I) • v)`, each of which is `h c` by the
mean value property in one variable (`DiffContOnCl.circleAverage`). This adapts, to Bochner
integrals, the rotation averaging of the lower integrals in
`MeasureTheory.setLIntegral_ball_zero_one_eq_setLIntegral_setLAverage_circleMap`, and avoids
the Cauchy formula on polydiscs. The bounds on `‖h c‖` follow, with Tau Ceti's Jensen inequality
`TauCeti.sq_setAverage_norm_le_setAverage_norm_sq` for the square. For the derivative, the bound
on `‖h y‖ ^ 2` at the points of `ball c (r / 2)`, through the average over
`ball y (r / 2) ⊆ ball c r`, feeds Tau Ceti's Cauchy estimate
`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, §2.2.
-/

public section

open Complex MeasureTheory Metric Module Set
open scoped Real

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {h : V → F} {c : V} {r : ℝ}

/-- The mean value property on a ball centred at `0`, in integrated form. -/
private theorem DifferentiableOn.setIntegral_ball_zero_eq {g : V → F}
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) :
    ∫ v in ball 0 r, g v ∂μ = μ.real (ball 0 r) • g 0 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  set G : V → ℝ → F := fun v θ ↦ g (circleMap 0 1 θ • v)
  have hmem : ∀ v ∈ closedBall (0 : V) r, ∀ θ, circleMap 0 1 θ • v ∈ closedBall (0 : V) r :=
    fun v hv θ ↦ by simpa [norm_smul] using hv
  -- The integrand is continuous on a compact set, hence integrable for the product measure.
  have hG : Integrable (Function.uncurry G) ((μ.restrict (ball 0 r)).prod ν) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry G) (closedBall 0 r ×ˢ Icc 0 (2 * π)) :=
      hg.continuousOn.comp (by unfold circleMap; fun_prop) fun p hp ↦ hmem _ hp.1 _
    exact (hc.integrableOn_compact ((isCompact_closedBall 0 r).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  -- Each rotation preserves the integral over the ball.
  have hrot (θ : ℝ) : ∫ v in ball 0 r, G v θ ∂μ = ∫ v in ball 0 r, g v ∂μ := by
    have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hz0 : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.1 (hz.symm ▸ one_ne_zero)
    have hpre : (circleMap 0 1 θ • · : V → V) ⁻¹' ball 0 r = ball 0 r := by
      ext v
      simp [norm_smul, hz]
    have := (Measure.measurePreserving_smul_of_norm_eq_one μ hz).setIntegral_preimage_emb
      (Homeomorph.smulOfNeZero _ hz0).measurableEmbedding g (ball 0 r)
    rwa [hpre] at this
  -- Each circle average is `g 0`.
  have hcirc : ∀ v ∈ ball (0 : V) r, ∫ θ, G v θ ∂ν = (2 * π) • g 0 := fun v hv ↦ by
    have hd : DiffContOnCl ℂ (fun t : ℂ ↦ g (t • v)) (ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl fun t ht ↦ ?_
      rw [abs_one, closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at ht
      have htv : t • v ∈ ball (0 : V) r := by
        rw [mem_ball_zero_iff] at hv ⊢
        rw [norm_smul]
        nlinarith [norm_nonneg v, norm_nonneg t]
      exact ((hg _ (ball_subset_closedBall htv)).differentiableAt
        (closedBall_mem_nhds_of_mem htv)).comp t
        (differentiableAt_id.smul_const v) |>.differentiableWithinAt
    have h := hd.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      zero_smul, inv_smul_eq_iff₀ Real.two_pi_pos.ne'] at h
    exact h
  have h2π : (2 * π) • ∫ v in ball 0 r, g v ∂μ = (2 * π) • (μ.real (ball 0 r) • g 0) :=
    calc (2 * π) • ∫ v in ball 0 r, g v ∂μ = ∫ θ, ∫ v in ball 0 r, G v θ ∂μ ∂ν := by
          simp [hrot, ν, Real.two_pi_pos.le]
      _ = ∫ v in ball 0 r, ∫ θ, G v θ ∂ν ∂μ := (integral_integral_swap hG).symm
      _ = ∫ _ in ball 0 r, (2 * π) • g 0 ∂μ := setIntegral_congr_fun measurableSet_ball hcirc
      _ = (2 * π) • (μ.real (ball 0 r) • g 0) := by rw [setIntegral_const, smul_comm]
  exact smul_right_injective F Real.two_pi_pos.ne' h2π

/-- **The mean value property of holomorphic functions on balls.** If `h` is complex
differentiable on `closedBall c r`, with `0 < r`, then `h c` is the average of `h` over
`ball c r` against an additive Haar measure. -/
theorem DifferentiableOn.eq_setAverage_ball (hh : DifferentiableOn ℂ h (closedBall c r))
    (hr : 0 < r) : h c = ⨍ z in ball c r, h z ∂μ := by
  have hpre : (c + ·) ⁻¹' ball c r = ball (0 : V) r := by
    ext v
    simp [dist_eq_norm]
  have hpre' : (c + ·) ⁻¹' closedBall c r = closedBall (0 : V) r := by
    ext v
    simp [dist_eq_norm]
  have hg : DifferentiableOn ℂ (fun v ↦ h (c + v)) (closedBall 0 r) :=
    hh.comp (differentiableOn_const c |>.add differentiableOn_id) hpre'.ge
  have hint := (measurePreserving_add_left μ c).setIntegral_preimage_emb
    (measurableEmbedding_addLeft c) h (ball c r)
  rw [hpre, hg.setIntegral_ball_zero_eq, add_zero] at hint
  have hball : μ.real (ball c r) = μ.real (ball 0 r) := by
    simp only [measureReal_def, Measure.addHaar_ball_center]
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hpos : μ.real (ball (0 : V) r) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne' measure_ball_lt_top.ne).ne'
  rw [setAverage_eq, ← hint, hball, inv_smul_smul₀ hpos]

/-- **The sub-mean-value inequality for `‖h‖`.** If `h` is complex differentiable on
`closedBall c r`, with `0 < r`, then `‖h c‖` is at most the average of `‖h‖` over `ball c r`. -/
theorem DifferentiableOn.norm_le_setAverage_ball (hh : DifferentiableOn ℂ h (closedBall c r))
    (hr : 0 < r) : ‖h c‖ ≤ ⨍ z in ball c r, ‖h z‖ ∂μ := by
  rw [hh.eq_setAverage_ball (μ := μ) hr, setAverage_eq, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), smul_eq_mul]
  gcongr
  exact norm_integral_le_integral_norm _

/-- **The sub-mean-value inequality for `‖h‖ ^ 2`.** If `h` is complex differentiable on
`closedBall c r`, with `0 < r`, then `‖h c‖ ^ 2` is at most the average of `‖h‖ ^ 2` over
`ball c r`. -/
theorem DifferentiableOn.norm_sq_le_setAverage_ball (hh : DifferentiableOn ℂ h (closedBall c r))
    (hr : 0 < r) : ‖h c‖ ^ 2 ≤ ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  calc ‖h c‖ ^ 2 ≤ (⨍ z in ball c r, ‖h z‖ ∂μ) ^ 2 := by
        gcongr
        exact hh.norm_le_setAverage_ball hr
    _ ≤ ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
        (((hh.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall c r)).mono_set
          ball_subset_closedBall)

/-- **The Cauchy estimate in `L²` on balls.** If `h` is complex differentiable on
`closedBall c r`, with `0 < r`, then `‖fderiv ℂ h c‖ ^ 2` is at most
`16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2` times the average of `‖h‖ ^ 2` over `ball c r`. For
`V = ι → ℂ`, the constant is `16 * 4 ^ Fintype.card ι`. -/
theorem DifferentiableOn.norm_fderiv_le_ball (hh : DifferentiableOn ℂ h (closedBall c r))
    (hr : 0 < r) :
    ‖fderiv ℂ h c‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  set A := ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ
  have hr2 : 0 < r / 2 := half_pos hr
  have hA : 0 ≤ A := average_nonneg fun _ ↦ sq_nonneg _
  -- At each point of `ball c (r / 2)`, `‖h‖ ^ 2` is at most `2 ^ finrank ℝ V * A`.
  have hbound : ∀ y ∈ ball c (r / 2), ‖h y‖ ≤ √(2 ^ finrank ℝ V * A) := fun y hy ↦ by
    have hsub : ball y (r / 2) ⊆ ball c r := ball_subset_ball' (by linarith [mem_ball.1 hy])
    have hcsub : closedBall y (r / 2) ⊆ closedBall c r :=
      closedBall_subset_closedBall' (by linarith [mem_ball.1 hy])
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖h y‖ ^ 2 ≤ ⨍ z in ball y (r / 2), ‖h z‖ ^ 2 ∂μ :=
          (hh.mono hcsub).norm_sq_le_setAverage_ball hr2
      _ ≤ (r / (r / 2)) ^ finrank ℝ V * A :=
          μ.setAverage_ball_le_div_pow_mul_setAverage_ball (fun _ ↦ sq_nonneg _) hr2 hsub
            (((hh.continuousOn.norm.pow 2).integrableOn_compact
              (isCompact_closedBall c r)).mono_set ball_subset_closedBall)
      _ = 2 ^ finrank ℝ V * A := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
  have hd : DifferentiableOn ℂ h (ball c (r / 2)) :=
    hh.mono ((ball_subset_ball (by linarith)).trans ball_subset_closedBall)
  have hf := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hd hr2 hbound
  calc ‖fderiv ℂ h c‖ ^ 2 ≤ (2 * √(2 ^ finrank ℝ V * A) / (r / 2)) ^ 2 := by gcongr
    _ = 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * A := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring

end

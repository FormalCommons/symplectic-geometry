/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import SymplecticGeometry.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The mean value property and Cauchy estimates in `L²` on balls

Let `V` be a finite-dimensional complex normed space with an additive Haar measure `μ`, and let
`h : V → F`, with values in a complex Banach space, be complex differentiable on `ball c r` and
continuous on its closure (`DiffContOnCl ℂ h (ball c r)`). This file bounds `h c` and
`fderiv ℂ h c` by averages of `h` over `ball c r`. For `V = ι → ℂ` with its sup norm, these balls
are the polydiscs `∏ i, ball (c i) r`, and `μ` may be Lebesgue measure `volume`.

## Main results

* `DiffContOnCl.eq_setAverage_ball`: the mean value property, `h c = ⨍ z in ball c r, h z ∂μ`.
* `DiffContOnCl.norm_le_setAverage_ball`, `DiffContOnCl.norm_sq_le_setAverage_ball`: the
  sub-mean-value inequalities for `‖h‖` and `‖h‖ ^ 2`.
* `DiffContOnCl.dist_setAverage_ball_le`: if `h - f` is small in `L¹` on `ball c r`, the average
  of `f` over `ball c r` is close to `h c`.
* `DiffContOnCl.norm_fderiv_sq_le_setAverage_ball`: the Cauchy estimate in `L²`,
  `‖fderiv ℂ h c‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ`.
* `DiffContOnCl.norm_sub_sq_le_setAverage_ball_of_norm_sub_affine_le`,
  `DiffContOnCl.norm_fderiv_sub_sq_le_setAverage_ball_of_norm_sub_affine_le`: if `F₀` is within
  `B * r ^ 2` of an affine map `z ↦ F₀ c + L (z - c)` on `ball c r`, then `h c - F₀ c` and
  `fderiv ℂ h c - L` are bounded by the average of `‖h - F₀‖ ^ 2` over `ball c r` and
  `B ^ 2 * r ^ 4`, through the two estimates above for the holomorphic `h` minus the affine map
  (`ContinuousOn.setAverage_norm_sub_affine_sq_ball_le`).

## The argument

Multiplication by a complex number of norm one preserves `μ` and the balls centred at `0`
(`MeasureTheory.Measure.measurePreserving_smul_restrict_ball_zero_of_norm_eq_one`). Averaging the
integral of `h` over `ball c r` over these rotations about `c`, and exchanging the two integrals,
gives the integral over the ball of the circle averages `θ ↦ h (c + exp (θ * I) • v)`, each of
which is `h c` by the mean value property in one variable (`DiffContOnCl.circleAverage`). This
adapts, to Bochner integrals, the rotation averaging of the lower integrals in
`MeasureTheory.setLIntegral_ball_zero_one_eq_setLIntegral_setLAverage_circleMap`, and avoids
the Cauchy formula on polydiscs. The bounds on `‖h c‖` follow, with Tau Ceti's Jensen inequality
`TauCeti.sq_setAverage_norm_le_setAverage_norm_sq` for the square. For the derivative, the bound
on `‖h y‖ ^ 2` at the points of `ball c (r / 2)`, through the average over
`ball y (r / 2) ⊆ ball c r`, feeds Tau Ceti's Cauchy estimate
`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`. The `L¹` bound
`DiffContOnCl.dist_setAverage_ball_le` adapts the private lemma
`dist_setAverage_ball_le_of_harmonicOnNhd` of Tau Ceti's
`TauCeti/Analysis/InnerProductSpace/Harmonic/Weyl.lean` from harmonic to holomorphic functions.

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
private theorem DiffContOnCl.setIntegral_ball_zero_eq {g : V → F}
    (hg : DiffContOnCl ℂ g (ball 0 r)) :
    ∫ v in ball 0 r, g v ∂μ = μ.real (ball 0 r) • g 0 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hgc : ContinuousOn g (closedBall 0 r) := hg.continuousOn_ball
  set ν : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  set G : V → ℝ → F := fun v θ ↦ g (circleMap 0 1 θ • v)
  have hmem : ∀ v ∈ closedBall (0 : V) r, ∀ θ, circleMap 0 1 θ • v ∈ closedBall (0 : V) r :=
    fun v hv θ ↦ by simpa [norm_smul] using hv
  -- The integrand is continuous on a compact set, hence integrable for the product measure.
  have hG : Integrable (Function.uncurry G) ((μ.restrict (ball 0 r)).prod ν) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry G) (closedBall 0 r ×ˢ Icc 0 (2 * π)) :=
      hgc.comp (by unfold circleMap; fun_prop) fun p hp ↦ hmem _ hp.1 _
    exact (hc.integrableOn_compact ((isCompact_closedBall 0 r).prod isCompact_Icc)).mono_set
      (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  -- Each rotation preserves the integral over the ball.
  have hrot (θ : ℝ) : ∫ v in ball 0 r, G v θ ∂μ = ∫ v in ball 0 r, g v ∂μ := by
    have hz : ‖circleMap 0 1 θ‖ = 1 := by simp
    have hz0 : circleMap 0 1 θ ≠ 0 := norm_ne_zero_iff.1 (hz.symm ▸ one_ne_zero)
    exact (Measure.measurePreserving_smul_restrict_ball_zero_of_norm_eq_one μ hz r).integral_comp
      (Homeomorph.smulOfNeZero _ hz0).measurableEmbedding g
  -- Each circle average is `g 0`.
  have hcirc : ∀ v ∈ ball (0 : V) r, ∫ θ, G v θ ∂ν = (2 * π) • g 0 := fun v hv ↦ by
    have hd : DiffContOnCl ℂ (fun t : ℂ ↦ g (t • v)) (ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl fun t ht ↦ ?_
      rw [abs_one, closure_ball 0 one_ne_zero, mem_closedBall_zero_iff] at ht
      have htv : t • v ∈ ball (0 : V) r := by
        rw [mem_ball_zero_iff] at hv ⊢
        rw [norm_smul]
        nlinarith [norm_nonneg v, norm_nonneg t]
      exact ((hg.differentiableAt isOpen_ball htv).comp t
        (differentiableAt_id.smul_const v)).differentiableWithinAt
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
differentiable on `ball c r` and continuous on its closure, with `0 < r`, then `h c` is the average
of `h` over `ball c r` against an additive Haar measure. -/
theorem DiffContOnCl.eq_setAverage_ball (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r) :
    h c = ⨍ z in ball c r, h z ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hg : DiffContOnCl ℂ (fun v ↦ h (v + c)) (ball 0 r) :=
    hh.comp (differentiable_id.add_const c).diffContOnCl fun v hv ↦ by
      simpa [dist_eq_norm] using hv
  rw [setAverage_eq, TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add,
    hg.setIntegral_ball_zero_eq, zero_add, Measure.addHaar_real_ball_center,
    inv_smul_smul₀ (Metric.measureReal_ball_pos μ 0 hr).ne']

/-- **The sub-mean-value inequality for `‖h‖`.** If `h` is complex differentiable on `ball c r`
and continuous on its closure, with `0 < r`, then `‖h c‖` is at most the average of `‖h‖` over
`ball c r`. -/
theorem DiffContOnCl.norm_le_setAverage_ball (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r) :
    ‖h c‖ ≤ ⨍ z in ball c r, ‖h z‖ ∂μ := by
  rw [hh.eq_setAverage_ball (μ := μ) hr, setAverage_eq, setAverage_eq, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg), smul_eq_mul]
  gcongr
  exact norm_integral_le_integral_norm _

/-- **`L¹` closeness gives closeness at the centre.** If `h` is complex differentiable on
`ball c r` and continuous on its closure, with `0 < r`, then for every `f` integrable on
`ball c r`, the average of `f` over `ball c r` differs from `h c` by at most
`μ(ball 0 r)⁻¹ * ∫ z in ball c r, ‖h z - f z‖`. -/
theorem DiffContOnCl.dist_setAverage_ball_le (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r)
    {f : V → F} (hf : IntegrableOn f (ball c r) μ) :
    dist (⨍ z in ball c r, f z ∂μ) (h c) ≤
      (μ.real (ball (0 : V) r))⁻¹ * ∫ z in ball c r, ‖h z - f z‖ ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hhi : IntegrableOn h (ball c r) μ :=
    (hh.continuousOn_ball.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  rw [hh.eq_setAverage_ball (μ := μ) hr, dist_eq_norm, ← average_sub hf hhi,
    setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 measureReal_nonneg),
    Measure.addHaar_real_ball_center]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all _ fun z ↦ by simp [norm_sub_rev]))

/-- **The sub-mean-value inequality for `‖h‖ ^ 2`.** If `h` is complex differentiable on
`ball c r` and continuous on its closure, with `0 < r`, then `‖h c‖ ^ 2` is at most the average of
`‖h‖ ^ 2` over `ball c r`. -/
theorem DiffContOnCl.norm_sq_le_setAverage_ball (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r) :
    ‖h c‖ ^ 2 ≤ ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  calc ‖h c‖ ^ 2 ≤ (⨍ z in ball c r, ‖h z‖ ∂μ) ^ 2 := by
        gcongr
        exact hh.norm_le_setAverage_ball hr
    _ ≤ ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq
        (((hh.continuousOn_ball.norm.pow 2).integrableOn_compact
          (isCompact_closedBall c r)).mono_set ball_subset_closedBall)

/-- **The Cauchy estimate in `L²` on balls.** If `h` is complex differentiable on `ball c r` and
continuous on its closure, with `0 < r`, then `‖fderiv ℂ h c‖ ^ 2` is at most
`16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2` times the average of `‖h‖ ^ 2` over `ball c r`. For
`V = ι → ℂ`, the constant is `16 * 4 ^ Fintype.card ι`. -/
theorem DiffContOnCl.norm_fderiv_sq_le_setAverage_ball (hh : DiffContOnCl ℂ h (ball c r))
    (hr : 0 < r) :
    ‖fderiv ℂ h c‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  set A := ⨍ z in ball c r, ‖h z‖ ^ 2 ∂μ
  have hr2 : 0 < r / 2 := half_pos hr
  have hA : 0 ≤ A := average_nonneg fun _ ↦ sq_nonneg _
  -- At each point of `ball c (r / 2)`, `‖h‖ ^ 2` is at most `2 ^ finrank ℝ V * A`.
  have hbound : ∀ y ∈ ball c (r / 2), ‖h y‖ ≤ √(2 ^ finrank ℝ V * A) := fun y hy ↦ by
    have hsub : ball y (r / 2) ⊆ ball c r := ball_subset_ball' (by linarith [mem_ball.1 hy])
    have hcsub : closedBall y (r / 2) ⊆ ball c r :=
      closedBall_subset_ball' (by linarith [mem_ball.1 hy])
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖h y‖ ^ 2 ≤ ⨍ z in ball y (r / 2), ‖h z‖ ^ 2 ∂μ :=
          (hh.differentiableOn.diffContOnCl_ball hcsub).norm_sq_le_setAverage_ball hr2
      _ ≤ (r / (r / 2)) ^ finrank ℝ V * A :=
          μ.setAverage_ball_le_div_pow_mul_setAverage_ball (fun _ ↦ sq_nonneg _) hr2 hsub
            (((hh.continuousOn_ball.norm.pow 2).integrableOn_compact
              (isCompact_closedBall c r)).mono_set ball_subset_closedBall)
      _ = 2 ^ finrank ℝ V * A := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr.ne']
  have hd : DifferentiableOn ℂ h (ball c (r / 2)) :=
    hh.differentiableOn.mono (ball_subset_ball (by linarith))
  have hf := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hd hr2 hbound
  calc ‖fderiv ℂ h c‖ ^ 2 ≤ (2 * √(2 ^ finrank ℝ V * A) / (r / 2)) ^ 2 := by gcongr
    _ = 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 * A := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- **`L²` closeness to a nearby function.** If `u` is continuous on `closedBall c r`, `‖f‖ ^ 2` is
integrable on `ball c r`, and `u` is within `ε` of `f` on `ball c r`, with `0 < r`, then the
average of `‖u‖ ^ 2` over `ball c r` is at most twice that of `‖f‖ ^ 2` plus `2 * ε ^ 2`. -/
theorem ContinuousOn.setAverage_norm_sq_ball_le_of_norm_sub_le {u f : V → F} {ε : ℝ}
    (hu : ContinuousOn u (closedBall c r)) (hr : 0 < r)
    (hf : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (ball c r) μ)
    (huf : ∀ z ∈ ball c r, ‖u z - f z‖ ≤ ε) :
    ⨍ z in ball c r, ‖u z‖ ^ 2 ∂μ ≤ 2 * ⨍ z in ball c r, ‖f z‖ ^ 2 ∂μ + 2 * ε ^ 2 := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  have hfin : μ (ball c r) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < μ.real (ball c r) := measureReal_ball_pos μ c hr
  have hui : IntegrableOn (fun z ↦ ‖u z‖ ^ 2) (ball c r) μ :=
    ((hu.norm.pow 2).integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have hint : ∫ z in ball c r, ‖u z‖ ^ 2 ∂μ ≤
      ∫ z in ball c r, (2 * ‖f z‖ ^ 2 + 2 * ε ^ 2) ∂μ := by
    refine setIntegral_mono_on hui ((hf.const_mul 2).add (integrableOn_const hfin))
      measurableSet_ball fun z hz ↦ ?_
    have h1 : ‖u z‖ ^ 2 ≤ (‖f z‖ + ‖u z - f z‖) ^ 2 := by
      gcongr
      exact norm_le_norm_add_norm_sub' (u z) (f z)
    have h2 : ‖u z - f z‖ ^ 2 ≤ ε ^ 2 := by gcongr; exact huf z hz
    linarith [add_sq_le (a := ‖f z‖) (b := ‖u z - f z‖)]
  rw [integral_add (hf.const_mul 2) (integrableOn_const hfin), integral_const_mul,
    setIntegral_const, smul_eq_mul] at hint
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (μ.real (ball c r))⁻¹ * ∫ z in ball c r, ‖u z‖ ^ 2 ∂μ
      ≤ (μ.real (ball c r))⁻¹ *
          (2 * ∫ z in ball c r, ‖f z‖ ^ 2 ∂μ + μ.real (ball c r) * (2 * ε ^ 2)) := by gcongr
    _ = _ := by field_simp

section Affine

variable {F₀ : V → F} {L : V →L[ℂ] F} {B : ℝ}

omit [CompleteSpace F] in
/-- **`L²` distance to the affine part of an almost affine function.** Let `h` be continuous on
`closedBall c r`, with `0 < r`, and let `F₀` be within `B * r ^ 2` of the affine map
`z ↦ F₀ c + L (z - c)` on `ball c r`, with `‖h - F₀‖ ^ 2` integrable there. Then the average of
`‖h z - (F₀ c + L (z - c))‖ ^ 2` over `ball c r` is at most twice that of `‖h - F₀‖ ^ 2` plus
`2 * B ^ 2 * r ^ 4`. -/
theorem ContinuousOn.setAverage_norm_sub_affine_sq_ball_le (hh : ContinuousOn h (closedBall c r))
    (hr : 0 < r) (hB : ∀ z ∈ ball c r, ‖F₀ z - F₀ c - L (z - c)‖ ≤ B * r ^ 2)
    (hi : IntegrableOn (fun z ↦ ‖h z - F₀ z‖ ^ 2) (ball c r) μ) :
    ⨍ z in ball c r, ‖h z - (F₀ c + L (z - c))‖ ^ 2 ∂μ ≤
      2 * ⨍ z in ball c r, ‖h z - F₀ z‖ ^ 2 ∂μ + 2 * B ^ 2 * r ^ 4 := by
  have hP : ContinuousOn (fun z ↦ h z - (F₀ c + L (z - c))) (closedBall c r) :=
    hh.sub (by fun_prop)
  have := hP.setAverage_norm_sq_ball_le_of_norm_sub_le hr hi
    fun z hz ↦ by convert hB z hz using 2; abel
  rwa [mul_pow, ← pow_mul, ← mul_assoc] at this

/-- **Comparison with an almost affine function at the centre.** Let `h` be complex
differentiable on `ball c r` and continuous on its closure, with `0 < r`, and let `F₀` be within
`B * r ^ 2` of the affine map `z ↦ F₀ c + L (z - c)` on `ball c r`, with `‖h - F₀‖ ^ 2`
integrable there. Then `‖h c - F₀ c‖ ^ 2` is at most twice the average of `‖h - F₀‖ ^ 2` over
`ball c r` plus `2 * B ^ 2 * r ^ 4`. -/
theorem DiffContOnCl.norm_sub_sq_le_setAverage_ball_of_norm_sub_affine_le
    (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r)
    (hB : ∀ z ∈ ball c r, ‖F₀ z - F₀ c - L (z - c)‖ ≤ B * r ^ 2)
    (hi : IntegrableOn (fun z ↦ ‖h z - F₀ z‖ ^ 2) (ball c r) μ) :
    ‖h c - F₀ c‖ ^ 2 ≤ 2 * ⨍ z in ball c r, ‖h z - F₀ z‖ ^ 2 ∂μ + 2 * B ^ 2 * r ^ 4 := by
  -- `h` minus the affine map is holomorphic, and equals `h c - F₀ c` at `c`.
  have hP : DiffContOnCl ℂ (fun z ↦ h z - (F₀ c + L (z - c))) (ball c r) :=
    hh.sub ((L.differentiable.comp (differentiable_id.sub_const c)).const_add (F₀ c)).diffContOnCl
  simpa using (hP.norm_sq_le_setAverage_ball (μ := μ) hr).trans
    (hh.continuousOn_ball.setAverage_norm_sub_affine_sq_ball_le hr hB hi)

/-- **Comparison of derivatives with an almost affine function.** Let `h` be complex
differentiable on `ball c r` and continuous on its closure, with `0 < r`, and let `F₀` be within
`B * r ^ 2` of the affine map `z ↦ F₀ c + L (z - c)` on `ball c r`, with `‖h - F₀‖ ^ 2`
integrable there. Then `‖fderiv ℂ h c - L‖ ^ 2` is at most `16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2`
times twice the average of `‖h - F₀‖ ^ 2` over `ball c r` plus `2 * B ^ 2 * r ^ 4`. -/
theorem DiffContOnCl.norm_fderiv_sub_sq_le_setAverage_ball_of_norm_sub_affine_le
    (hh : DiffContOnCl ℂ h (ball c r)) (hr : 0 < r)
    (hB : ∀ z ∈ ball c r, ‖F₀ z - F₀ c - L (z - c)‖ ≤ B * r ^ 2)
    (hi : IntegrableOn (fun z ↦ ‖h z - F₀ z‖ ^ 2) (ball c r) μ) :
    ‖fderiv ℂ h c - L‖ ^ 2 ≤ 16 * 2 ^ finrank ℝ V * r⁻¹ ^ 2 *
      (2 * ⨍ z in ball c r, ‖h z - F₀ z‖ ^ 2 ∂μ + 2 * B ^ 2 * r ^ 4) := by
  -- `h` minus the affine map is holomorphic, with derivative `fderiv ℂ h c - L` at `c`.
  have hP : DiffContOnCl ℂ (fun z ↦ h z - (F₀ c + L (z - c))) (ball c r) :=
    hh.sub ((L.differentiable.comp (differentiable_id.sub_const c)).const_add (F₀ c)).diffContOnCl
  have hd : HasFDerivAt (fun z ↦ h z - (F₀ c + L (z - c))) (fderiv ℂ h c - L) c := by
    simp only [map_sub]
    exact (hh.differentiableAt isOpen_ball (mem_ball_self hr)).hasFDerivAt.sub
      ((L.hasFDerivAt.sub_const (L c)).const_add (F₀ c))
  rw [← hd.fderiv]
  refine (hP.norm_fderiv_sq_le_setAverage_ball (μ := μ) hr).trans ?_
  gcongr
  exact hh.continuousOn_ball.setAverage_norm_sub_affine_sq_ball_le hr hB hi

end Affine

end

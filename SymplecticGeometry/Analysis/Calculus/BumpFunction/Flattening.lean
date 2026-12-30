/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import SymplecticGeometry.Analysis.Calculus.FDeriv.Radial

/-!
# Flattening a map at a point by a radial cut-off

Let `V` be a real inner product space, `v : V → E` a map to a real normed space, and
`χ : ℝ → ℝ` a cut-off that vanishes on `(-∞, 1]` and equals `1` on `[2, ∞)`. For a scale
`ρ > 0`, the map `cutoffFlatten χ v ρ z = v 0 + χ (‖z‖ / ρ) • (v z - v 0)` is the constant
`v 0` on the closed ball of radius `ρ` (`cutoffFlatten_eq_of_norm_le`) and agrees with `v` where
`2 ρ ≤ ‖z‖` (`cutoffFlatten_eq_of_two_mul_le_norm`). It is `Cⁿ` on every set on which `v` is,
when `χ` is `Cⁿ` (`contDiffOn_cutoffFlatten`), and differentiable on every set on which `v` is,
when `χ` is `C¹` (`differentiableOn_cutoffFlatten`).

Suppose that `v` is differentiable on the ball `ball 0 r` with `‖fderiv ℝ v z‖ ≤ M` there, and that
`|χ'| ≤ B`. Where `v` is differentiable, the derivative of the flattened map is
`χ (‖z‖ / ρ) • fderiv ℝ v z` plus the term coming from the derivative of the cut-off
(`hasFDerivAt_cutoffFlatten`). That term vanishes off the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`
(`fderiv_cutoffFlatten_sub_eq_zero`), and on the part of the annulus in the ball it has norm at
most `2 B M` (`norm_fderiv_cutoffFlatten_sub_le`): the derivative of `z ↦ χ (‖z‖ / ρ)` has norm at
most `B / ρ`, and the mean value inequality gives `‖v z - v 0‖ ≤ M ‖z‖ ≤ 2 M ρ`. Hence
`‖fderiv ℝ (cutoffFlatten χ v ρ) z‖ ≤ (1 + 2 B) M` on the ball (`norm_fderiv_cutoffFlatten_le`),
and the `Lᵖ(μ)` norm of the cut-off term over the ball is at most `2 B M` times
`μ (annulus) ^ (1 / p)`, for every exponent `p` and every measure `μ`
(`eLpNorm_fderiv_cutoffFlatten_sub_le`). For the Lebesgue measure on `ℂ` the factor is of order
`ρ ^ (2 / p)`; for the cylindrical measure `‖z‖⁻² dz` it does not depend on `ρ`.

The smoothness and the bound on the derivative of `z ↦ χ (‖z‖ / ρ)` are the library's
`ContDiff.comp_norm_of_eventuallyEq_const` and `norm_fderiv_comp_norm_le` for radial functions.

This is the flattening of a map near a node used to preglue pseudo-holomorphic curves at a bubble
point, as in [Pardon2016], §C.6, stated here for maps on a ball of an inner product space with no
reference to curves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open Metric MeasureTheory Filter Topology Set

namespace SymplecticGeometry

variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The flattening of `v : V → E` at `0` by the cut-off `χ` at scale `ρ`: the map
`z ↦ v 0 + χ (‖z‖ / ρ) • (v z - v 0)`, which is `v 0` where `χ (‖z‖ / ρ) = 0` and `v` where
`χ (‖z‖ / ρ) = 1`. -/
noncomputable def cutoffFlatten (χ : ℝ → ℝ) (v : V → E) (ρ : ℝ) (z : V) : E :=
  v 0 + χ (‖z‖ / ρ) • (v z - v 0)

theorem cutoffFlatten_def (χ : ℝ → ℝ) (v : V → E) (ρ : ℝ) :
    cutoffFlatten χ v ρ = fun z ↦ v 0 + χ (‖z‖ / ρ) • (v z - v 0) := (rfl)

theorem cutoffFlatten_apply (χ : ℝ → ℝ) (v : V → E) (ρ : ℝ) (z : V) :
    cutoffFlatten χ v ρ z = v 0 + χ (‖z‖ / ρ) • (v z - v 0) := (rfl)

variable {χ : ℝ → ℝ} {v : V → E} {ρ : ℝ} {z : V}

/-- The flattened map is the constant `v 0` on the closed ball of radius `ρ`. -/
theorem cutoffFlatten_eq_of_norm_le (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0) (hz : ‖z‖ ≤ ρ) :
    cutoffFlatten χ v ρ z = v 0 := by
  rw [cutoffFlatten_apply, hχ0 _ ((div_le_one hρ).2 hz), zero_smul, add_zero]

/-- The flattened map agrees with `v` where `2 ρ ≤ ‖z‖`. -/
theorem cutoffFlatten_eq_of_two_mul_le_norm (hρ : 0 < ρ) (hχ1 : ∀ t, 2 ≤ t → χ t = 1)
    (hz : 2 * ρ ≤ ‖z‖) : cutoffFlatten χ v ρ z = v z := by
  rw [cutoffFlatten_apply, hχ1 _ ((le_div_iff₀ hρ).2 hz), one_smul, add_sub_cancel]

/-- Near a point of the open ball of radius `ρ`, the flattened map is the constant `v 0`. -/
theorem cutoffFlatten_eventuallyEq_const (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hz : ‖z‖ < ρ) : cutoffFlatten χ v ρ =ᶠ[𝓝 z] fun _ ↦ v 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  exact cutoffFlatten_eq_of_norm_le hρ hχ0 (le_of_lt hy)

/-- Near a point with `2 ρ < ‖z‖`, the flattened map agrees with `v`. -/
theorem cutoffFlatten_eventuallyEq (hρ : 0 < ρ) (hχ1 : ∀ t, 2 ≤ t → χ t = 1)
    (hz : 2 * ρ < ‖z‖) : cutoffFlatten χ v ρ =ᶠ[𝓝 z] v := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
  exact cutoffFlatten_eq_of_two_mul_le_norm hρ hχ1 (le_of_lt hy)

variable [InnerProductSpace ℝ V]

/-- The radial factor `z ↦ χ (‖z‖ / ρ)` is `Cⁿ` on `V` when `χ` is `Cⁿ` and vanishes on
`(-∞, 1]`. -/
theorem contDiff_cutoff_norm_div {n : WithTop ℕ∞} (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ n χ) : ContDiff ℝ n fun z : V ↦ χ (‖z‖ / ρ) := by
  refine (hχ.comp (contDiff_id.div_const ρ)).comp_norm_of_eventuallyEq_const ?_
  filter_upwards [Iio_mem_nhds hρ] with t ht
  simp only [Function.comp_apply, id, zero_div]
  rw [hχ0 _ ((div_le_one hρ).2 (le_of_lt ht)), hχ0 0 zero_le_one]

/-- The radial factor `z ↦ χ (‖z‖ / ρ)` has derivative of norm at most `B / ρ` when
`|χ'| ≤ B`. -/
theorem norm_fderiv_cutoff_norm_div_le (hρ : 0 < ρ) {B : ℝ} (hB : ∀ t, |deriv χ t| ≤ B)
    (z : V) : ‖fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z‖ ≤ B / ρ := by
  refine (norm_fderiv_comp_norm_le (fun t ↦ χ (t / ρ)) z).trans ?_
  have : deriv (fun t ↦ χ (t / ρ)) ‖z‖ = ρ⁻¹ * deriv χ (‖z‖ / ρ) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using deriv_comp_mul_left (f := χ) ρ⁻¹ ‖z‖
  rw [this, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  gcongr
  exact hB _

/-- The flattened map is `Cⁿ` on every set on which `v` is, when `χ` is `Cⁿ` and vanishes on
`(-∞, 1]`. -/
theorem contDiffOn_cutoffFlatten {n : WithTop ℕ∞} {U : Set V} (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ : ContDiff ℝ n χ) (hv : ContDiffOn ℝ n v U) :
    ContDiffOn ℝ n (cutoffFlatten χ v ρ) U := by
  rw [cutoffFlatten_def]
  exact contDiffOn_const.add
    ((contDiff_cutoff_norm_div hρ hχ0 hχ).contDiffOn.smul (hv.sub contDiffOn_const))

/-- The flattened map is differentiable on every set on which `v` is, when `χ` is `C¹` and
vanishes on `(-∞, 1]`. -/
theorem differentiableOn_cutoffFlatten {U : Set V} (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ 1 χ) (hv : DifferentiableOn ℝ v U) :
    DifferentiableOn ℝ (cutoffFlatten χ v ρ) U := by
  rw [cutoffFlatten_def]
  exact (differentiableOn_const _).add
    (((contDiff_cutoff_norm_div hρ hχ0 hχ).differentiable one_ne_zero).differentiableOn.smul
      (hv.sub (differentiableOn_const _)))

/-- Where the radial factor and `v` are differentiable, the derivative of the flattened map is
`χ (‖z‖ / ρ) • fderiv ℝ v z` plus the derivative of the radial factor times `v z - v 0`. -/
theorem hasFDerivAt_cutoffFlatten
    (hχ : DifferentiableAt ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z) (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt (cutoffFlatten χ v ρ)
      (χ (‖z‖ / ρ) • fderiv ℝ v z +
        (fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z).smulRight (v z - v 0)) z := by
  rw [cutoffFlatten_def]
  simpa using (hχ.hasFDerivAt.smul (hv.hasFDerivAt.sub_const (v 0))).const_add (v 0)

/-- The term that the cut-off adds to the derivative of the flattened map vanishes off the closed
annulus `ρ ≤ ‖z‖ ≤ 2 ρ`. -/
theorem fderiv_cutoffFlatten_sub_eq_zero (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hz : z ∉ closedBall 0 (2 * ρ) \ ball 0 ρ) :
    fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z = 0 := by
  simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_and, not_lt] at hz
  by_cases h : ‖z‖ < ρ
  · rw [(cutoffFlatten_eventuallyEq_const hρ hχ0 h).fderiv_eq, fderiv_const_apply,
      hχ0 _ ((div_le_one hρ).2 (le_of_lt h)), zero_smul, sub_zero]
  · have h2 : 2 * ρ < ‖z‖ := lt_of_not_ge fun h' ↦ h (lt_of_not_ge (hz h'))
    rw [(cutoffFlatten_eventuallyEq hρ hχ1 h2).fderiv_eq,
      hχ1 _ ((le_div_iff₀ hρ).2 (le_of_lt h2)), one_smul, sub_self]

/-- On the part of the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ` in a ball `ball 0 r` on which `v` is
differentiable with `‖fderiv ℝ v‖ ≤ M`, the term that a `C¹` cut-off with `|χ'| ≤ B` adds to the
derivative of the flattened map has norm at most `2 B M`. -/
theorem norm_fderiv_cutoffFlatten_sub_le {r B M : ℝ} (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ 1 χ) (hB : ∀ t, |deriv χ t| ≤ B)
    (hv : DifferentiableOn ℝ v (ball 0 r)) (hM : ∀ y ∈ ball (0 : V) r, ‖fderiv ℝ v y‖ ≤ M)
    (hz : z ∈ ball 0 r) (hz2 : ‖z‖ ≤ 2 * ρ) :
    ‖fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z‖ ≤ 2 * B * M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  have hvz : DifferentiableAt ℝ v z := hv.differentiableAt (isOpen_ball.mem_nhds hz)
  have hg := (contDiff_cutoff_norm_div (V := V) hρ hχ0 hχ).differentiable one_ne_zero z
  rw [(hasFDerivAt_cutoffFlatten hg hvz).fderiv, add_sub_cancel_left,
    ContinuousLinearMap.norm_smulRight_apply]
  have h0 : (0 : V) ∈ ball 0 r := mem_ball_self (pos_of_mem_ball hz)
  have hmv : ‖v z - v 0‖ ≤ M * ‖z‖ := by
    simpa using (convex_ball (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ hv.differentiableAt (isOpen_ball.mem_nhds hy)) hM h0 hz
  calc ‖fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z‖ * ‖v z - v 0‖
      ≤ B / ρ * (M * (2 * ρ)) := by
        gcongr
        · exact norm_fderiv_cutoff_norm_div_le hρ hB z
        · exact hmv.trans (by gcongr)
    _ = 2 * B * M := by field_simp

/-- On a ball `ball 0 r` on which `v` is differentiable with `‖fderiv ℝ v‖ ≤ M`, the flattened map
by a `C¹` cut-off with values in `[0, 1]` and `|χ'| ≤ B` has derivative of norm at most
`(1 + 2 B) M`. -/
theorem norm_fderiv_cutoffFlatten_le {r B M : ℝ} (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχI : ∀ t, χ t ∈ Icc 0 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv : DifferentiableOn ℝ v (ball 0 r)) (hM : ∀ y ∈ ball (0 : V) r, ‖fderiv ℝ v y‖ ≤ M)
    (hz : z ∈ ball 0 r) :
    ‖fderiv ℝ (cutoffFlatten χ v ρ) z‖ ≤ (1 + 2 * B) * M := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z hz)
  have hχv : ‖χ (‖z‖ / ρ) • fderiv ℝ v z‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχI _).2).trans (hM z hz)
  have hsplit := norm_add_le (fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z)
    (χ (‖z‖ / ρ) • fderiv ℝ v z)
  rw [sub_add_cancel] at hsplit
  by_cases h2 : ‖z‖ ≤ 2 * ρ
  · have := norm_fderiv_cutoffFlatten_sub_le hρ hχ0 hχ hB hv hM hz h2
    nlinarith
  · have h0 := fderiv_cutoffFlatten_sub_eq_zero (v := v) hρ hχ0 hχ1
      (z := z) (by simp [mem_closedBall, not_le.1 h2])
    rw [h0, norm_zero, zero_add] at hsplit
    nlinarith

/-- For every exponent `p` and every measure `μ`, the `Lᵖ(μ)` norm over a ball `ball 0 r`, on
which `v` is differentiable with `‖fderiv ℝ v‖ ≤ M`, of the term that a `C¹` cut-off with
`|χ'| ≤ B` adds to the derivative of the flattened map is at most `2 B M` times the
`1 / p`-th power of the measure of the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`. -/
theorem eLpNorm_fderiv_cutoffFlatten_sub_le [MeasurableSpace V] [OpensMeasurableSpace V]
    [SecondCountableTopology V] {r B M : ℝ} (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ) (hB : ∀ t, |deriv χ t| ≤ B)
    (hv : DifferentiableOn ℝ v (ball 0 r)) (hM : ∀ y ∈ ball (0 : V) r, ‖fderiv ℝ v y‖ ≤ M)
    (p : ENNReal) (μ : Measure V) :
    eLpNorm (fun z ↦ fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z) p
        (μ.restrict (ball 0 r)) ≤
      ENNReal.ofReal (2 * B * M) * μ (closedBall 0 (2 * ρ) \ ball 0 ρ) ^ (1 / p.toReal) := by
  set A : Set V := closedBall 0 (2 * ρ) \ ball 0 ρ
  have hA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hle : ∀ᵐ z ∂μ.restrict (ball 0 r),
      ‖fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z‖ ≤
        ‖A.indicator (fun _ ↦ 2 * B * M) z‖ := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, Real.norm_eq_abs]
      refine (norm_fderiv_cutoffFlatten_sub_le hρ hχ0 hχ hB hv hM hz ?_).trans (le_abs_self _)
      simpa [A] using hzA.1
    · rw [fderiv_cutoffFlatten_sub_eq_zero hρ hχ0 hχ1 hzA, norm_zero]
      exact norm_nonneg _
  have hg := (contDiff_cutoff_norm_div (V := V) hρ hχ0 hχ)
  have hmeas : AEStronglyMeasurable
      (fun z ↦ fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z)
      (μ.restrict (ball 0 r)) := by
    have hcont : ContinuousOn (fun z ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E
        (fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z) (v z - v 0)) (ball 0 r) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E).continuous₂.comp_continuousOn
        ((hg.continuous_fderiv one_ne_zero).continuousOn.prodMk
          (hv.continuousOn.sub continuousOn_const))
    refine (hcont.aestronglyMeasurable measurableSet_ball).congr
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
    have hvz : DifferentiableAt ℝ v z := hv.differentiableAt (isOpen_ball.mem_nhds hz)
    beta_reduce
    rw [(hasFDerivAt_cutoffFlatten (hg.differentiable one_ne_zero z) hvz).fderiv,
      add_sub_cancel_left]
    ext
    simp
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr))
  refine (eLpNorm_mono_ae hmeas hle).trans
    ((eLpNorm_indicator_const_le (2 * B * M) p hA.nullMeasurableSet).trans ?_)
  rw [Measure.restrict_apply hA, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact inter_subset_left

end SymplecticGeometry

end

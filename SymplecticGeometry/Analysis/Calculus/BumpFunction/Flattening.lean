/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Radial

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
`contDiff_cutoff_norm_div` and `norm_fderiv_cutoff_norm_div_le`
(`Analysis/Calculus/BumpFunction/Radial.lean`).

This is the flattening of a map near a node used to preglue pseudo-holomorphic curves at a bubble
point, as in [Pardon2016], §C.6, stated here for maps on a ball of an inner product space with no
reference to curves.

## Two-sided flattening on a plumbed annulus

On `ℂ`, take a plumbing parameter `τ ≠ 0`, so that `z` and `w = τ / z` are coordinates of two
branches meeting in an annulus, and maps `v₁ v₂ : ℂ → E` with `v₁ 0 = v₂ 0`. The two-sided
flattening `annulusFlatten χ v₁ v₂ τ ρ z` is `cutoffFlatten χ v₁ ρ z` plus
`cutoffFlatten χ v₂ ρ (τ / z) - v₂ 0`. Exchanging the branches gives the same map
(`annulusFlatten_div_swap`). It is `v₁ z` where `2 ρ ≤ ‖z‖` and `‖τ‖ ≤ ρ ‖z‖`
(`annulusFlatten_eq_left`), `v₂ (τ / z)` on the mirror region (`annulusFlatten_eq_right`), and
the constant `v₁ 0` where `‖z‖ ≤ ρ` and `‖τ‖ ≤ ρ ‖z‖` (`annulusFlatten_eq_of_norm_le`), a region
with a nonzero point once `‖τ‖ ≤ ρ ^ 2` (`exists_ne_zero_norm_le_and_norm_le_mul`). It is `Cⁿ`
where both branches are (`contDiffOn_annulusFlatten`). The term that the cut-offs add to its
derivative splits into the terms of the two flattenings, the second composed with the derivative
of `z ↦ τ / z` (`fderiv_annulusFlatten_sub_eq`, `Complex.hasFDerivAt_real_const_div`). This gives a
pointwise bound (`norm_fderiv_annulusFlatten_sub_le`) and an `Lᵖ(μ)` bound for `p ≥ 1`
(`eLpNorm_fderiv_annulusFlatten_sub_le`). In the second, the term of `v₂` carries the factor
`4 ρ ^ 2 / ‖τ‖`, which bounds the norm `‖τ‖ / ‖z‖ ^ 2` of the derivative of `z ↦ τ / z` where
`ρ ≤ ‖τ / z‖ ≤ 2 ρ`. For the cylindrical measure `‖z‖⁻² dz`, which `z ↦ τ / z` preserves, both
annuli have measure `2 π log 2`, so the bound does not depend on `ρ` as long as `ρ ^ 2 / ‖τ‖`
stays bounded. This is the map on the neck of a bubble node in the pregluing of [Pardon2016],
§C.6.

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
theorem cutoffFlatten_eq_of_norm_le (hχ0 : ∀ t ≤ 1, χ t = 0) (hz : ‖z‖ ≤ ρ) :
    cutoffFlatten χ v ρ z = v 0 := by
  rw [cutoffFlatten_apply, hχ0 _ (div_le_one_of_le₀ hz ((norm_nonneg z).trans hz)), zero_smul,
    add_zero]

/-- The flattened map agrees with `v` where `2 ρ ≤ ‖z‖`. -/
theorem cutoffFlatten_eq_of_two_mul_le_norm (hρ : 0 < ρ) (hχ1 : ∀ t, 2 ≤ t → χ t = 1)
    (hz : 2 * ρ ≤ ‖z‖) : cutoffFlatten χ v ρ z = v z := by
  rw [cutoffFlatten_apply, hχ1 _ ((le_div_iff₀ hρ).2 hz), one_smul, add_sub_cancel]

/-- Near a point of the open ball of radius `ρ`, the flattened map is the constant `v 0`. -/
theorem cutoffFlatten_eventuallyEq_const (hχ0 : ∀ t ≤ 1, χ t = 0) (hz : ‖z‖ < ρ) :
    cutoffFlatten χ v ρ =ᶠ[𝓝 z] fun _ ↦ v 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  exact cutoffFlatten_eq_of_norm_le hχ0 (le_of_lt hy)

/-- Near a point with `2 ρ < ‖z‖`, the flattened map agrees with `v`. -/
theorem cutoffFlatten_eventuallyEq (hρ : 0 < ρ) (hχ1 : ∀ t, 2 ≤ t → χ t = 1)
    (hz : 2 * ρ < ‖z‖) : cutoffFlatten χ v ρ =ᶠ[𝓝 z] v := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
  exact cutoffFlatten_eq_of_two_mul_le_norm hρ hχ1 (le_of_lt hy)

section NormedSpace

variable [NormedSpace ℝ V]

/-- Where the radial factor and `v` are differentiable, the derivative of the flattened map is
`χ (‖z‖ / ρ) • fderiv ℝ v z` plus the derivative of the radial factor times `v z - v 0`. -/
theorem hasFDerivAt_cutoffFlatten
    (hχ : DifferentiableAt ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z) (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt (cutoffFlatten χ v ρ)
      (χ (‖z‖ / ρ) • fderiv ℝ v z +
        (fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z).smulRight (v z - v 0)) z := by
  rw [cutoffFlatten_def]
  simpa using (hχ.hasFDerivAt.smul (hv.hasFDerivAt.sub_const (v 0))).const_add (v 0)

/-- Where the radial factor and `v` are differentiable, the term that the cut-off adds to the
derivative of the flattened map is the derivative of the radial factor times `v z - v 0`. -/
theorem fderiv_cutoffFlatten_sub_eq_smulRight
    (hχ : DifferentiableAt ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z) (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z =
      (fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z).smulRight (v z - v 0) := by
  rw [(hasFDerivAt_cutoffFlatten hχ hv).fderiv, add_sub_cancel_left]

/-- The term that the cut-off adds to the derivative of the flattened map vanishes off the closed
annulus `ρ ≤ ‖z‖ ≤ 2 ρ`. -/
theorem fderiv_cutoffFlatten_sub_eq_zero (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hz : z ∉ closedBall 0 (2 * ρ) \ ball 0 ρ) :
    fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z = 0 := by
  simp only [Set.mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_and, not_lt] at hz
  by_cases h : ‖z‖ < ρ
  · rw [(cutoffFlatten_eventuallyEq_const hχ0 h).fderiv_eq, fderiv_const_apply,
      hχ0 _ ((div_le_one hρ).2 (le_of_lt h)), zero_smul, sub_zero]
  · have h2 : 2 * ρ < ‖z‖ := lt_of_not_ge fun h' ↦ h (lt_of_not_ge (hz h'))
    rw [(cutoffFlatten_eventuallyEq hρ hχ1 h2).fderiv_eq,
      hχ1 _ ((le_div_iff₀ hρ).2 (le_of_lt h2)), one_smul, sub_self]

end NormedSpace

variable [InnerProductSpace ℝ V]

/-- The flattened map is `Cⁿ` on every set on which `v` is, when `χ` is `Cⁿ` and vanishes on
`(-∞, 1]`. -/
theorem contDiffOn_cutoffFlatten {n : WithTop ℕ∞} {U : Set V}
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ : ContDiff ℝ n χ) (hv : ContDiffOn ℝ n v U) :
    ContDiffOn ℝ n (cutoffFlatten χ v ρ) U := by
  rw [cutoffFlatten_def]
  exact contDiffOn_const.add
    ((contDiff_cutoff_norm_div hχ0 hχ).contDiffOn.smul (hv.sub contDiffOn_const))

/-- The flattened map is differentiable on every set on which `v` is, when `χ` is `C¹` and
vanishes on `(-∞, 1]`. -/
theorem differentiableOn_cutoffFlatten {U : Set V} (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ 1 χ) (hv : DifferentiableOn ℝ v U) :
    DifferentiableOn ℝ (cutoffFlatten χ v ρ) U := by
  rw [cutoffFlatten_def]
  exact (differentiableOn_const _).add
    (((contDiff_cutoff_norm_div hχ0 hχ).differentiable one_ne_zero).differentiableOn.smul
      (hv.sub (differentiableOn_const _)))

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
  have hg := (contDiff_cutoff_norm_div (V := V) (ρ := ρ) hχ0 hχ).differentiable one_ne_zero z
  rw [fderiv_cutoffFlatten_sub_eq_smulRight hg hvz, ContinuousLinearMap.norm_smulRight_apply]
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

/-- On a ball `ball 0 r` on which `v` is differentiable with `‖fderiv ℝ v‖ ≤ M`, the term that a
`C¹` cut-off with `|χ'| ≤ B` adds to the derivative of the flattened map has norm at most `2 B M`
on the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`, and vanishes off it. -/
theorem norm_fderiv_cutoffFlatten_sub_le_indicator {r B M : ℝ} (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv : DifferentiableOn ℝ v (ball 0 r)) (hM : ∀ y ∈ ball (0 : V) r, ‖fderiv ℝ v y‖ ≤ M)
    (hz : z ∈ ball 0 r) :
    ‖fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z‖ ≤
      (closedBall 0 (2 * ρ) \ ball 0 ρ).indicator (fun _ ↦ 2 * B * M) z := by
  by_cases hzA : z ∈ closedBall (0 : V) (2 * ρ) \ ball 0 ρ
  · rw [indicator_of_mem hzA]
    exact norm_fderiv_cutoffFlatten_sub_le hρ hχ0 hχ hB hv hM hz (by simpa using hzA.1)
  · rw [indicator_of_notMem hzA, fderiv_cutoffFlatten_sub_eq_zero hρ hχ0 hχ1 hzA, norm_zero]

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

/-- On an open set on which `v` is differentiable, the term that a `C¹` cut-off adds to the
derivative of the flattened map is continuous. -/
theorem continuousOn_fderiv_cutoffFlatten_sub {s : Set V} (hs : IsOpen s)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ : ContDiff ℝ 1 χ) (hv : DifferentiableOn ℝ v s) :
    ContinuousOn (fun z ↦ fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z) s := by
  have hg := (contDiff_cutoff_norm_div (V := V) (ρ := ρ) hχ0 hχ)
  have hcont : ContinuousOn (fun z ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E
      (fderiv ℝ (fun y : V ↦ χ (‖y‖ / ρ)) z) (v z - v 0)) s :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V E).continuous₂.comp_continuousOn
      ((hg.continuous_fderiv one_ne_zero).continuousOn.prodMk
        (hv.continuousOn.sub continuousOn_const))
  refine hcont.congr fun z hz ↦ ?_
  rw [fderiv_cutoffFlatten_sub_eq_smulRight (hg.differentiable one_ne_zero z)
    (hv.differentiableAt (hs.mem_nhds hz))]
  ext
  simp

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
    rw [Real.norm_eq_abs]
    exact (norm_fderiv_cutoffFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv hM hz).trans
      (le_abs_self _)
  have hmeas : AEStronglyMeasurable
      (fun z ↦ fderiv ℝ (cutoffFlatten χ v ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v z)
      (μ.restrict (ball 0 r)) :=
    (continuousOn_fderiv_cutoffFlatten_sub isOpen_ball hχ0 hχ hv).aestronglyMeasurable
      measurableSet_ball
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hr))
  refine (eLpNorm_mono_ae hmeas hle).trans
    ((eLpNorm_indicator_const_le (2 * B * M) p hA.nullMeasurableSet).trans ?_)
  rw [Measure.restrict_apply hA, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  gcongr
  exact inter_subset_left

/-! ### The two-sided flattening on a plumbed annulus -/

section Annulus

variable {v₁ v₂ : ℂ → E} {τ : ℂ}

/-- The two-sided flattening on the annulus where `z` and `w = τ / z` are coordinates of two
branches: the flattening of `v₁` at `0` in the coordinate `z` plus that of `v₂` at `0` in the
coordinate `τ / z`, less `v₂ 0`, that is
`v₁ 0 + χ (‖z‖ / ρ) • (v₁ z - v₁ 0) + χ (‖τ / z‖ / ρ) • (v₂ (τ / z) - v₂ 0)`
(`annulusFlatten_apply`). -/
noncomputable def annulusFlatten (χ : ℝ → ℝ) (v₁ v₂ : ℂ → E) (τ : ℂ) (ρ : ℝ) (z : ℂ) : E :=
  cutoffFlatten χ v₁ ρ z + (cutoffFlatten χ v₂ ρ (τ / z) - v₂ 0)

theorem annulusFlatten_def (χ : ℝ → ℝ) (v₁ v₂ : ℂ → E) (τ : ℂ) (ρ : ℝ) :
    annulusFlatten χ v₁ v₂ τ ρ =
      fun z ↦ cutoffFlatten χ v₁ ρ z + (cutoffFlatten χ v₂ ρ (τ / z) - v₂ 0) := (rfl)

theorem annulusFlatten_apply (χ : ℝ → ℝ) (v₁ v₂ : ℂ → E) (τ : ℂ) (ρ : ℝ) (z : ℂ) :
    annulusFlatten χ v₁ v₂ τ ρ z =
      v₁ 0 + χ (‖z‖ / ρ) • (v₁ z - v₁ 0) + χ (‖τ / z‖ / ρ) • (v₂ (τ / z) - v₂ 0) := by
  simp only [annulusFlatten_def, cutoffFlatten_apply]
  abel

/-- When `τ ≠ 0` and the two maps agree at `0`, the two-sided flattening does not depend on the
branch it is read from: exchanging `v₁` and `v₂` and reading it at `τ / z` gives the same value. -/
theorem annulusFlatten_div_swap (hτ : τ ≠ 0) (h0 : v₁ 0 = v₂ 0) (z : ℂ) :
    annulusFlatten χ v₂ v₁ τ ρ (τ / z) = annulusFlatten χ v₁ v₂ τ ρ z := by
  simp only [annulusFlatten_def]
  rw [div_div_cancel₀ hτ, h0]
  abel

/-- The two-sided flattening agrees with `v₁` where `2 ρ ≤ ‖z‖` and `‖τ‖ ≤ ρ ‖z‖`. -/
theorem annulusFlatten_eq_left (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) {z : ℂ} (hz : 2 * ρ ≤ ‖z‖) (hτ : ‖τ‖ ≤ ρ * ‖z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₁ z := by
  have hτz : ‖τ / z‖ ≤ ρ := by
    rw [norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hρ.le hτ
  simp only [annulusFlatten_def]
  rw [cutoffFlatten_eq_of_two_mul_le_norm hρ hχ1 hz,
    cutoffFlatten_eq_of_norm_le hχ0 hτz, sub_self, add_zero]

/-- When `τ ≠ 0` and the two maps agree at `0`, the two-sided flattening agrees with `v₂ (τ / z)`
where `2 ρ ≤ ‖τ / z‖` and `‖τ‖ ≤ ρ ‖τ / z‖`. -/
theorem annulusFlatten_eq_right (hτ0 : τ ≠ 0) (h0 : v₁ 0 = v₂ 0) (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) {z : ℂ} (hz : 2 * ρ ≤ ‖τ / z‖)
    (hτ : ‖τ‖ ≤ ρ * ‖τ / z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₂ (τ / z) := by
  rw [← annulusFlatten_div_swap hτ0 h0, annulusFlatten_eq_left hρ hχ0 hχ1 hz hτ]

/-- The two-sided flattening is the constant `v₁ 0` where `‖z‖ ≤ ρ` and `‖τ‖ ≤ ρ ‖z‖`. -/
theorem annulusFlatten_eq_of_norm_le (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0) {z : ℂ}
    (hz : ‖z‖ ≤ ρ) (hτ : ‖τ‖ ≤ ρ * ‖z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₁ 0 := by
  have hτz : ‖τ / z‖ ≤ ρ := by
    rw [norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hρ.le hτ
  simp only [annulusFlatten_def]
  rw [cutoffFlatten_eq_of_norm_le hχ0 hz, cutoffFlatten_eq_of_norm_le hχ0 hτz,
    sub_self, add_zero]

/-- When `‖τ‖ ≤ ρ ^ 2`, the region `‖z‖ ≤ ρ`, `‖τ‖ ≤ ρ ‖z‖` on which the two-sided flattening is
constant (`annulusFlatten_eq_of_norm_le`) has a nonzero point: `z = ρ`. -/
theorem exists_ne_zero_norm_le_and_norm_le_mul (hρ : 0 < ρ) (hτ : ‖τ‖ ≤ ρ ^ 2) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ≤ ρ ∧ ‖τ‖ ≤ ρ * ‖z‖ := by
  refine ⟨ρ, by exact_mod_cast hρ.ne', ?_, ?_⟩ <;>
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  · exact le_rfl
  · simpa [sq] using hτ

/-- The two-sided flattening is `Cⁿ` on every set `U` of nonzero points on which `v₁` is `Cⁿ`
and whose image under `z ↦ τ / z` is a set on which `v₂` is `Cⁿ`, when `χ` is `Cⁿ` and vanishes on
`(-∞, 1]`. -/
theorem contDiffOn_annulusFlatten {n : WithTop ℕ∞} {U : Set ℂ} (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ n χ) (hU : ∀ z ∈ U, z ≠ 0) (hv₁ : ContDiffOn ℝ n v₁ U)
    (hv₂ : ContDiffOn ℝ n v₂ ((fun z ↦ τ / z) '' U)) :
    ContDiffOn ℝ n (annulusFlatten χ v₁ v₂ τ ρ) U := by
  have hι : ContDiffOn ℝ n (fun z : ℂ ↦ τ / z) U :=
    (contDiffOn_const.div contDiffOn_id hU).restrict_scalars ℝ
  rw [annulusFlatten_def]
  exact (contDiffOn_cutoffFlatten hχ0 hχ hv₁).add
    (((contDiffOn_cutoffFlatten hχ0 hχ hv₂).comp hι (mapsTo_image _ _)).sub contDiffOn_const)

/-- The real derivative of `z ↦ τ / z` on `ℂ` at `z ≠ 0` is multiplication by `-(τ / z ^ 2)`. -/
theorem _root_.Complex.hasFDerivAt_real_const_div {z : ℂ} (τ : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun y : ℂ ↦ τ / y) (-(τ / z ^ 2) • (1 : ℂ →L[ℝ] ℂ)) z := by
  have h : HasDerivAt (fun y : ℂ ↦ τ / y) (-(τ / z ^ 2)) z := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul τ
  exact h.complexToReal_fderiv

/-- At a nonzero point where both flattenings are differentiable, the term that the cut-offs add
to the derivative of the two-sided flattening is the term of the flattening of `v₁` at `z` plus
the term of the flattening of `v₂` at `τ / z` composed with the derivative of `z ↦ τ / z`. -/
theorem fderiv_annulusFlatten_sub_eq {z : ℂ} (hz0 : z ≠ 0)
    (d₁ : DifferentiableAt ℝ (cutoffFlatten χ v₁ ρ) z)
    (d₂ : DifferentiableAt ℝ (cutoffFlatten χ v₂ ρ) (τ / z)) :
    fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z) =
      (fderiv ℝ (cutoffFlatten χ v₁ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z) +
        (fderiv ℝ (cutoffFlatten χ v₂ ρ) (τ / z) - χ (‖τ / z‖ / ρ) • fderiv ℝ v₂ (τ / z)).comp
          (fderiv ℝ (fun y : ℂ ↦ τ / y) z) := by
  have hι := Complex.hasFDerivAt_real_const_div τ hz0
  have hF : HasFDerivAt (annulusFlatten χ v₁ v₂ τ ρ)
      (fderiv ℝ (cutoffFlatten χ v₁ ρ) z +
        (fderiv ℝ (cutoffFlatten χ v₂ ρ) (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)) z := by
    rw [annulusFlatten_def, hι.fderiv]
    exact d₁.hasFDerivAt.add ((d₂.hasFDerivAt.comp z hι).sub_const _)
  rw [hF.fderiv, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
  abel

/-- Let `U` be a set of nonzero points of `ball 0 r₁` that `z ↦ τ / z` maps into `ball 0 r₂`,
where `v₁` is differentiable on `ball 0 r₁` with `‖fderiv ℝ v₁‖ ≤ M₁` and `v₂` on `ball 0 r₂` with
`‖fderiv ℝ v₂‖ ≤ M₂`, and let `χ` be a `C¹` cut-off with `|χ'| ≤ B`. At `z ∈ U`, the term that the
cut-offs add to the derivative of the two-sided flattening has norm at most `2 B M₁` if
`ρ ≤ ‖z‖ ≤ 2 ρ`, plus `8 B M₂ ρ ^ 2 / ‖τ‖` if `ρ ≤ ‖τ / z‖ ≤ 2 ρ`, and the parts vanish off these
annuli: the second part is the term of `v₂`, of norm at most `2 B M₂`, composed with the
derivative of `z ↦ τ / z`, of norm `‖τ‖ / ‖z‖ ^ 2 ≤ 4 ρ ^ 2 / ‖τ‖` there. -/
theorem norm_fderiv_annulusFlatten_sub_le {r₁ r₂ B M₁ M₂ : ℝ} (hτ0 : τ ≠ 0) (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv₁ : DifferentiableOn ℝ v₁ (ball 0 r₁)) (hM₁ : ∀ y ∈ ball (0 : ℂ) r₁, ‖fderiv ℝ v₁ y‖ ≤ M₁)
    (hv₂ : DifferentiableOn ℝ v₂ (ball 0 r₂)) (hM₂ : ∀ y ∈ ball (0 : ℂ) r₂, ‖fderiv ℝ v₂ y‖ ≤ M₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz₁ : z ∈ ball 0 r₁) (hz₂ : τ / z ∈ ball 0 r₂) :
    ‖fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)‖ ≤
      (closedBall 0 (2 * ρ) \ ball 0 ρ).indicator (fun _ ↦ 2 * B * M₁) z +
        ((fun y : ℂ ↦ τ / y) ⁻¹' (closedBall 0 (2 * ρ) \ ball 0 ρ)).indicator
          (fun _ ↦ 8 * B * M₂ * ρ ^ 2 / ‖τ‖) z := by
  set A : Set ℂ := closedBall 0 (2 * ρ) \ ball 0 ρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hz₂)
  have d₁ : DifferentiableAt ℝ (cutoffFlatten χ v₁ ρ) z :=
    (differentiableOn_cutoffFlatten hχ0 hχ hv₁).differentiableAt (isOpen_ball.mem_nhds hz₁)
  have d₂ : DifferentiableAt ℝ (cutoffFlatten χ v₂ ρ) (τ / z) :=
    (differentiableOn_cutoffFlatten hχ0 hχ hv₂).differentiableAt (isOpen_ball.mem_nhds hz₂)
  have hιn : ‖fderiv ℝ (fun y : ℂ ↦ τ / y) z‖ = ‖τ‖ / ‖z‖ ^ 2 := by
    rw [(Complex.hasFDerivAt_real_const_div τ hz0).fderiv, norm_smul, norm_one, mul_one,
      norm_neg, norm_div, norm_pow]
  rw [fderiv_annulusFlatten_sub_eq hz0 d₁ d₂]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_fderiv_cutoffFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv₁ hM₁ hz₁)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_))
  rw [hιn]
  refine (mul_le_mul_of_nonneg_right
    (norm_fderiv_cutoffFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv₂ hM₂ hz₂)
    (by positivity)).trans ?_
  by_cases hzA : τ / z ∈ A
  · rw [indicator_of_mem hzA, indicator_of_mem (show z ∈ (fun y ↦ τ / y) ⁻¹' A from hzA)]
    have hτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
    have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have h2 : ‖τ‖ / ‖z‖ ≤ 2 * ρ := by
      simpa [A, norm_div] using hzA.1
    have hsq : ‖τ‖ / ‖z‖ ^ 2 ≤ 4 * ρ ^ 2 / ‖τ‖ := by
      rw [le_div_iff₀ hτ, show ‖τ‖ / ‖z‖ ^ 2 * ‖τ‖ = (‖τ‖ / ‖z‖) ^ 2 by field_simp]
      nlinarith [div_nonneg hτ.le hz.le]
    calc 2 * B * M₂ * (‖τ‖ / ‖z‖ ^ 2) ≤ 2 * B * M₂ * (4 * ρ ^ 2 / ‖τ‖) := by gcongr
      _ = 8 * B * M₂ * ρ ^ 2 / ‖τ‖ := by ring
  · rw [indicator_of_notMem hzA, zero_mul]
    exact indicator_nonneg (fun _ _ ↦ by positivity) _

/-- For every exponent `p ≥ 1` and every measure `μ`, the `Lᵖ(μ)` norm over `U` of the term that
the cut-offs add to the derivative of the two-sided flattening, under the hypotheses of
`norm_fderiv_annulusFlatten_sub_le`, is at most `2 B M₁` times the `1 / p`-th power of the
measure of the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`, plus `8 B M₂ ρ ^ 2 / ‖τ‖` times that of its preimage
under `z ↦ τ / z`. For the cylindrical measure `‖z‖⁻² dz`, which `z ↦ τ / z` preserves, both
measures are `2 π log 2`; then the bound does not depend on `ρ` once `ρ ^ 2` is a bounded multiple
of `‖τ‖`. -/
theorem eLpNorm_fderiv_annulusFlatten_sub_le {r₁ r₂ B M₁ M₂ : ℝ} {U : Set ℂ} (hτ0 : τ ≠ 0)
    (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv₁ : DifferentiableOn ℝ v₁ (ball 0 r₁)) (hM₁ : ∀ y ∈ ball (0 : ℂ) r₁, ‖fderiv ℝ v₁ y‖ ≤ M₁)
    (hv₂ : DifferentiableOn ℝ v₂ (ball 0 r₂)) (hM₂ : ∀ y ∈ ball (0 : ℂ) r₂, ‖fderiv ℝ v₂ y‖ ≤ M₂)
    (hU : MeasurableSet U) (hU0 : ∀ z ∈ U, z ≠ 0) (hU₁ : U ⊆ ball 0 r₁)
    (hU₂ : MapsTo (fun z : ℂ ↦ τ / z) U (ball 0 r₂)) {p : ENNReal} (hp : 1 ≤ p)
    (μ : Measure ℂ) :
    eLpNorm (fun z ↦ fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)) p
        (μ.restrict U) ≤
      ENNReal.ofReal (2 * B * M₁) * μ (closedBall 0 (2 * ρ) \ ball 0 ρ) ^ (1 / p.toReal) +
        ENNReal.ofReal (8 * B * M₂ * ρ ^ 2 / ‖τ‖) *
          μ ((fun z : ℂ ↦ τ / z) ⁻¹' (closedBall 0 (2 * ρ) \ ball 0 ρ)) ^ (1 / p.toReal) := by
  set A : Set ℂ := closedBall 0 (2 * ρ) \ ball 0 ρ
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ (hU₁ hz₀))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (hU₂ hz₀))
  have hA : MeasurableSet A := measurableSet_closedBall.diff measurableSet_ball
  have hA₂ : MeasurableSet ((fun z : ℂ ↦ τ / z) ⁻¹' A) :=
    (by fun_prop : Measurable fun z : ℂ ↦ τ / z) hA
  have hι : ContinuousOn (fun z : ℂ ↦ τ / z) U := continuousOn_const.div continuousOn_id hU0
  have hDι : ContinuousOn (fun z ↦ fderiv ℝ (fun y : ℂ ↦ τ / y) z) U :=
    ((continuousOn_const.div (continuousOn_id.pow 2) fun z hz ↦
      pow_ne_zero 2 (hU0 z hz)).neg.smul continuousOn_const).congr fun z hz ↦
        (Complex.hasFDerivAt_real_const_div τ (hU0 z hz)).fderiv
  have hcont : ContinuousOn (fun z ↦
      (fderiv ℝ (cutoffFlatten χ v₁ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z) +
        (fderiv ℝ (cutoffFlatten χ v₂ ρ) (τ / z) - χ (‖τ / z‖ / ρ) • fderiv ℝ v₂ (τ / z)).comp
          (fderiv ℝ (fun y : ℂ ↦ τ / y) z)) U :=
    ((continuousOn_fderiv_cutoffFlatten_sub isOpen_ball hχ0 hχ hv₁).mono hU₁).add
      (((continuousOn_fderiv_cutoffFlatten_sub isOpen_ball hχ0 hχ hv₂).comp hι hU₂).clm_comp hDι)
  have hT : AEStronglyMeasurable (fun z ↦ fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z -
      χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z))
      (μ.restrict U) := by
    refine (hcont.aestronglyMeasurable hU).congr (ae_restrict_of_forall_mem hU fun z hz ↦ ?_)
    exact (fderiv_annulusFlatten_sub_eq (hU0 z hz)
      ((differentiableOn_cutoffFlatten hχ0 hχ hv₁).differentiableAt (isOpen_ball.mem_nhds (hU₁ hz)))
      ((differentiableOn_cutoffFlatten hχ0 hχ hv₂).differentiableAt
        (isOpen_ball.mem_nhds (hU₂ hz)))).symm
  refine (eLpNorm_mono_ae hT (g := A.indicator (fun _ ↦ 2 * B * M₁) +
    ((fun y : ℂ ↦ τ / y) ⁻¹' A).indicator (fun _ ↦ 8 * B * M₂ * ρ ^ 2 / ‖τ‖)) ?_).trans
    ((eLpNorm_add_le hp).trans (add_le_add ?_ ?_))
  · refine ae_restrict_of_forall_mem hU fun z hz ↦ ?_
    rw [Real.norm_eq_abs, Pi.add_apply]
    exact (norm_fderiv_annulusFlatten_sub_le hτ0 hρ hχ0 hχ1 hχ hB hv₁ hM₁ hv₂ hM₂ (hU0 z hz)
      (hU₁ hz) (hU₂ hz)).trans (le_abs_self _)
  · refine (eLpNorm_indicator_const_le _ p hA.nullMeasurableSet).trans ?_
    rw [Measure.restrict_apply hA, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact inter_subset_left
  · refine (eLpNorm_indicator_const_le _ p hA₂.nullMeasurableSet).trans ?_
    rw [Measure.restrict_apply hA₂, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact inter_subset_left

end Annulus

end SymplecticGeometry

end

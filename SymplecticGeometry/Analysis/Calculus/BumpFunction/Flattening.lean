/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegrableOn
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Radial
import SymplecticGeometry.Analysis.Complex.RealDeriv
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.Indicator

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
`ρ ^ (2 / p)`. For Tau Ceti's `TauCeti.complexMultHaar`, the measure `2 ‖z‖⁻² dz` (twice the
cylindrical measure `‖z‖⁻² dz`), it does not depend on `ρ`: that measure gives every annulus
`ρ ≤ ‖z‖ ≤ 2 ρ` the mass `4π log 2` (`TauCeti.complexMultHaar_setOf_norm_mem_Icc`).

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
(`annulusFlatten_eq_left`), `v₂ (τ / z)` where `‖z‖ ≤ ρ` and `2 ρ ≤ ‖τ / z‖`
(`annulusFlatten_eq_right`), and the constant `v₁ 0` where `‖z‖ ≤ ρ` and `‖τ‖ ≤ ρ ‖z‖`
(`annulusFlatten_eq_of_norm_le`), a region with a nonzero point once `‖τ‖ ≤ ρ ^ 2`
(`exists_ne_zero_norm_le_and_norm_le_mul`). It is `Cⁿ`, or differentiable, where both branches
are (`contDiffOn_annulusFlatten`, `differentiableOn_annulusFlatten`), with the derivative given by
the chain rule through `z ↦ τ / z` (`hasFDerivAt_annulusFlatten`; the derivative of `z ↦ τ / z`
is `Complex.hasFDerivAt_real_const_div`). The term that the cut-offs add to its derivative splits
into the terms of the two flattenings, the second composed with the derivative of `z ↦ τ / z`
(`fderiv_annulusFlatten_sub_eq`), and is continuous (`continuousOn_fderiv_annulusFlatten_sub`).

Pointwise, that term is at most `2 B M₁` on the annulus `ρ ≤ ‖z‖ ≤ 2 ρ` plus `2 B M₂` times the
norm `‖τ‖ / ‖z‖ ^ 2` of the derivative of `z ↦ τ / z` on its preimage
(`norm_fderiv_annulusFlatten_sub_le_indicator`). In the Euclidean norm the second part is at most
`8 B M₂ ρ ^ 2 / ‖τ‖` (`norm_fderiv_annulusFlatten_sub_le`), a factor that is unbounded as
`τ → 0` at fixed `ρ`. The cylindrical length `|dz| / ‖z‖` is invariant under `z ↦ τ / z`;
measured in it, that is multiplied by `‖z‖`, the term is at most `4 ρ B M₁` plus `4 ρ B M₂` on
the two annuli (`norm_mul_norm_fderiv_annulusFlatten_sub_le`), whatever `τ`. Both give
`Lᵖ(μ)` bounds for `p ≥ 1` and every measure `μ`, by the measures of the two annuli
(`eLpNorm_fderiv_annulusFlatten_sub_le`, `eLpNorm_norm_smul_fderiv_annulusFlatten_sub_le`); the
second is the one that does not depend on `τ`. For `μ = TauCeti.complexMultHaar`, the measure
`2 ‖z‖⁻² dz`, both annuli have mass `4π log 2`: the first by
`TauCeti.complexMultHaar_setOf_norm_mem_Icc`, and the second, the preimage of the first under
`z ↦ τ / z`, because that map preserves the measure
(`TauCeti.measurePreserving_complexMultHaar_div_left`).
This is the map on the neck of a bubble node in the pregluing of [Pardon2016], §C.6.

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
    ((eLpNorm_indicator_const_restrict_le hA.nullMeasurableSet _ p _).trans_eq ?_)
  rw [Real.eNorm_eq_ofReal (by positivity)]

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

/-- The flattening of `v : ℂ → E` at scale `ρ`, read at `τ / z`, is the constant `v 0` where
`‖τ‖ ≤ ρ ‖z‖`. -/
theorem cutoffFlatten_div_eq_of_norm_le_mul {v : ℂ → E} {z : ℂ} (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hτ : ‖τ‖ ≤ ρ * ‖z‖) : cutoffFlatten χ v ρ (τ / z) = v 0 :=
  cutoffFlatten_eq_of_norm_le hχ0
    (by rw [norm_div]; exact div_le_of_le_mul₀ (norm_nonneg _) hρ.le hτ)

/-- The two-sided flattening agrees with `v₁` where `2 ρ ≤ ‖z‖` and `‖τ‖ ≤ ρ ‖z‖`. -/
theorem annulusFlatten_eq_left (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) {z : ℂ} (hz : 2 * ρ ≤ ‖z‖) (hτ : ‖τ‖ ≤ ρ * ‖z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₁ z := by
  simp only [annulusFlatten_def]
  rw [cutoffFlatten_eq_of_two_mul_le_norm hρ hχ1 hz,
    cutoffFlatten_div_eq_of_norm_le_mul hρ hχ0 hτ, sub_self, add_zero]

/-- When the two maps agree at `0`, the two-sided flattening agrees with `v₂ (τ / z)` where
`‖z‖ ≤ ρ` and `2 ρ ≤ ‖τ / z‖`. For `τ ≠ 0` this is the region of `annulusFlatten_eq_left` read in
the coordinate `τ / z`. -/
theorem annulusFlatten_eq_right (h0 : v₁ 0 = v₂ 0) (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ1 : ∀ t, 2 ≤ t → χ t = 1) {z : ℂ} (hz : ‖z‖ ≤ ρ) (hτz : 2 * ρ ≤ ‖τ / z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₂ (τ / z) := by
  simp only [annulusFlatten_def]
  rw [cutoffFlatten_eq_of_norm_le hχ0 hz, cutoffFlatten_eq_of_two_mul_le_norm hρ hχ1 hτz, h0,
    add_sub_cancel]

/-- The two-sided flattening is the constant `v₁ 0` where `‖z‖ ≤ ρ` and `‖τ‖ ≤ ρ ‖z‖`. -/
theorem annulusFlatten_eq_of_norm_le (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0) {z : ℂ}
    (hz : ‖z‖ ≤ ρ) (hτ : ‖τ‖ ≤ ρ * ‖z‖) :
    annulusFlatten χ v₁ v₂ τ ρ z = v₁ 0 := by
  simp only [annulusFlatten_def]
  rw [cutoffFlatten_eq_of_norm_le hχ0 hz, cutoffFlatten_div_eq_of_norm_le_mul hρ hχ0 hτ,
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

/-- At a nonzero point `z` where the flattening of `v₁` is differentiable at `z` and that of `v₂`
at `τ / z`, the derivative of the two-sided flattening is the derivative of the first plus that
of the second composed with multiplication by `-(τ / z ^ 2)`, the derivative of `z ↦ τ / z`. -/
theorem hasFDerivAt_annulusFlatten {z : ℂ} (hz0 : z ≠ 0)
    (d₁ : DifferentiableAt ℝ (cutoffFlatten χ v₁ ρ) z)
    (d₂ : DifferentiableAt ℝ (cutoffFlatten χ v₂ ρ) (τ / z)) :
    HasFDerivAt (annulusFlatten χ v₁ v₂ τ ρ)
      (fderiv ℝ (cutoffFlatten χ v₁ ρ) z +
        (fderiv ℝ (cutoffFlatten χ v₂ ρ) (τ / z)).comp (-(τ / z ^ 2) • (1 : ℂ →L[ℝ] ℂ))) z := by
  rw [annulusFlatten_def]
  exact d₁.hasFDerivAt.add
    ((d₂.hasFDerivAt.comp z (Complex.hasFDerivAt_real_const_div τ hz0)).sub_const _)

/-- The two-sided flattening is differentiable on every set `U` of nonzero points on which `v₁` is
differentiable and whose image under `z ↦ τ / z` is a set on which `v₂` is differentiable, when
`χ` is `C¹` and vanishes on `(-∞, 1]`. -/
theorem differentiableOn_annulusFlatten {U : Set ℂ} (hχ0 : ∀ t ≤ 1, χ t = 0)
    (hχ : ContDiff ℝ 1 χ) (hU : ∀ z ∈ U, z ≠ 0) (hv₁ : DifferentiableOn ℝ v₁ U)
    (hv₂ : DifferentiableOn ℝ v₂ ((fun z ↦ τ / z) '' U)) :
    DifferentiableOn ℝ (annulusFlatten χ v₁ v₂ τ ρ) U := by
  have hι : DifferentiableOn ℝ (fun z : ℂ ↦ τ / z) U := fun z hz ↦
    (Complex.hasFDerivAt_real_const_div τ (hU z hz)).differentiableAt.differentiableWithinAt
  rw [annulusFlatten_def]
  exact (differentiableOn_cutoffFlatten hχ0 hχ hv₁).add
    (((differentiableOn_cutoffFlatten hχ0 hχ hv₂).comp hι (mapsTo_image _ _)).sub
      (differentiableOn_const _))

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
  rw [(hasFDerivAt_annulusFlatten hz0 d₁ d₂).fderiv,
    ← (Complex.hasFDerivAt_real_const_div τ hz0).fderiv, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.smul_comp]
  abel

/-- Let `U` be a set of nonzero points of an open set `s₁` on which `v₁` is differentiable, that
`z ↦ τ / z` maps into an open set `s₂` on which `v₂` is differentiable, and let `χ` be a `C¹`
cut-off vanishing on `(-∞, 1]`. Then the term that the cut-offs add to the derivative of the
two-sided flattening is continuous on `U`. -/
theorem continuousOn_fderiv_annulusFlatten_sub {s₁ s₂ U : Set ℂ} (hs₁ : IsOpen s₁)
    (hs₂ : IsOpen s₂) (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ : ContDiff ℝ 1 χ)
    (hv₁ : DifferentiableOn ℝ v₁ s₁) (hv₂ : DifferentiableOn ℝ v₂ s₂) (hU0 : ∀ z ∈ U, z ≠ 0)
    (hU₁ : U ⊆ s₁) (hU₂ : MapsTo (fun z : ℂ ↦ τ / z) U s₂) :
    ContinuousOn (fun z ↦ fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z -
        χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
          χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)) U := by
  have hι : ContinuousOn (fun z : ℂ ↦ τ / z) U := continuousOn_const.div continuousOn_id hU0
  have hcont := ((continuousOn_fderiv_cutoffFlatten_sub (ρ := ρ) hs₁ hχ0 hχ hv₁).mono hU₁).add
    (((continuousOn_fderiv_cutoffFlatten_sub (ρ := ρ) hs₂ hχ0 hχ hv₂).comp hι hU₂).clm_comp
      ((Complex.continuousOn_fderiv_real_const_div τ).mono fun z hz ↦ hU0 z hz))
  refine hcont.congr fun z hz ↦ fderiv_annulusFlatten_sub_eq (hU0 z hz) ?_ ?_
  · exact (differentiableOn_cutoffFlatten hχ0 hχ hv₁).differentiableAt (hs₁.mem_nhds (hU₁ hz))
  · exact (differentiableOn_cutoffFlatten hχ0 hχ hv₂).differentiableAt (hs₂.mem_nhds (hU₂ hz))

/-- Let `v₁` be differentiable on `ball 0 r₁` with `‖fderiv ℝ v₁‖ ≤ M₁` and `v₂` on `ball 0 r₂`
with `‖fderiv ℝ v₂‖ ≤ M₂`, let `χ` be a `C¹` cut-off with `|χ'| ≤ B`, and let `z ≠ 0` lie in
`ball 0 r₁` with `τ / z ∈ ball 0 r₂`. The term that the cut-offs add to the derivative of the
two-sided flattening at `z` has norm at most `2 B M₁` if `ρ ≤ ‖z‖ ≤ 2 ρ` (and `0` otherwise), plus
`2 B M₂ · ‖τ‖ / ‖z‖ ^ 2` if `ρ ≤ ‖τ / z‖ ≤ 2 ρ` (and `0` otherwise); `‖τ‖ / ‖z‖ ^ 2` is the norm of
the derivative of `z ↦ τ / z`. -/
theorem norm_fderiv_annulusFlatten_sub_le_indicator {r₁ r₂ B M₁ M₂ : ℝ} (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv₁ : DifferentiableOn ℝ v₁ (ball 0 r₁)) (hM₁ : ∀ y ∈ ball (0 : ℂ) r₁, ‖fderiv ℝ v₁ y‖ ≤ M₁)
    (hv₂ : DifferentiableOn ℝ v₂ (ball 0 r₂)) (hM₂ : ∀ y ∈ ball (0 : ℂ) r₂, ‖fderiv ℝ v₂ y‖ ≤ M₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz₁ : z ∈ ball 0 r₁) (hz₂ : τ / z ∈ ball 0 r₂) :
    ‖fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)‖ ≤
      (closedBall 0 (2 * ρ) \ ball 0 ρ).indicator (fun _ ↦ 2 * B * M₁) z +
        (closedBall 0 (2 * ρ) \ ball 0 ρ).indicator (fun _ ↦ 2 * B * M₂) (τ / z) *
          (‖τ‖ / ‖z‖ ^ 2) := by
  rw [fderiv_annulusFlatten_sub_eq hz0
    ((differentiableOn_cutoffFlatten hχ0 hχ hv₁).differentiableAt (isOpen_ball.mem_nhds hz₁))
    ((differentiableOn_cutoffFlatten hχ0 hχ hv₂).differentiableAt (isOpen_ball.mem_nhds hz₂)),
    ← Complex.norm_fderiv_real_const_div τ hz0]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_fderiv_cutoffFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv₁ hM₁ hz₁)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_fderiv_cutoffFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv₂ hM₂ hz₂)
      (norm_nonneg _))))

/-- Under the hypotheses of `norm_fderiv_annulusFlatten_sub_le_indicator` and `τ ≠ 0`, the term
that the cut-offs add to the derivative of the two-sided flattening at `z` has Euclidean norm at
most `2 B M₁` if `ρ ≤ ‖z‖ ≤ 2 ρ`, plus `8 B M₂ ρ ^ 2 / ‖τ‖` if `ρ ≤ ‖τ / z‖ ≤ 2 ρ`, each part being
`0` off its annulus. The factor `4 ρ ^ 2 / ‖τ‖` bounds the norm `‖τ‖ / ‖z‖ ^ 2` of the derivative
of `z ↦ τ / z` on the second annulus; it is not bounded as `τ → 0`. -/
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
  refine (norm_fderiv_annulusFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB hv₁ hM₁ hv₂ hM₂ hz0 hz₁
    hz₂).trans (add_le_add le_rfl ?_)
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

/-- Under the hypotheses of `norm_fderiv_annulusFlatten_sub_le_indicator`, the term that the
cut-offs add to the derivative of the two-sided flattening at `z`, measured in the cylindrical
metric `|dz| / ‖z‖`, that is multiplied by `‖z‖`, has norm at most `4 ρ B M₁` if
`ρ ≤ ‖z‖ ≤ 2 ρ`, plus `4 ρ B M₂` if `ρ ≤ ‖τ / z‖ ≤ 2 ρ`, each part being `0` off its annulus. This
bound does not depend on `τ`. -/
theorem norm_mul_norm_fderiv_annulusFlatten_sub_le {r₁ r₂ B M₁ M₂ : ℝ} (hρ : 0 < ρ)
    (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv₁ : DifferentiableOn ℝ v₁ (ball 0 r₁)) (hM₁ : ∀ y ∈ ball (0 : ℂ) r₁, ‖fderiv ℝ v₁ y‖ ≤ M₁)
    (hv₂ : DifferentiableOn ℝ v₂ (ball 0 r₂)) (hM₂ : ∀ y ∈ ball (0 : ℂ) r₂, ‖fderiv ℝ v₂ y‖ ≤ M₂)
    {z : ℂ} (hz0 : z ≠ 0) (hz₁ : z ∈ ball 0 r₁) (hz₂ : τ / z ∈ ball 0 r₂) :
    ‖z‖ * ‖fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z - χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
        χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z)‖ ≤
      (closedBall 0 (2 * ρ) \ ball 0 ρ).indicator (fun _ ↦ 4 * ρ * B * M₁) z +
        ((fun y : ℂ ↦ τ / y) ⁻¹' (closedBall 0 (2 * ρ) \ ball 0 ρ)).indicator
          (fun _ ↦ 4 * ρ * B * M₂) z := by
  set A : Set ℂ := closedBall 0 (2 * ρ) \ ball 0 ρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ hz₁)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ hz₂)
  have hz : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine (mul_le_mul_of_nonneg_left (norm_fderiv_annulusFlatten_sub_le_indicator hρ hχ0 hχ1 hχ hB
    hv₁ hM₁ hv₂ hM₂ hz0 hz₁ hz₂) hz.le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA, indicator_of_mem hzA]
      have h2 : ‖z‖ ≤ 2 * ρ := by simpa [A] using hzA.1
      calc ‖z‖ * (2 * B * M₁) ≤ 2 * ρ * (2 * B * M₁) := by gcongr
        _ = 4 * ρ * B * M₁ := by ring
    · rw [indicator_of_notMem hzA, indicator_of_notMem hzA, mul_zero]
  · by_cases hzA : τ / z ∈ A
    · rw [indicator_of_mem hzA, indicator_of_mem (show z ∈ (fun y ↦ τ / y) ⁻¹' A from hzA)]
      have h2 : ‖τ‖ / ‖z‖ ≤ 2 * ρ := by simpa [A, norm_div] using hzA.1
      calc ‖z‖ * (2 * B * M₂ * (‖τ‖ / ‖z‖ ^ 2)) = 2 * B * M₂ * (‖τ‖ / ‖z‖) := by
            field_simp
        _ ≤ 2 * B * M₂ * (2 * ρ) := by gcongr
        _ = 4 * ρ * B * M₂ := by ring
    · rw [indicator_of_notMem hzA, zero_mul, mul_zero]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _

/-- For every exponent `p ≥ 1` and every measure `μ`, the `Lᵖ(μ)` norm over `U` of the term that
the cut-offs add to the derivative of the two-sided flattening, in the Euclidean norm and under
the hypotheses of `norm_fderiv_annulusFlatten_sub_le`, is at most `2 B M₁` times the `1 / p`-th
power of the measure of the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`, plus `8 B M₂ ρ ^ 2 / ‖τ‖` times that
of its preimage under `z ↦ τ / z`. The second factor is not bounded as `τ → 0` at fixed `ρ`; see
`eLpNorm_norm_smul_fderiv_annulusFlatten_sub_le` for a bound that does not depend on `τ`. -/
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
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ (hU₁ hz₀))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (hU₂ hz₀))
  have hA : MeasurableSet (closedBall (0 : ℂ) (2 * ρ) \ ball 0 ρ) :=
    measurableSet_closedBall.diff measurableSet_ball
  exact eLpNorm_restrict_le_of_norm_le_indicator_add
    ((continuousOn_fderiv_annulusFlatten_sub isOpen_ball isOpen_ball hχ0 hχ hv₁ hv₂ hU0 hU₁
      hU₂).aestronglyMeasurable hU) hA ((by fun_prop : Measurable fun z : ℂ ↦ τ / z) hA)
    (by positivity) (by positivity) hp (ae_restrict_of_forall_mem hU fun z hz ↦
      norm_fderiv_annulusFlatten_sub_le hτ0 hρ hχ0 hχ1 hχ hB hv₁ hM₁ hv₂ hM₂ (hU0 z hz) (hU₁ hz)
        (hU₂ hz))

/-- For every exponent `p ≥ 1` and every measure `μ`, the `Lᵖ(μ)` norm over `U` of the term that
the cut-offs add to the derivative of the two-sided flattening, measured in the cylindrical metric
`|dz| / ‖z‖` (that is, multiplied by `‖z‖`) and under the hypotheses of
`eLpNorm_fderiv_annulusFlatten_sub_le` other than `τ ≠ 0`, is at most `4 ρ B M₁` times the
`1 / p`-th power of the measure of the closed annulus `ρ ≤ ‖z‖ ≤ 2 ρ`, plus `4 ρ B M₂` times that
of its preimage under `z ↦ τ / z`. The factors do not depend on `τ`. -/
theorem eLpNorm_norm_smul_fderiv_annulusFlatten_sub_le {r₁ r₂ B M₁ M₂ : ℝ} {U : Set ℂ}
    (hρ : 0 < ρ) (hχ0 : ∀ t ≤ 1, χ t = 0) (hχ1 : ∀ t, 2 ≤ t → χ t = 1) (hχ : ContDiff ℝ 1 χ)
    (hB : ∀ t, |deriv χ t| ≤ B)
    (hv₁ : DifferentiableOn ℝ v₁ (ball 0 r₁)) (hM₁ : ∀ y ∈ ball (0 : ℂ) r₁, ‖fderiv ℝ v₁ y‖ ≤ M₁)
    (hv₂ : DifferentiableOn ℝ v₂ (ball 0 r₂)) (hM₂ : ∀ y ∈ ball (0 : ℂ) r₂, ‖fderiv ℝ v₂ y‖ ≤ M₂)
    (hU : MeasurableSet U) (hU0 : ∀ z ∈ U, z ≠ 0) (hU₁ : U ⊆ ball 0 r₁)
    (hU₂ : MapsTo (fun z : ℂ ↦ τ / z) U (ball 0 r₂)) {p : ENNReal} (hp : 1 ≤ p)
    (μ : Measure ℂ) :
    eLpNorm (fun z ↦ ‖z‖ • (fderiv ℝ (annulusFlatten χ v₁ v₂ τ ρ) z -
        χ (‖z‖ / ρ) • fderiv ℝ v₁ z -
          χ (‖τ / z‖ / ρ) • (fderiv ℝ v₂ (τ / z)).comp (fderiv ℝ (fun y : ℂ ↦ τ / y) z))) p
        (μ.restrict U) ≤
      ENNReal.ofReal (4 * ρ * B * M₁) * μ (closedBall 0 (2 * ρ) \ ball 0 ρ) ^ (1 / p.toReal) +
        ENNReal.ofReal (4 * ρ * B * M₂) *
          μ ((fun z : ℂ ↦ τ / z) ⁻¹' (closedBall 0 (2 * ρ) \ ball 0 ρ)) ^ (1 / p.toReal) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · simp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ _ (hU₁ hz₀))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (hU₂ hz₀))
  have hA : MeasurableSet (closedBall (0 : ℂ) (2 * ρ) \ ball 0 ρ) :=
    measurableSet_closedBall.diff measurableSet_ball
  exact eLpNorm_restrict_le_of_norm_le_indicator_add
    ((continuous_norm.continuousOn.smul (continuousOn_fderiv_annulusFlatten_sub isOpen_ball
      isOpen_ball hχ0 hχ hv₁ hv₂ hU0 hU₁ hU₂)).aestronglyMeasurable hU) hA
    ((by fun_prop : Measurable fun z : ℂ ↦ τ / z) hA) (by positivity) (by positivity) hp
    (ae_restrict_of_forall_mem hU fun z hz ↦ by
      rw [norm_smul, norm_norm]
      exact norm_mul_norm_fderiv_annulusFlatten_sub_le hρ hχ0 hχ1 hχ hB hv₁ hM₁ hv₂ hM₂
        (hU0 z hz) (hU₁ hz) (hU₂ hz))

end Annulus

end SymplecticGeometry

end

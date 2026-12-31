/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalAverage
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The `Lᵖ` Poincaré inequality on an interval

For a map `g : ℝ → E` into a real Banach space that is absolutely continuous on `[a, b]`, with
derivative `g'` almost everywhere, the deviation of `g` from its mean over `(a, b]` is bounded in
every `Lᵖ` norm, `1 ≤ p ≤ ∞`, by the derivative:
`‖g - ⨍_{(a, b]} g‖_{Lᵖ(a, b)} ≤ (b - a) ‖g'‖_{Lᵖ(a, b)}`.

The argument is the elementary one. Any two values of `g` on `[a, b]` differ by at most
`∫_a^b ‖g'‖`, by the fundamental theorem of calculus, so `g` deviates from its mean by at most this
much (Tau Ceti's `TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le`). Hölder's inequality on
the interval, of length `b - a`, then bounds the `Lᵖ` norm of the deviation by
`(b - a) ^ (1 / p)` times this bound, and the `L¹` norm of `g'` by `(b - a) ^ (1 - 1 / p)` times
its `Lᵖ` norm.

No periodicity is needed. For a `1`-periodic map, the interval `[0, 1]` is a period, and the mean
is then the zero Fourier mode `∫₀¹ g`, which is the form of
`AbsolutelyContinuousOnInterval.eLpNorm_sub_integral_le_eLpNorm_of_ae_hasDerivAt`: it is the
Poincaré inequality on the circle `ℝ / ℤ` with constant `1`, applied on each circle `{s} × S¹`
of a cylinder, as Tau Ceti's `TauCeti.StripSobolev.sliceAverage` reads functions on it.

## Main results

* `AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_of_ae_hasDerivAt`: two values of
  `g` on `[a, b]` differ by at most `∫_a^b ‖g'‖`.
* `AbsolutelyContinuousOnInterval.eLpNorm_sub_setAverage_le_eLpNorm_of_ae_hasDerivAt`: the
  Poincaré inequality on `(a, b]` in `Lᵖ`, `1 ≤ p ≤ ∞`, with constant `b - a`.
* `AbsolutelyContinuousOnInterval.eLpNorm_sub_integral_le_eLpNorm_of_ae_hasDerivAt`: its form
  on `(0, 1]`, with constant `1` and the mean written `∫₀¹ g`.

The first result is the Banach space form, for a supplied derivative, of Tau Ceti's
`AbsolutelyContinuousOnInterval.norm_sub_le_integral_norm_deriv_of_mem`, which is stated in
finite dimension for `deriv g`, and its proof follows that one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §C.6:
  the weights on the necks of glued domains, for whose bound the library applies this inequality
  on each circle.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace AbsolutelyContinuousOnInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {g g' : ℝ → E} {a b : ℝ}

/-- Two values on `[a, b]` of a map that is absolutely continuous on `[a, b]`, with derivative
`g'` almost everywhere there, differ by at most `∫_a^b ‖g'‖`. -/
theorem norm_sub_le_integral_norm_of_ae_hasDerivAt (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a b) : ‖g v - g u‖ ≤ ∫ t in a..b, ‖g' t‖ := by
  wlog huv : u ≤ v generalizing u v
  · rw [norm_sub_rev]
    exact this hv hu (le_of_not_ge huv)
  have hsub : uIcc u v ⊆ uIcc a b := uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv)
  have hsub' : uIoc u v ⊆ uIoc a b := by
    rw [uIoc_of_le huv, uIoc_of_le (hu.1.trans (huv.trans hv.2))]
    exact Ioc_subset_Ioc hu.1 hv.2
  have hguv : ∀ᵐ t, t ∈ uIoc u v → HasDerivAt g (g' t) t :=
    hg'.mono fun t ht hmem ↦ ht (hsub' hmem)
  rw [← (hg.mono hsub).integral_eq_sub_of_ae_hasDerivAt hguv]
  exact (intervalIntegral.norm_integral_le_integral_norm huv).trans
    (intervalIntegral.integral_mono_interval hu.1 huv hv.2 (.of_forall fun _ ↦ norm_nonneg _)
      (hg.intervalIntegrable_of_ae_hasDerivAt hg').norm)

/-- **The `Lᵖ` Poincaré inequality on an interval.** A map `g` into a real Banach space that is
absolutely continuous on `[a, b]`, with derivative `g'` almost everywhere there, deviates from its
mean over `(a, b]` by at most `b - a` times `g'` in `Lᵖ(a, b)`, for every `1 ≤ p ≤ ∞`:
`‖g - ⨍_{(a, b]} g‖_{Lᵖ(a, b)} ≤ (b - a) ‖g'‖_{Lᵖ(a, b)}`. -/
theorem eLpNorm_sub_setAverage_le_eLpNorm_of_ae_hasDerivAt
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt g (g' t) t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ g t - ⨍ x in Ioc a b, g x) p (volume.restrict (Ioc a b)) ≤
      ENNReal.ofReal (b - a) * eLpNorm g' p (volume.restrict (Ioc a b)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioc_eq_empty_of_le hba]
  set μ := volume.restrict (Ioc a b)
  have hμ : μ univ = ENNReal.ofReal (b - a) := by simp [μ]
  have hμ0 : μ univ ≠ 0 := by simpa [hμ] using hab
  have hμtop : μ univ ≠ ∞ := by simp [hμ]
  have hcont : ContinuousOn g (Ioc a b) :=
    hg.continuousOn.mono (Ioc_subset_Icc_self.trans Icc_subset_uIcc)
  have hgm : AEStronglyMeasurable g μ := hcont.aestronglyMeasurable measurableSet_Ioc
  have hint : IntervalIntegrable g' volume a b := hg.intervalIntegrable_of_ae_hasDerivAt hg'
  have hint' : Integrable g' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hint
  -- The deviation from the mean is at most `∫_a^b ‖g'‖` everywhere, so in `L^∞`.
  have htop : eLpNorm (fun t ↦ g t - ⨍ x in Ioc a b, g x) ∞ μ ≤
      ENNReal.ofReal (∫ t in a..b, ‖g' t‖) := by
    refine TauCeti.eLpNorm_top_sub_setAverage_le_of_ae_dist_le ?_ hgm subset_rfl
      (by simpa [μ] using hab) (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [dist_eq_norm, norm_sub_rev]
    exact hg.norm_sub_le_integral_norm_of_ae_hasDerivAt hg' (Ioc_subset_Icc_self hx)
      (Ioc_subset_Icc_self hy)
  -- `∫_a^b ‖g'‖` is the `L¹` norm of `g'` on the interval.
  have hone : ENNReal.ofReal (∫ t in a..b, ‖g' t‖) = eLpNorm g' 1 μ := by
    rw [intervalIntegral.integral_of_le hab.le, ofReal_integral_norm_eq_lintegral_eNorm hint',
      eLpNorm_one_eq_lintegral_eNorm]
    exact hint'.aestronglyMeasurable
  calc eLpNorm (fun t ↦ g t - ⨍ x in Ioc a b, g x) p μ
      ≤ eLpNorm (fun t ↦ g t - ⨍ x in Ioc a b, g x) ∞ μ * μ univ ^ (1 / p.toReal) := by
        have hm : AEStronglyMeasurable (fun t ↦ g t - ⨍ x in Ioc a b, g x) μ :=
          hgm.sub aestronglyMeasurable_const
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top hm
    _ ≤ eLpNorm g' p μ * μ univ ^ (1 - 1 / p.toReal) * μ univ ^ (1 / p.toReal) := by
        gcongr
        refine htop.trans ?_
        rw [hone]
        simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hint'.aestronglyMeasurable
    _ = ENNReal.ofReal (b - a) * eLpNorm g' p μ := by
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hμ0 hμtop, sub_add_cancel, ENNReal.rpow_one, hμ,
          mul_comm]

/-- **The `Lᵖ` Poincaré inequality on a period.** A map `g` into a real Banach space that is
absolutely continuous on `[0, 1]`, with derivative `g'` almost everywhere there, deviates from
its integral `∫₀¹ g` by at most `g'` in `Lᵖ(0, 1)`, for every `1 ≤ p ≤ ∞`. For a `1`-periodic `g`,
this is the Poincaré inequality on the circle `ℝ / ℤ` with constant `1`. -/
theorem eLpNorm_sub_integral_le_eLpNorm_of_ae_hasDerivAt
    (hg : AbsolutelyContinuousOnInterval g 0 1)
    (hg' : ∀ᵐ t, t ∈ uIoc 0 1 → HasDerivAt g (g' t) t) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun t ↦ g t - ∫ x in (0 : ℝ)..1, g x) p (volume.restrict (Ioc 0 1)) ≤
      eLpNorm g' p (volume.restrict (Ioc 0 1)) := by
  have h := hg.eLpNorm_sub_setAverage_le_eLpNorm_of_ae_hasDerivAt hg' hp
  have hmean := interval_average_eq g 0 1
  rw [uIoc_of_le zero_le_one] at hmean
  rwa [hmean, sub_zero, inv_one, one_smul,
    ENNReal.ofReal_one, one_mul] at h

end AbsolutelyContinuousOnInterval

end

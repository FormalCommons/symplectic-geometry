/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import SymplecticGeometry.Analysis.Sobolev.Cylinder.AnchoredNorm
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.SMul
import SymplecticGeometry.MeasureTheory.Integral.TranslationKernel
import SymplecticGeometry.Analysis.Sobolev.Strip.SliceAverage
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.Lp.AverageProduct
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentially weighted Hardy bounds on a half-line, an interval, a neck and a cylinder end

For a rate `δ > 0`, an exponent `1 ≤ p ≤ ∞` and a map `f : ℝ → E` into a finite-dimensional real
normed space, absolutely continuous on compact intervals, or into a complete one and `C¹`, the
weighted `Lᵖ` norm of `f` minus its value at an end is bounded by `δ⁻¹` times the weighted `Lᵖ`
norm of its derivative. These are the one-dimensional bounds behind the weighted norms on the ends
and necks of a glued cylinder. On an end `[0, ∞) × S¹`, read on `[0, ∞) × [0, 1]` with the measure
`cylinderEndMeasure`, they give the same bound for a `C¹` map `ξ : ℝ × ℝ → E` and its derivative
`∂s ξ = fderiv ℝ ξ (s, t) (1, 0)`.

## Main results

* `SymplecticGeometry.eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le`: on any set `S ⊆ ℝ`, the
  kernel `1_{s ≤ u} e^{-δ (u - s)}` acts on `ℝ≥0∞`-valued functions with the weight `e^{δ s}` with
  norm at most `δ⁻¹` in `Lᵖ(S)`; `…_Iic_le` is its mirror.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_right_le`: on `[a, b]`,
  `‖e^{δ s} (f - f b)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ s} f'‖_{Lᵖ[a, b]}`, with a constant independent of
  `b - a`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_left_le`: the mirror bound towards `a`,
  `‖e^{δ (b - s)} (f - f a)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ (b - s)} f'‖_{Lᵖ[a, b]}`.
* `SymplecticGeometry.eLpNorm_neckWeight_smul_sub_le`: on a neck `[0, L]`, the bound towards the
  middle, `‖w(s) (f s - f (L / 2))‖_{Lʳ[0, L]} ≤ 2 δ⁻¹ ‖w(s) f'‖_{Lʳ[0, L]}` for the weight
  `w = SymplecticGeometry.neckWeight δ L`, with a constant independent of `L`.
* `SymplecticGeometry.eLpNorm_neckWeight_smul_sliceAverage_sub_neckMean_le`: on the neck
  `[0, L] × [0, 1]`, for a `C¹` map `ξ` with circle means `m s = ∫₀¹ ξ (s, t) dt`,
  `‖w(s) (m s - m (L / 2))‖_{Lʳ} ≤ 2 δ⁻¹ ‖w(s) ∂s ξ‖_{Lʳ}` for the weight
  `w = SymplecticGeometry.neckWeight δ L`, with a constant independent of `L`.
* `SymplecticGeometry.eLpNorm_smul_sub_sliceAverage_le`: Poincaré's inequality on each circle,
  `‖w(s) (ξ - m s)‖_{Lʳ} ≤ ‖w(s) ∂t ξ‖_{Lʳ}` with `∂t ξ = fderiv ℝ ξ (s, t) (0, 1)`, for any
  measurable weight `w` of `s` alone and any measure in `s`, such as that of a neck.
* `SymplecticGeometry.eLpNorm_neckWeight_smul_sub_neckMean_le`: the Hardy bound on the neck,
  `‖w(s) (ξ - m (L / 2))‖_{Lʳ} ≤ 2 δ⁻¹ ‖w(s) ∂s ξ‖_{Lʳ} + ‖w(s) ∂t ξ‖_{Lʳ}`, with constants
  independent of `L`.
* `SymplecticGeometry.tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top`: if
  `e^{δ s} f'(s)` is in `Lᵖ[a, ∞)`, then `f` has a limit at `∞`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_lim_le`: if `f → c` at `∞`, then
  `‖e^{δ s} (f - c)‖_{Lᵖ[a, ∞)} ≤ δ⁻¹ ‖e^{δ s} f'‖_{Lᵖ[a, ∞)}`; it and its `C¹` form
  `…_of_contDiffOn` follow from `…_of_eNorm_sub_le`, which assumes only the pointwise bound
  `‖f s - c‖ₑ ≤ ∫⁻_{[s, ∞)} ‖f'‖ₑ`.
* `eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn`: that pointwise bound for a map that is `C¹`
  on `[s, ∞)` and tends to `c`, in any normed space.
* `SymplecticGeometry.tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top_of_contDiffOn`: the
  existence of the limit at `∞` for a `C¹` map into a complete space.
* `SymplecticGeometry.ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top`: if
  `e^{δ s} ∂s ξ` is in `Lʳ` of the end, then for almost every `t ∈ [0, 1]` the line
  `s ↦ ξ (s, t)` has the limit `ξ∞ t = ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds` at `∞`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_cylinderEnd_le`: on the end,
  `‖e^{δ s} (ξ - ξ∞)‖_r ≤ δ⁻¹ ‖e^{δ s} ∂s ξ‖_r`, for every `1 ≤ r ≤ ∞`;
  `…_of_ae_tendsto` gives the same bound for any `c` that is the limit of almost every line.

## Method

By the fundamental theorem of calculus, `e^{δ s} ‖f(s) - f(b)‖ ≤ ∫ k(s, u) e^{δ u} ‖f'(u)‖ du`
with `k(s, u) = 1_{s ≤ u} e^{-δ (u - s)}`, a kernel of the form `h (u - s)` with `∫ h = δ⁻¹`, so
Schur's test, as `MeasureTheory.eLpNorm_setLIntegral_comp_sub_mul_le`, gives the constant `δ⁻¹`
on every restriction of Lebesgue measure. The bound for `f` minus its value at an end is the
weighted form of Hardy's inequality for the tail `∫ₛ^∞ f'` ([HardyLittlewoodPolya1934],
Theorem 330, which Tau Ceti's Hardy files cite), after the change of variables `t = e^{s}`; the
proof here does not pass through it. The proofs of `eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le`
and of its mirror adapt that of Tau Ceti's `TauCeti.eLpNorm_rpow_mul_setLIntegral_Ici_multHaar_le`
to the additive variable `s = log t`: the same indicator kernel, moved into the integral in the
same way, and Schur's test.

Absolutely continuous maps satisfy the fundamental theorem of calculus only in finite dimension;
`C¹` maps satisfy it in any complete space, and the bound `‖f b - f a‖ₑ ≤ ∫⁻_{[a, b]} ‖f'‖ₑ` in
any normed space (`eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc`). The cylinder-end results
use the lines `s ↦ ξ (s, t)` of a `C¹` map, so they hold in every complete space. The proof of
`eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn` adapts that of Tau Ceti's
`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop` from absolutely continuous to `C¹` maps:
the same passage to the limit in the bound on `[x, b]`.

The limit at `∞` exists because `f'` is integrable on `[a, ∞)`, by Hölder's inequality for
`e^{δ s} f'(s)` in `Lᵖ` and `e^{-δ s}` in `Lᵖ'`, `p'` the conjugate exponent.

On the neck, the circle mean `m` is `C¹` with `m' (s) = ∫₀¹ ∂s ξ (s, t) dt`, by differentiation
under the integral sign. The bound towards the middle of `[0, L]` comes from the two interval
bounds above, on `[0, L/2]` and on `[L/2, L]`, where the neck weight is `e^{δ s}` and
`e^{δ (L - s)}`: the measure of `[0, L]` is at most the sum of those of the halves, whence the
factor `2`. Applied to `m`, it bounds the weighted norm of `m - m (L / 2)` on `[0, L]` by
`2 δ⁻¹` times that of `m'`. A function of `s` alone has the same norm on the neck as on
`[0, L]`, and averaging over the circle does not increase the `Lʳ` norm (Tau Ceti's
`MeasureTheory.eLpNorm_integral_prod_left_le`), which compares the norm of `m'` with that of
`∂s ξ`.

A weight of `s` alone is constant on each circle, so the distance of `ξ` from its circle mean is
bounded by Tau Ceti's Poincaré–Wirtinger inequality on `(0, 1)`,
`TauCeti.HasWeakLineDerivOn.eLpNorm_sub_setAverage_le`, whose constant is the length `1`; the
`Lʳ` norm on the product is the `Lʳ` norm over `s` of the norms on the circles, by Tau Ceti's
`TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm`. Splitting `ξ - m (L / 2)` into `ξ - m s` and
`m s - m (L / 2)` gives the Hardy bound on the neck.

On the end of the cylinder, the `Lʳ` norm over the product `[0, ∞) × [0, 1]` is the `Lʳ` norm over
`t` of the norms of the lines, by Tau Ceti's `TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left`, for
every exponent; the half-line bound on each line, integrated over `t`, gives the bound.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6
* [G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  1934][HardyLittlewoodPolya1934], Theorem 330
-/

public section

open Set Filter Topology Real
open scoped ENNReal

namespace SymplecticGeometry

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Schur's bound for the kernel `1_{s ≤ u} e^{-δ (u - s)}`: on any set `S`,
`s ↦ e^{δ s} ∫⁻_{S ∩ [s, ∞)} g` has `Lᵖ(S)` norm at most `δ⁻¹ ‖e^{δ u} g u‖_{Lᵖ(S)}`. -/
theorem eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le {δ : ℝ} (hδ : 0 < δ) {S : Set ℝ}
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict S)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ ENNReal.ofReal (rexp (δ * s)) * ∫⁻ u in S ∩ Ici s, g u) p
        (volume.restrict S) ≤
      ENNReal.ofReal δ⁻¹ * eLpNorm (fun u ↦ ENNReal.ofReal (rexp (δ * u)) * g u) p
        (volume.restrict S) := by
  set h : ℝ → ℝ≥0∞ := (Ici 0).indicator fun t ↦ ENNReal.ofReal (rexp (-δ * t))
  have hh : Measurable h := (by fun_prop : Measurable fun t ↦
    ENNReal.ofReal (rexp (-δ * t))).indicator measurableSet_Ici
  have key := eLpNorm_setLIntegral_comp_sub_mul_le hh
    ((by fun_prop : Measurable fun u ↦ ENNReal.ofReal (rexp (δ * u))).aemeasurable.mul hg) hp
  rw [lintegral_indicator measurableSet_Ici, ← setLIntegral_congr Ioi_ae_eq_Ici,
    TauCeti.lintegral_Ioi_ofReal_exp_neg_mul hδ] at key
  refine le_of_eq_of_le ?_ key
  congr 1
  ext s
  rw [inter_comm, ← Measure.restrict_restrict measurableSet_Ici, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ici]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : s ≤ u
  · simp only [h, indicator, mem_Ici, hu, sub_nonneg, ite_true, Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  · simp [h, indicator, mem_Ici, hu]

/-- The mirror of `eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le`, with the kernel
`1_{u ≤ s} e^{-δ (s - u)}` and the weight `e^{δ (b - s)}`. -/
theorem eLpNorm_ofReal_exp_mul_setLIntegral_Iic_le {δ : ℝ} (hδ : 0 < δ) (b : ℝ) {S : Set ℝ}
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict S)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ ENNReal.ofReal (rexp (δ * (b - s))) * ∫⁻ u in S ∩ Iic s, g u) p
        (volume.restrict S) ≤
      ENNReal.ofReal δ⁻¹ * eLpNorm (fun u ↦ ENNReal.ofReal (rexp (δ * (b - u))) * g u) p
        (volume.restrict S) := by
  set h : ℝ → ℝ≥0∞ := (Iic 0).indicator fun t ↦ ENNReal.ofReal (rexp (δ * t))
  have hh : Measurable h := (by fun_prop : Measurable fun t ↦
    ENNReal.ofReal (rexp (δ * t))).indicator measurableSet_Iic
  have key := eLpNorm_setLIntegral_comp_sub_mul_le hh
    ((by fun_prop : Measurable fun u ↦ ENNReal.ofReal (rexp (δ * (b - u)))).aemeasurable.mul
      hg) hp
  rw [lintegral_indicator measurableSet_Iic, TauCeti.lintegral_Iic_ofReal_exp_mul hδ 0, mul_zero,
    exp_zero, one_div] at key
  refine le_of_eq_of_le ?_ key
  congr 1
  ext s
  rw [inter_comm, ← Measure.restrict_restrict measurableSet_Iic, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ≤ s
  · simp only [h, indicator, mem_Iic, hu, sub_nonpos, ite_true, Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    ring_nf
  · simp [h, indicator, mem_Iic, hu]

/-- **Weighted Hardy bound towards the right end of an interval**: for `δ > 0`, `1 ≤ p ≤ ∞` and
`f` absolutely continuous on `[a, b]`,
`‖e^{δ s} (f s - f b)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ s} f'(s)‖_{Lᵖ[a, b]}`. The constant does not depend
on `b - a`. -/
theorem eLpNorm_exp_mul_smul_sub_right_le {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ rexp (δ * s) • (f s - f b)) p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Icc a b)) := by
  have hw : Continuous fun s ↦ rexp (δ * s) := by fun_prop
  rw [← eLpNorm_ofReal_mul_eNorm (fun _ ↦ (exp_pos _).le)
    (hw.aestronglyMeasurable.smul (aestronglyMeasurable_deriv f _))]
  refine le_trans (eLpNorm_mono_eNorm_ae ((hw.continuousOn.smul
    ((hf.continuousOn.mono Icc_subset_uIcc).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_))
    (eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le hδ
      (aestronglyMeasurable_deriv f _).eNorm hp)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (exp_pos _).le, eNorm_eq_self, ← eNorm_neg, neg_sub]
  gcongr
  refine ((hf.mono ?_).eNorm_sub_le_lintegral_deriv).trans (lintegral_mono_set ?_)
  · rw [uIcc_of_le hs.2, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_left hs.1
  · rw [uIcc_of_le hs.2]
    exact fun u hu ↦ ⟨⟨hs.1.trans hu.1, hu.2⟩, hu.1⟩

/-- **Weighted Hardy bound towards the left end of an interval**: for `δ > 0`, `1 ≤ p ≤ ∞` and
`f` absolutely continuous on `[a, b]`,
`‖e^{δ (b - s)} (f s - f a)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ (b - s)} f'(s)‖_{Lᵖ[a, b]}`. The constant does
not depend on `b - a`. -/
theorem eLpNorm_exp_mul_smul_sub_left_le {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ rexp (δ * (b - s)) • (f s - f a)) p (volume.restrict (Icc a b)) ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun s ↦ rexp (δ * (b - s)) • deriv f s) p (volume.restrict (Icc a b)) := by
  have hw : Continuous fun s ↦ rexp (δ * (b - s)) := by fun_prop
  rw [← eLpNorm_ofReal_mul_eNorm (fun _ ↦ (exp_pos _).le)
    (hw.aestronglyMeasurable.smul (aestronglyMeasurable_deriv f _))]
  refine le_trans (eLpNorm_mono_eNorm_ae ((hw.continuousOn.smul
    ((hf.continuousOn.mono Icc_subset_uIcc).sub continuousOn_const)).aestronglyMeasurable
      measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ ?_))
    (eLpNorm_ofReal_exp_mul_setLIntegral_Iic_le hδ b
      (aestronglyMeasurable_deriv f _).eNorm hp)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (exp_pos _).le, eNorm_eq_self]
  gcongr
  refine ((hf.mono ?_).eNorm_sub_le_lintegral_deriv).trans (lintegral_mono_set ?_)
  · rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc_right hs.2
  · rw [uIcc_of_le hs.1]
    exact fun u hu ↦ ⟨⟨hu.1, hu.2.trans hs.2⟩, hu.2⟩

omit [FiniteDimensional ℝ E] in
/-- **Weighted Hardy bound on a half-line, from a tail bound**: for `δ > 0`, `1 ≤ p ≤ ∞` and `f`
continuous on `[a, ∞)` with `‖f s - c‖ₑ ≤ ∫⁻_{[s, ∞)} ‖f'‖ₑ` for every `s ≥ a`,
`‖e^{δ s} (f s - c)‖_{Lᵖ[a, ∞)} ≤ δ⁻¹ ‖e^{δ s} f'(s)‖_{Lᵖ[a, ∞)}`. -/
theorem eLpNorm_exp_mul_smul_sub_lim_le_of_eNorm_sub_le [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → E} {a : ℝ} (hf : ContinuousOn f (Ici a)) {c : E}
    (hc : ∀ s, a ≤ s → ‖f s - c‖ₑ ≤ ∫⁻ u in Ici s, ‖deriv f u‖ₑ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ rexp (δ * s) • (f s - c)) p (volume.restrict (Ici a)) ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) := by
  have hw : Continuous fun s ↦ rexp (δ * s) := by fun_prop
  rw [← eLpNorm_ofReal_mul_eNorm (fun _ ↦ (exp_pos _).le)
    (hw.aestronglyMeasurable.smul (aestronglyMeasurable_deriv f _))]
  refine le_trans (eLpNorm_mono_eNorm_ae ((hw.continuousOn.smul
      (hf.sub continuousOn_const)).aestronglyMeasurable measurableSet_Ici)
    (ae_restrict_of_forall_mem measurableSet_Ici fun s (hs : a ≤ s) ↦ ?_))
    (eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le hδ
      (aestronglyMeasurable_deriv f _).eNorm hp)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (exp_pos _).le, eNorm_eq_self,
    inter_eq_right.2 (Ici_subset_Ici.2 hs)]
  gcongr
  exact hc s hs

/-- **Weighted Hardy bound on a half-line**: for `δ > 0`, `1 ≤ p ≤ ∞` and `f` absolutely
continuous on every `[a, b]` with `f → c` at `∞`,
`‖e^{δ s} (f s - c)‖_{Lᵖ[a, ∞)} ≤ δ⁻¹ ‖e^{δ s} f'(s)‖_{Lᵖ[a, ∞)}`. By
`tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top` the limit exists when the right side is
finite. -/
theorem eLpNorm_exp_mul_smul_sub_lim_le {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} {a : ℝ}
    (hf : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b) {c : E}
    (hc : Tendsto f atTop (𝓝 c)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ rexp (δ * s) • (f s - c)) p (volume.restrict (Ici a)) ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) := by
  refine eLpNorm_exp_mul_smul_sub_lim_le_of_eNorm_sub_le hδ
    (TauCeti.continuousOn_Ici_of_absolutelyContinuousOnInterval hf) (fun s hs ↦ ?_) hp
  have hderiv : deriv (fun x ↦ f x - c) = deriv f := funext fun x ↦ deriv_sub_const c
  rw [← hderiv]
  refine TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop (γ := fun x ↦ f x - c)
    (fun b hb ↦ ?_) ?_
  · exact ((hf b (hs.trans hb)).mono (by
      rw [uIcc_of_le hb, uIcc_of_le (hs.trans hb)]; exact Icc_subset_Icc_left hs)).sub
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  · simpa using hc.sub_const c

omit [FiniteDimensional ℝ E] in
/-- If `e^{δ s} f'(s)` is in `Lᵖ[a, ∞)` for some `δ > 0` and `1 ≤ p ≤ ∞`, then `f'` is integrable
on `[a, ∞)`. -/
theorem integrableOn_deriv_Ici_of_eLpNorm_exp_mul_smul_ne_top {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E}
    {a : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) ≠ ∞) :
    IntegrableOn (deriv f) (Ici a) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hw : MemLp (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2 hfin.lt_top
  have he : MemLp (fun t : ℝ ↦ rexp (-δ * t)) p.conjExponent (volume.restrict (Ici a)) := by
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
    exact TauCeti.memLp_exp_neg_mul_Ioi hδ a _ (by simp [ENNReal.conjExponent])
  refine (memLp_one_iff_integrable.1 (he.smul hw)).congr (.of_forall fun s ↦ ?_)
  simp [smul_smul, ← exp_add]

/-- **Existence of the limit at `∞`**: if `f` is absolutely continuous on every `[a, b]` and
`e^{δ s} f'(s)` is in `Lᵖ[a, ∞)` for some `δ > 0` and `1 ≤ p ≤ ∞`, then `f` has a limit at `∞`,
namely `f a + ∫_{(a, ∞)} f'`. -/
theorem tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E}
    {a : ℝ} (hf : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) ≠ ∞) :
    Tendsto f atTop (𝓝 (f a + ∫ u in Ioi a, deriv f u)) := by
  have hint := (integrableOn_deriv_Ici_of_eLpNorm_exp_mul_smul_ne_top hδ hp hfin).mono_set
    Ioi_subset_Ici_self
  refine ((intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_add (f a)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [id_eq, (hf b hb).integral_deriv_eq_sub_of_finiteDimensional, add_sub_cancel]

/-! ### The half-line bounds for `C¹` maps into a complete space -/

omit [FiniteDimensional ℝ E] in
/-- A map `f : ℝ → E` that is `C¹` on `[x, ∞)` and tends to `c` at `∞` satisfies
`‖f x - c‖ₑ ≤ ∫⁻_{[x, ∞)} ‖f'‖ₑ`. -/
theorem _root_.eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn {f : ℝ → E} {x : ℝ} {c : E}
    (hf : ContDiffOn ℝ 1 f (Ici x)) (hc : Tendsto f atTop (𝓝 c)) :
    ‖f x - c‖ₑ ≤ ∫⁻ t in Ici x, ‖deriv f t‖ₑ := by
  have hlim : Tendsto (fun b ↦ ‖f b - f x‖ₑ) atTop (𝓝 ‖f x - c‖ₑ) := by
    rw [← eNorm_neg, neg_sub]
    exact (hc.sub_const (f x)).eNorm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop x] with b hb
  exact (eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hf.mono Icc_subset_Ici_self) hb).trans
    (lintegral_mono_set Icc_subset_Ici_self)

omit [FiniteDimensional ℝ E] in
/-- **Weighted Hardy bound on a half-line, for a `C¹` map**: for `δ > 0`, `1 ≤ p ≤ ∞` and `f`
that is `C¹` on `[a, ∞)` with values in a complete space and `f → c` at `∞`,
`‖e^{δ s} (f s - c)‖_{Lᵖ[a, ∞)} ≤ δ⁻¹ ‖e^{δ s} f'(s)‖_{Lᵖ[a, ∞)}`. By
`tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top_of_contDiffOn` the limit exists when the
right side is finite. -/
theorem eLpNorm_exp_mul_smul_sub_lim_le_of_contDiffOn [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → E} {a : ℝ} (hf : ContDiffOn ℝ 1 f (Ici a)) {c : E} (hc : Tendsto f atTop (𝓝 c))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ rexp (δ * s) • (f s - c)) p (volume.restrict (Ici a)) ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) :=
  eLpNorm_exp_mul_smul_sub_lim_le_of_eNorm_sub_le hδ hf.continuousOn
    (fun _ hs ↦ eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn (hf.mono (Ici_subset_Ici.2 hs)) hc)
    hp

omit [FiniteDimensional ℝ E] in
/-- **Existence of the limit at `∞`, for a `C¹` map**: if `f` is `C¹` on `[a, ∞)` with values in a
complete space and `e^{δ s} f'(s)` is in `Lᵖ[a, ∞)` for some `δ > 0` and `1 ≤ p ≤ ∞`, then `f`
has the limit `f a + ∫_{(a, ∞)} f'` at `∞`. -/
theorem tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top_of_contDiffOn [CompleteSpace E]
    {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E} {a : ℝ} (hf : ContDiffOn ℝ 1 f (Ici a)) {p : ℝ≥0∞}
    (hp : 1 ≤ p)
    (hfin : eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) ≠ ∞) :
    Tendsto f atTop (𝓝 (f a + ∫ u in Ioi a, deriv f u)) := by
  have hint := (integrableOn_deriv_Ici_of_eLpNorm_exp_mul_smul_ne_top hδ hp hfin).mono_set
    Ioi_subset_Ici_self
  refine ((intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_add (f a)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [id_eq, intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono Icc_subset_Ici_self) hb,
    add_sub_cancel]

/-! ### The bound towards the middle circle of a neck -/

omit [FiniteDimensional ℝ E] in
/-- One half of the neck bound: on a subinterval `[a, b]` of `[0, L]` where the neck weight agrees
with a weight `g`, a bound with the weight `g` on `[a, b]` gives the same bound with the neck
weight, its right side taken on all of `[0, L]`. -/
private lemma eLpNorm_neckWeight_smul_le_of_eqOn {δ L a b : ℝ} (hab : Icc a b ⊆ Icc 0 L)
    {g : ℝ → ℝ} (hg : EqOn (neckWeight δ L) g (Icc a b)) {r C : ℝ≥0∞} {u v : ℝ → E}
    (h : eLpNorm (fun s ↦ g s • u s) r (volume.restrict (Icc a b)) ≤
      C * eLpNorm (fun s ↦ g s • v s) r (volume.restrict (Icc a b))) :
    eLpNorm (fun s ↦ neckWeight δ L s • u s) r (volume.restrict (Icc a b)) ≤
      C * eLpNorm (fun s ↦ neckWeight δ L s • v s) r (volume.restrict (Icc 0 L)) := by
  have heq : ∀ᵐ s ∂volume.restrict (Icc a b), neckWeight δ L s = g s :=
    ae_restrict_of_forall_mem measurableSet_Icc hg
  rw [eLpNorm_congr_ae (g := fun s ↦ g s • u s) (heq.mono fun s hs ↦ by simp only [hs])]
  refine h.trans (mul_le_mul_right (le_of_eq_of_le ?_ (eLpNorm_mono_measure _
    (Measure.restrict_mono hab le_rfl))) _)
  exact eLpNorm_congr_ae (heq.mono fun s hs ↦ by simp only [hs])

/-- **Hardy bound towards the middle circle of a neck**: for `δ > 0`, `1 ≤ r ≤ ∞` and a map
`f : ℝ → E` that is absolutely continuous on `[0, L]`,
`‖w(s) (f s - f (L / 2))‖_{Lʳ[0, L]} ≤ 2 δ⁻¹ ‖w(s) f'(s)‖_{Lʳ[0, L]}` for the weight
`w = neckWeight δ L`. The constant does not depend on `L`. -/
theorem eLpNorm_neckWeight_smul_sub_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ≥0∞} (hr : 1 ≤ r) {L : ℝ}
    {f : ℝ → E} (hf : AbsolutelyContinuousOnInterval f 0 L) :
    eLpNorm (fun s ↦ neckWeight δ L s • (f s - f (L / 2))) r (volume.restrict (Icc 0 L)) ≤
      ENNReal.ofReal (2 * δ⁻¹) *
        eLpNorm (fun s ↦ neckWeight δ L s • deriv f s) r (volume.restrict (Icc 0 L)) := by
  rcases lt_or_ge L 0 with hL | hL
  · rw [Icc_eq_empty (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  -- On the left half the weight is `e^{δ s}`, on the right half it is `e^{δ (L - s)}`.
  have h₁ := eLpNorm_neckWeight_smul_le_of_eqOn (Icc_subset_Icc_right (by linarith : L / 2 ≤ L))
    (fun s hs ↦ by rw [neckWeight_def, min_eq_left (by linarith [hs.2])])
    (eLpNorm_exp_mul_smul_sub_right_le hδ (hf.mono (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hL]; exact Icc_subset_Icc_right (by linarith))) hr)
  have h₂ := eLpNorm_neckWeight_smul_le_of_eqOn (Icc_subset_Icc_left (by linarith : 0 ≤ L / 2))
    (fun s hs ↦ by rw [neckWeight_def, min_eq_right (by linarith [hs.1])])
    (eLpNorm_exp_mul_smul_sub_left_le hδ (hf.mono (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hL]; exact Icc_subset_Icc_left (by linarith))) hr)
  calc _ ≤ eLpNorm (fun s ↦ neckWeight δ L s • (f s - f (L / 2))) r
        (volume.restrict (Icc 0 (L / 2)) + volume.restrict (Icc (L / 2) L)) := by
        rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ L / 2) (by linarith : L / 2 ≤ L)]
        exact eLpNorm_mono_measure _ (Measure.restrict_union_le _ _)
    _ ≤ _ := (eLpNorm_add_measure_le _ hr).trans (add_le_add h₁ h₂)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, two_mul, add_mul]

/-! ### The circle means on a neck -/

/-- **Hardy bound for the circle means on a neck**: for `δ > 0`, `1 ≤ r ≤ ∞` and a `C¹` map `ξ`,
the circle mean `m s = ∫₀¹ ξ (s, t) dt` satisfies
`‖w(s) (m s - m (L / 2))‖_{Lʳ} ≤ 2 δ⁻¹ ‖w(s) ∂s ξ‖_{Lʳ}` on the neck `[0, L] × [0, 1]`, for the
weight `w = neckWeight δ L`; here `m (L / 2) = neckMean L ξ`. The constant does not depend on
`L`. -/
theorem eLpNorm_neckWeight_smul_sliceAverage_sub_neckMean_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ≥0∞}
    (hr : 1 ≤ r) (L : ℝ) {ξ : ℝ × ℝ → E} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (fun z ↦ neckWeight δ L z.1 •
        (TauCeti.StripSobolev.sliceAverage ξ (z.1, 0) - neckMean L ξ)) r (neckMeasure L) ≤
      ENNReal.ofReal (2 * δ⁻¹) *
        eLpNorm (fun z ↦ neckWeight δ L z.1 • fderiv ℝ ξ z (1, 0)) r (neckMeasure L) := by
  set m : ℝ → E := fun s ↦ TauCeti.StripSobolev.sliceAverage ξ (s, 0)
  have hm (s : ℝ) := TauCeti.StripSobolev.hasDerivAt_sliceAverage hξ s 0
  have hmc : ContDiff ℝ 1 m := TauCeti.StripSobolev.contDiff_sliceAverage hξ 0
  have hlhs : (fun z : ℝ × ℝ ↦ neckWeight δ L z.1 •
      (TauCeti.StripSobolev.sliceAverage ξ (z.1, 0) - neckMean L ξ)) =
      fun z ↦ neckWeight δ L z.1 • (m z.1 - m (L / 2)) := by
    rw [neckMean_def]
  have hmeas : Continuous fun s ↦ neckWeight δ L s • (m s - m (L / 2)) := by
    have := hmc.continuous
    fun_prop
  rw [hlhs, eLpNorm_comp_fst_neckMeasure (g := fun s ↦ neckWeight δ L s • (m s - m (L / 2)))
    hmeas.aestronglyMeasurable]
  -- The right side dominates the weighted norm of `deriv m` on `[0, L]`, by Minkowski's
  -- integral inequality on the circle.
  have hrhs : eLpNorm (fun s ↦ neckWeight δ L s • deriv m s) r (volume.restrict (Icc 0 L)) ≤
      eLpNorm (fun z ↦ neckWeight δ L z.1 • fderiv ℝ ξ z (1, 0)) r (neckMeasure L) := by
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [neckMeasure_eq_prod]
    refine le_of_eq_of_le ?_ (eLpNorm_integral_prod_left_le hr _)
    congr 1
    funext s
    rw [(hm s).deriv, TauCeti.StripSobolev.sliceAverage_eq_integral, ← integral_smul]
  exact (eLpNorm_neckWeight_smul_sub_le hδ hr
    hmc.contDiffOn.absolutelyContinuousOnInterval).trans (mul_le_mul_right hrhs _)

/-! ### The bound towards the middle circle on a neck -/

omit [FiniteDimensional ℝ E] in
/-- **Poincaré bound on circles**: for `1 ≤ r ≤ ∞`, a measurable weight `w` of `s` alone and a `C¹`
map `ξ` with circle means `m s = ∫₀¹ ξ (s, t) dt`, `‖w(s) (ξ - m s)‖_{Lʳ} ≤ ‖w(s) ∂t ξ‖_{Lʳ}`,
with `∂t ξ = fderiv ℝ ξ (s, t) (0, 1)`, for the product of any measure `μ` in `s` with
the Lebesgue measure on `[0, 1]` in `t`. -/
theorem eLpNorm_smul_sub_sliceAverage_le [CompleteSpace E] {r : ℝ≥0∞} (hr : 1 ≤ r) (μ : Measure ℝ)
    {w : ℝ → ℝ} (hw : Measurable w) {ξ : ℝ × ℝ → E} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (fun z ↦ w z.1 • (ξ z - TauCeti.StripSobolev.sliceAverage ξ (z.1, 0))) r
        (μ.prod (volume.restrict (Icc 0 1))) ≤
      eLpNorm (fun z ↦ w z.1 • fderiv ℝ ξ z (0, 1)) r (μ.prod (volume.restrict (Icc 0 1))) := by
  have hm : Continuous fun z : ℝ × ℝ ↦ TauCeti.StripSobolev.sliceAverage ξ (z.1, 0) :=
    (TauCeti.StripSobolev.contDiff_sliceAverage hξ 0).continuous.comp continuous_fst
  have hw' : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ w z.1) (μ.prod (volume.restrict (Icc 0 1))) :=
    (hw.comp measurable_fst).aestronglyMeasurable
  have hF : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ w z.1 •
      (ξ z - TauCeti.StripSobolev.sliceAverage ξ (z.1, 0)))
      (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    hw'.smul (hξ.continuous.sub hm).aestronglyMeasurable
  have hG : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ w z.1 • fderiv ℝ ξ z (0, 1))
      (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    hw'.smul ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hG]
  refine eLpNorm_mono_eNorm hF.eLpNorm_prod_right fun s ↦ ?_
  simp only [eNorm_eq_self]
  -- The weight is constant on the circle at `s`, so it factors out of both norms.
  have hsmul (g : ℝ → E) : eLpNorm (fun t ↦ w s • g t) r (volume.restrict (Icc (0 : ℝ) 1)) =
      ‖w s‖ₑ * eLpNorm g r (volume.restrict (Icc (0 : ℝ) 1)) :=
    by rw [← eLpNorm_const_smul, Pi.smul_def]
  rw [hsmul, hsmul]
  gcongr
  -- Poincaré's inequality on the circle at `s`, from Tau Ceti, with the constant `1 - 0`.
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ ξ (s, t)) 0 1 :=
    (hξ.comp (contDiff_const.prodMk contDiff_id)).locallyLipschitz.absolutelyContinuousOnInterval
      0 1
  have h := (hac.hasWeakLineDerivOn_of_ae_hasDerivAt (V := fun t ↦ fderiv ℝ ξ (s, t) (0, 1))
    (.of_forall fun t _ ↦ TauCeti.hasDerivAt_slice_right
      (hξ.differentiable one_ne_zero _))).eLpNorm_sub_setAverage_le hr
  have havg : ⨍ t in Ioo (0 : ℝ) 1, ξ (s, t) = TauCeti.StripSobolev.sliceAverage ξ (s, 0) := by
    rw [TauCeti.StripSobolev.sliceAverage_apply, setAverage_eq, intervalIntegral.integral_of_le
      zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp
  rw [havg, sub_zero, ENNReal.ofReal_one, one_mul, Measure.restrict_congr_set Ioo_ae_eq_Icc] at h
  exact h

/-- **Hardy bound on a neck**: for `δ > 0`, `1 ≤ r ≤ ∞` and a `C¹` map `ξ`, with `m` the mean of
`ξ` over the middle circle `s = L / 2`,
`‖w(s) (ξ - m)‖_{Lʳ} ≤ 2 δ⁻¹ ‖w(s) ∂s ξ‖_{Lʳ} + ‖w(s) ∂t ξ‖_{Lʳ}` on the neck
`[0, L] × [0, 1]`, for the weight `w = neckWeight δ L`. The constants do not depend on `L`. -/
theorem eLpNorm_neckWeight_smul_sub_neckMean_le {δ : ℝ} (hδ : 0 < δ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (L : ℝ) {ξ : ℝ × ℝ → E} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (fun z ↦ neckWeight δ L z.1 • (ξ z - neckMean L ξ)) r (neckMeasure L) ≤
      ENNReal.ofReal (2 * δ⁻¹) *
          eLpNorm (fun z ↦ neckWeight δ L z.1 • fderiv ℝ ξ z (1, 0)) r (neckMeasure L) +
        eLpNorm (fun z ↦ neckWeight δ L z.1 • fderiv ℝ ξ z (0, 1)) r (neckMeasure L) := by
  have hsplit : (fun z ↦ neckWeight δ L z.1 • (ξ z - neckMean L ξ)) =
      (fun z ↦ neckWeight δ L z.1 • (ξ z - TauCeti.StripSobolev.sliceAverage ξ (z.1, 0))) +
        fun z ↦ neckWeight δ L z.1 •
          (TauCeti.StripSobolev.sliceAverage ξ (z.1, 0) - neckMean L ξ) := by
    funext z
    simp only [Pi.add_apply, ← smul_add, sub_add_sub_cancel]
  rw [hsplit, add_comm (ENNReal.ofReal _ * _)]
  refine (eLpNorm_add_le hr).trans (add_le_add ?_
    (eLpNorm_neckWeight_smul_sliceAverage_sub_neckMean_le hδ hr L hξ))
  rw [neckMeasure_eq_prod]
  exact eLpNorm_smul_sub_sliceAverage_le hr _ (continuous_neckWeight δ L).measurable hξ

/-! ### The bound on an end of the cylinder -/

section CylinderEnd

omit [FiniteDimensional ℝ E]

variable {ξ : ℝ × ℝ → E}

/-- The lines `s ↦ ξ (s, t)` of a `C¹` map are `C¹`, with derivative `∂s ξ`: the two facts that
the one-variable bounds need on each line. -/
private theorem deriv_comp_prodMk_left_and_contDiff (hξ : ContDiff ℝ 1 ξ) (t : ℝ) :
    deriv (fun s ↦ ξ (s, t)) = (fun s ↦ fderiv ℝ ξ (s, t) (1, 0)) ∧
      ContDiff ℝ 1 (fun s ↦ ξ (s, t)) :=
  ⟨funext fun _ ↦ (TauCeti.hasDerivAt_slice_left (hξ.differentiable one_ne_zero _)).deriv,
    hξ.comp (contDiff_id.prodMk contDiff_const)⟩

/-- `e^{δ s} ∂s ξ` is continuous for a `C¹` map `ξ`. -/
private theorem continuous_exp_mul_smul_fderiv_one_zero {δ : ℝ} (hξ : ContDiff ℝ 1 ξ) :
    Continuous fun z : ℝ × ℝ ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0) := by
  have : Continuous fun z : ℝ × ℝ ↦ fderiv ℝ ξ z (1, 0) :=
    (hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  fun_prop

/-- **Limits on an end of the cylinder.** If `ξ : ℝ × ℝ → E` is `C¹` and `e^{δ s} ∂s ξ` is in
`Lʳ([0, ∞) × [0, 1])` for some `δ > 0` and `1 ≤ r ≤ ∞`, then for almost every `t ∈ [0, 1]` the
map `s ↦ ξ (s, t)` tends to `ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds` as `s → ∞`. -/
theorem ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top [CompleteSpace E] {δ : ℝ}
    (hδ : 0 < δ) (hξ : ContDiff ℝ 1 ξ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hfin : eLpNorm (fun z ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0)) r cylinderEndMeasure ≠ ∞) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun s ↦ ξ (s, t)) atTop
      (𝓝 (ξ (0, t) + ∫ s in Ioi 0, fderiv ℝ ξ (s, t) (1, 0))) := by
  rw [cylinderEndMeasure_eq_prod, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
    (continuous_exp_mul_smul_fderiv_one_zero hξ).aestronglyMeasurable] at hfin
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hr).ne' hfin]
    with t ht
  obtain ⟨hd, hc⟩ := deriv_comp_prodMk_left_and_contDiff hξ t
  simpa only [hd] using tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top_of_contDiffOn hδ
    hc.contDiffOn hr (by rw [hd]; exact ht.ne)

/-- **Weighted Hardy bound on an end of the cylinder.** For `δ > 0`, `1 ≤ r ≤ ∞` and a `C¹` map
`ξ : ℝ × ℝ → E`, with `ξ∞ t = ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds`,
`‖e^{δ s} (ξ - ξ∞)‖_{Lʳ([0, ∞) × [0, 1])} ≤ δ⁻¹ ‖e^{δ s} ∂s ξ‖_{Lʳ([0, ∞) × [0, 1])}`. Where the
right side is finite, `ξ∞ t` is the limit of `ξ (s, t)` as `s → ∞` for almost every `t`, by
`ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top`. -/
theorem eLpNorm_exp_mul_smul_sub_cylinderEnd_le [CompleteSpace E] {δ : ℝ} (hδ : 0 < δ)
    (hξ : ContDiff ℝ 1 ξ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun z ↦ rexp (δ * z.1) •
        (ξ z - (ξ (0, z.2) + ∫ s in Ioi 0, fderiv ℝ ξ (s, z.2) (1, 0)))) r cylinderEndMeasure ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun z ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0)) r cylinderEndMeasure := by
  have hlim : StronglyMeasurable fun t ↦ ∫ s in Ioi 0, fderiv ℝ ξ (s, t) (1, 0) :=
    ((hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const).stronglyMeasurable
      |>.integral_prod_left'
  have hF : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ rexp (δ * z.1) •
      (ξ z - (ξ (0, z.2) + ∫ s in Ioi 0, fderiv ℝ ξ (s, z.2) (1, 0))))
      ((volume.restrict (Ici (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) 1))) :=
    (by fun_prop : Continuous fun z : ℝ × ℝ ↦ rexp (δ * z.1)).aestronglyMeasurable.smul
      (hξ.continuous.aestronglyMeasurable.sub
        ((hξ.continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦ ((0 : ℝ), z.2)))
          |>.aestronglyMeasurable.add
          (hlim.comp_measurable measurable_snd).aestronglyMeasurable))
  rw [cylinderEndMeasure_eq_prod, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hF,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      (continuous_exp_mul_smul_fderiv_one_zero hξ).aestronglyMeasurable,
    ← eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans_le hr)]
  refine eLpNorm_mono_eNorm_ae hF.eLpNorm_prod_left (.of_forall fun t ↦ ?_)
  simp only [eNorm_eq_self]
  obtain ⟨hd, hc⟩ := deriv_comp_prodMk_left_and_contDiff hξ t
  rcases eq_or_ne (eLpNorm (fun s ↦ rexp (δ * s) • fderiv ℝ ξ (s, t) (1, 0)) r
    (volume.restrict (Ici 0))) ∞ with hB | hB
  · rw [hB, ENNReal.mul_top (by simpa using hδ)]
    exact le_top
  simpa only [hd] using eLpNorm_exp_mul_smul_sub_lim_le_of_contDiffOn hδ hc.contDiffOn
    (tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top_of_contDiffOn hδ hc.contDiffOn hr
      (by rwa [hd])) hr

/-- **Weighted Hardy bound on an end of the cylinder, for any line limit.** For `δ > 0`,
`1 ≤ r ≤ ∞`, a `C¹` map `ξ : ℝ × ℝ → E` and `c : ℝ → E` such that `ξ (s, t) → c t` as `s → ∞`
for almost every `t ∈ [0, 1]`,
`‖e^{δ s} (ξ - c)‖_{Lʳ([0, ∞) × [0, 1])} ≤ δ⁻¹ ‖e^{δ s} ∂s ξ‖_{Lʳ([0, ∞) × [0, 1])}`. -/
theorem eLpNorm_exp_mul_smul_sub_cylinderEnd_le_of_ae_tendsto [CompleteSpace E] {δ : ℝ}
    (hδ : 0 < δ) (hξ : ContDiff ℝ 1 ξ) {c : ℝ → E}
    (hlim : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun s ↦ ξ (s, t)) atTop (𝓝 (c t)))
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun z ↦ rexp (δ * z.1) • (ξ z - c z.2)) r cylinderEndMeasure ≤
      ENNReal.ofReal δ⁻¹ *
        eLpNorm (fun z ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0)) r cylinderEndMeasure := by
  rcases eq_or_ne (eLpNorm (fun z ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0)) r cylinderEndMeasure)
    ∞ with hB | hB
  · rw [hB, ENNReal.mul_top (by simpa using hδ)]
    exact le_top
  have heq : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      c t = ξ (0, t) + ∫ s in Ioi 0, fderiv ℝ ξ (s, t) (1, 0) := by
    filter_upwards [hlim, ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top hδ hξ hr hB]
      with t h₁ h₂ using tendsto_nhds_unique h₁ h₂
  have heq' : ∀ᵐ z ∂cylinderEndMeasure,
      c z.2 = ξ (0, z.2) + ∫ s in Ioi 0, fderiv ℝ ξ (s, z.2) (1, 0) := by
    rw [cylinderEndMeasure_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae heq
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_exp_mul_smul_sub_cylinderEnd_le hδ hξ hr)
  filter_upwards [heq'] with z hz
  rw [hz]

end CylinderEnd

end SymplecticGeometry

end

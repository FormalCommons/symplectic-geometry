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
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.SMul
import SymplecticGeometry.MeasureTheory.Integral.TranslationKernel
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponentially weighted Hardy bounds on a half-line, an interval and an end of the cylinder

For a rate `δ > 0`, an exponent `1 ≤ p ≤ ∞` and a map `f : ℝ → E` into a finite-dimensional real
normed space, absolutely continuous on compact intervals, the weighted `Lᵖ` norm of `f` minus its
value at an end is bounded by `δ⁻¹` times the weighted `Lᵖ` norm of its derivative. These are the
one-dimensional bounds behind the weighted norms on the ends and necks of a glued cylinder. On an
end `[0, ∞) × S¹`, read on `[0, ∞) × [0, 1]` with the measure `cylinderEndMeasure`, they give the
same bound for a `C¹` map `ξ : ℝ × ℝ → E` and its derivative `∂s ξ = fderiv ℝ ξ (s, t) (1, 0)`.

## Main results

* `SymplecticGeometry.eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le`: on any set `S ⊆ ℝ`, the
  kernel `1_{s ≤ u} e^{-δ (u - s)}` acts on `ℝ≥0∞`-valued functions with the weight `e^{δ s}` with
  norm at most `δ⁻¹` in `Lᵖ(S)`; `…_Iic_le` is its mirror.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_right_le`: on `[a, b]`,
  `‖e^{δ s} (f - f b)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ s} f'‖_{Lᵖ[a, b]}`, with a constant independent of
  `b - a`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_left_le`: the mirror bound towards `a`,
  `‖e^{δ (b - s)} (f - f a)‖_{Lᵖ[a, b]} ≤ δ⁻¹ ‖e^{δ (b - s)} f'‖_{Lᵖ[a, b]}`. On a neck `[0, L]`
  the two bounds, on `[0, L/2]` and on `[L/2, L]`, give the bound towards the middle circle with
  the weight `e^{δ min (s, L - s)}`.
* `SymplecticGeometry.tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top`: if
  `e^{δ s} f'(s)` is in `Lᵖ[a, ∞)`, then `f` has a limit at `∞`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_lim_le`: if `f → c` at `∞`, then
  `‖e^{δ s} (f - c)‖_{Lᵖ[a, ∞)} ≤ δ⁻¹ ‖e^{δ s} f'‖_{Lᵖ[a, ∞)}`.
* `SymplecticGeometry.ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top`: if
  `e^{δ s} ∂s ξ` is in `Lʳ` of the end, then for almost every `t ∈ [0, 1]` the line
  `s ↦ ξ (s, t)` has the limit `ξ∞ t = ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds` at `∞`.
* `SymplecticGeometry.eLpNorm_exp_mul_smul_sub_cylinderEnd_le`: on the end,
  `‖e^{δ s} (ξ - ξ∞)‖_r ≤ δ⁻¹ ‖e^{δ s} ∂s ξ‖_r`, for every `1 ≤ r ≤ ∞`.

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

The limit at `∞` exists because `f'` is integrable on `[a, ∞)`, by Hölder's inequality for
`e^{δ s} f'(s)` in `Lᵖ` and `e^{-δ s}` in `Lᵖ'`, `p'` the conjugate exponent.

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
  have hw : Continuous fun s ↦ rexp (δ * s) := by fun_prop
  rw [← eLpNorm_ofReal_mul_eNorm (fun _ ↦ (exp_pos _).le)
    (hw.aestronglyMeasurable.smul (aestronglyMeasurable_deriv f _))]
  refine le_trans (eLpNorm_mono_eNorm_ae ((hw.continuousOn.smul
      ((TauCeti.continuousOn_Ici_of_absolutelyContinuousOnInterval hf).sub
      continuousOn_const)).aestronglyMeasurable measurableSet_Ici)
    (ae_restrict_of_forall_mem measurableSet_Ici fun s (hs : a ≤ s) ↦ ?_))
    (eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le hδ
      (aestronglyMeasurable_deriv f _).eNorm hp)
  rw [eNorm_smul, Real.eNorm_eq_ofReal (exp_pos _).le, eNorm_eq_self,
    inter_eq_right.2 (Ici_subset_Ici.2 hs)]
  gcongr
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

/-! ### The bound on an end of the cylinder -/

section CylinderEnd

variable {ξ : ℝ × ℝ → E}

omit [FiniteDimensional ℝ E] in
/-- The lines `s ↦ ξ (s, t)` of a `C¹` map have derivative `∂s ξ` and are absolutely continuous on
every interval: the two facts that the one-variable bounds need on each line. -/
private theorem deriv_comp_prodMk_left_and_absolutelyContinuousOnInterval
    (hξ : ContDiff ℝ 1 ξ) (t : ℝ) :
    deriv (fun s ↦ ξ (s, t)) = (fun s ↦ fderiv ℝ ξ (s, t) (1, 0)) ∧
      ∀ b, (0 : ℝ) ≤ b → AbsolutelyContinuousOnInterval (fun s ↦ ξ (s, t)) 0 b :=
  ⟨funext fun _ ↦ (TauCeti.hasDerivAt_slice_left (hξ.differentiable one_ne_zero _)).deriv,
    fun b _ ↦ (hξ.comp (contDiff_id.prodMk contDiff_const)).locallyLipschitz
      |>.absolutelyContinuousOnInterval 0 b⟩

omit [FiniteDimensional ℝ E] in
/-- `e^{δ s} ∂s ξ` is continuous for a `C¹` map `ξ`. -/
private theorem continuous_exp_mul_smul_fderiv_one_zero {δ : ℝ} (hξ : ContDiff ℝ 1 ξ) :
    Continuous fun z : ℝ × ℝ ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0) := by
  have : Continuous fun z : ℝ × ℝ ↦ fderiv ℝ ξ z (1, 0) :=
    (hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  fun_prop

/-- **Limits on an end of the cylinder.** If `ξ : ℝ × ℝ → E` is `C¹` and `e^{δ s} ∂s ξ` is in
`Lʳ([0, ∞) × [0, 1])` for some `δ > 0` and `1 ≤ r ≤ ∞`, then for almost every `t ∈ [0, 1]` the
map `s ↦ ξ (s, t)` tends to `ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds` as `s → ∞`. -/
theorem ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top {δ : ℝ} (hδ : 0 < δ)
    (hξ : ContDiff ℝ 1 ξ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (hfin : eLpNorm (fun z ↦ rexp (δ * z.1) • fderiv ℝ ξ z (1, 0)) r cylinderEndMeasure ≠ ∞) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)), Tendsto (fun s ↦ ξ (s, t)) atTop
      (𝓝 (ξ (0, t) + ∫ s in Ioi 0, fderiv ℝ ξ (s, t) (1, 0))) := by
  rw [cylinderEndMeasure_eq_prod, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
    (continuous_exp_mul_smul_fderiv_one_zero hξ).aestronglyMeasurable] at hfin
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hr).ne' hfin]
    with t ht
  obtain ⟨hd, hac⟩ := deriv_comp_prodMk_left_and_absolutelyContinuousOnInterval hξ t
  simpa only [hd] using
    tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top hδ hac hr (by rw [hd]; exact ht.ne)

/-- **Weighted Hardy bound on an end of the cylinder.** For `δ > 0`, `1 ≤ r ≤ ∞` and a `C¹` map
`ξ : ℝ × ℝ → E`, with `ξ∞ t = ξ (0, t) + ∫_{(0, ∞)} ∂s ξ (s, t) ds`,
`‖e^{δ s} (ξ - ξ∞)‖_{Lʳ([0, ∞) × [0, 1])} ≤ δ⁻¹ ‖e^{δ s} ∂s ξ‖_{Lʳ([0, ∞) × [0, 1])}`. Where the
right side is finite, `ξ∞ t` is the limit of `ξ (s, t)` as `s → ∞` for almost every `t`, by
`ae_tendsto_atTop_of_eLpNorm_exp_mul_smul_fderiv_ne_top`. -/
theorem eLpNorm_exp_mul_smul_sub_cylinderEnd_le {δ : ℝ} (hδ : 0 < δ) (hξ : ContDiff ℝ 1 ξ)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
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
  obtain ⟨hd, hac⟩ := deriv_comp_prodMk_left_and_absolutelyContinuousOnInterval hξ t
  rcases eq_or_ne (eLpNorm (fun s ↦ rexp (δ * s) • fderiv ℝ ξ (s, t) (1, 0)) r
    (volume.restrict (Ici 0))) ∞ with hB | hB
  · rw [hB, ENNReal.mul_top (by simpa using hδ)]
    exact le_top
  simpa only [hd] using eLpNorm_exp_mul_smul_sub_lim_le hδ hac
    (tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top hδ hac hr (by rwa [hd])) hr

end CylinderEnd

end SymplecticGeometry

end

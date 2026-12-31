/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Exponentially weighted Hardy bounds on a half-line and on an interval

For a rate `δ > 0`, an exponent `1 ≤ p ≤ ∞` and a map `f : ℝ → E` into a finite-dimensional real
normed space, absolutely continuous on compact intervals, the weighted `Lᵖ` norm of `f` minus its
value at an end is bounded by `δ⁻¹` times the weighted `Lᵖ` norm of its derivative. These are the
one-dimensional bounds behind the weighted norms on the ends and necks of a glued cylinder.

## Main results

* `MeasureTheory.eLpNorm_setLIntegral_comp_sub_mul_le`: on any set `S ⊆ ℝ`,
  convolution with a measurable kernel `h ≥ 0` maps `Lᵖ(S)` to itself with norm at most `∫⁻ h`.
  This is Schur's test (`TauCeti.eLpNorm_lintegral_mul_le`) for the kernel `h (u - s)`.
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

## Method

By the fundamental theorem of calculus, `e^{δ s} ‖f(s) - f(b)‖ ≤ ∫ k(s, u) e^{δ u} ‖f'(u)‖ du`
with `k(s, u) = 1_{s ≤ u} e^{-δ (u - s)}`, a kernel of the form `h (u - s)` with `∫ h = δ⁻¹`, so
Schur's test gives the constant `δ⁻¹` on every restriction of Lebesgue measure. The bound for
`f` minus its value at an end is the weighted form of Hardy's inequality for the tail
`∫ₛ^∞ f'` ([HardyLittlewoodPolya1934], Theorem 330, which Tau Ceti's Hardy files cite),
after the change of variables `t = e^{s}`; the proof here does not pass through it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Appendix C, §C.6
* [G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  1934][HardyLittlewoodPolya1934], Theorem 330
-/

public section

open Set Filter Topology Real
open scoped ENNReal

namespace MeasureTheory

/-- **Young's inequality for a kernel on a subset of the line**, from Schur's test: for a
measurable kernel `h : ℝ → ℝ≥0∞`, a set `S`, `1 ≤ p ≤ ∞` and `g : ℝ → ℝ≥0∞`,
`‖s ↦ ∫⁻_{u ∈ S} h (u - s) g u‖_{Lᵖ(S)} ≤ (∫⁻ h) ‖g‖_{Lᵖ(S)}`. -/
theorem eLpNorm_setLIntegral_comp_sub_mul_le {h : ℝ → ℝ≥0∞} (hh : Measurable h) {S : Set ℝ}
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict S)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ ∫⁻ u in S, h (u - s) * g u) p (volume.restrict S) ≤
      (∫⁻ t, h t) * eLpNorm g p (volume.restrict S) := by
  have hk : AEMeasurable (Function.uncurry fun s u : ℝ ↦ h (u - s))
      ((volume.restrict S).prod (volume.restrict S)) :=
    (hh.comp (measurable_snd.sub measurable_fst)).aemeasurable
  have hrow : ∀ s, ∫⁻ u in S, h (u - s) ≤ ∫⁻ t, h t := fun s ↦
    setLIntegral_le_lintegral _ _ |>.trans_eq (lintegral_sub_right_eq_self h s)
  have hcol : ∀ u, ∫⁻ s in S, h (u - s) ≤ ∫⁻ t, h t := fun u ↦
    setLIntegral_le_lintegral _ _ |>.trans_eq (lintegral_sub_left_eq_self h u)
  refine (TauCeti.eLpNorm_lintegral_mul_le hk hg hp (Eventually.of_forall hrow)
    (Eventually.of_forall hcol)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp) (by positivity),
    sub_add_cancel, ENNReal.rpow_one]

/-- The integral over `[0, ∞)` of `e^{-δ t}` is `δ⁻¹`. -/
theorem lintegral_Ici_ofReal_exp_neg_mul {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t in Ici 0, ENNReal.ofReal (rexp (-δ * t)) = ENNReal.ofReal δ⁻¹ := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_mul_Ioi (by linarith) 0) (Eventually.of_forall fun _ ↦ (exp_pos _).le),
    integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, div_neg, neg_div, neg_neg, one_div]

/-- The integral over `(-∞, 0]` of `e^{δ t}` is `δ⁻¹`. -/
theorem lintegral_Iic_ofReal_exp_mul {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ t in Iic 0, ENNReal.ofReal (rexp (δ * t)) = ENNReal.ofReal δ⁻¹ := by
  rw [← lintegral_Ici_ofReal_exp_neg_mul hδ, ← lintegral_indicator measurableSet_Iic,
    ← lintegral_indicator measurableSet_Ici, ← lintegral_neg_eq_self]
  congr 1
  ext t
  simp only [indicator, mem_Iic, mem_Ici, neg_nonpos, mul_neg, neg_mul]

/-- The `Lᵖ` seminorm of `w • g`, for a nonnegative real weight `w`, is that of the
`ℝ≥0∞`-valued function `ofReal (w x) * ‖g x‖ₑ`. -/
theorem eLpNorm_ofReal_mul_eNorm {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {g : α → E}
    (hwg : AEStronglyMeasurable (fun x ↦ w x • g x) μ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ENNReal.ofReal (w x) * ‖g x‖ₑ) p μ = eLpNorm (fun x ↦ w x • g x) p μ := by
  rw [← eLpNorm_eNorm _ hwg]
  congr 1
  ext x
  rw [eNorm_smul, Real.eNorm_eq_ofReal (hw x)]

end MeasureTheory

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
  rw [lintegral_indicator measurableSet_Ici, lintegral_Ici_ofReal_exp_neg_mul hδ] at key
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
  rw [lintegral_indicator measurableSet_Iic, lintegral_Iic_ofReal_exp_mul hδ] at key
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

/-- If `e^{δ s} f'(s)` is in `Lᵖ[a, ∞)` for some `δ > 0` and `1 ≤ p ≤ ∞`, then `f'` is integrable
on `[a, ∞)`. -/
theorem integrableOn_deriv_Ici_of_eLpNorm_exp_mul_smul_ne_top {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E}
    {a : ℝ} (hf : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) ≠ ∞) :
    IntegrableOn (deriv f) (Ici a) := by
  -- Some tail `∫⁻_{[s, ∞)} ‖f'‖` is finite, since otherwise the left side of the pointwise
  -- bound would be `∞` on `[a, ∞)`.
  obtain ⟨s, hs, hfs⟩ : ∃ s, a ≤ s ∧ ∫⁻ u in Ici s, ‖deriv f u‖ₑ ≠ ∞ := by
    by_contra! H
    have hb := eLpNorm_ofReal_exp_mul_setLIntegral_Ici_le hδ (S := Ici a)
      (aestronglyMeasurable_deriv f _).eNorm hp
    rw [eLpNorm_ofReal_mul_eNorm (fun _ ↦ (exp_pos _).le)
      ((by fun_prop : Continuous fun s ↦ rexp (δ * s)).aestronglyMeasurable.smul
        (aestronglyMeasurable_deriv f _))] at hb
    have htop : eLpNorm (fun s ↦ ENNReal.ofReal (rexp (δ * s)) *
        ∫⁻ u in Ici a ∩ Ici s, ‖deriv f u‖ₑ) p (volume.restrict (Ici a)) = ∞ := by
      rw [eLpNorm_congr_ae (g := fun _ ↦ ∞) (ae_restrict_of_forall_mem measurableSet_Ici
          fun s (hs : a ≤ s) ↦ by
            rw [inter_eq_right.2 (Ici_subset_Ici.2 hs), H s hs,
              ENNReal.mul_top (ENNReal.ofReal_pos.2 (exp_pos _)).ne']),
        eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (by simp), Measure.restrict_apply_univ,
        Real.volume_Ici, eNorm_eq_self, ENNReal.top_mul]
      rcases eq_or_ne p ∞ with rfl | hp'
      · simp
      · rw [ENNReal.top_rpow_of_pos
          (one_div_pos.2 (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'))]
        simp
    rw [htop] at hb
    exact not_le.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top) hb
  have hIcc : IntegrableOn (deriv f) (Icc a s) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 (hf s hs).integrableOn_deriv_Ioc
  have hIci : IntegrableOn (deriv f) (Ici s) :=
    ⟨aestronglyMeasurable_deriv f _, hfs.lt_top⟩
  exact (hIcc.union hIci).mono_set fun u (hu : a ≤ u) ↦
    (le_total u s).imp (fun h ↦ ⟨hu, h⟩) id

/-- **Existence of the limit at `∞`**: if `f` is absolutely continuous on every `[a, b]` and
`e^{δ s} f'(s)` is in `Lᵖ[a, ∞)` for some `δ > 0` and `1 ≤ p ≤ ∞`, then `f` has a limit at `∞`,
namely `f a + ∫_{(a, ∞)} f'`. -/
theorem tendsto_atTop_of_eLpNorm_exp_mul_smul_deriv_ne_top {δ : ℝ} (hδ : 0 < δ) {f : ℝ → E}
    {a : ℝ} (hf : ∀ b, a ≤ b → AbsolutelyContinuousOnInterval f a b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hfin : eLpNorm (fun s ↦ rexp (δ * s) • deriv f s) p (volume.restrict (Ici a)) ≠ ∞) :
    Tendsto f atTop (𝓝 (f a + ∫ u in Ioi a, deriv f u)) := by
  have hint := (integrableOn_deriv_Ici_of_eLpNorm_exp_mul_smul_ne_top hδ hf hp hfin).mono_set
    Ioi_subset_Ici_self
  refine ((intervalIntegral_tendsto_integral_Ioi a hint tendsto_id).const_add (f a)).congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  rw [id_eq, (hf b hb).integral_deriv_eq_sub_of_finiteDimensional, add_sub_cancel]

end SymplecticGeometry

end

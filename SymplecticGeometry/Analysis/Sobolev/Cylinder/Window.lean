/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Integrals over the windows `I × [0, 1]` of the strip

Elementary estimates for a continuous map `f : ℝ × ℝ → G` into a normed group, integrated over the
windows `I × [0, 1]`, as they appear in the window estimates on the cylinder `ℝ × ℝ/ℤ`.

## Main results

* `Real.volume_prod_Icc_zero_one`: the volume of `I × [0, 1]` is that of `I`.
* `MeasureTheory.setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le`: by Tonelli, if
  `∫₀¹ ‖f (s, t)‖ᵖ dt ≤ Q` for every `s ∈ I`, then `∫_{I × [0, 1]} ‖f‖ᵖ ≤ |I| Q`.
* `MeasureTheory.exists_eLpNorm_le_mul_exp_of_setLIntegral_sq_le`: if
  `∫_{[s, s + 1] × [0, 1]} ‖f‖² ≤ E e^{2 l s}` for the `s ∈ T` outside a compact interval, then
  there is `C` with `‖f‖_{Lᵖ([s, s + 1] × [0, 1])} ≤ C e^{l s}` for every `s ∈ T` and every
  `p ≤ 2`. The compact interval is covered by the continuity of `f`, and the exponents `p < 2` by
  Hölder's inequality on a window of measure one
  (`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`).
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

variable {G : Type*} [NormedAddCommGroup G]

/-- The volume of the rectangle `I × [0, 1]` is the volume of `I`. -/
theorem Real.volume_prod_Icc_zero_one (I : Set ℝ) :
    volume (I ×ˢ Icc (0 : ℝ) 1) = volume I := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one]

namespace MeasureTheory

/-- **Slice bounds give a bound on a window.** If `f` is continuous, `0 ≤ p`, and
`∫₀¹ ‖f (s, t)‖ᵖ dt ≤ Q` for every `s` in a measurable set `I`, then
`∫_{I × [0, 1]} ‖f‖ᵖ ≤ |I| Q`. -/
theorem setLIntegral_enorm_rpow_prod_Icc_le_of_intervalIntegral_le {f : ℝ × ℝ → G}
    (hf : Continuous f) {I : Set ℝ} (hI : MeasurableSet I) {p Q : ℝ} (hp : 0 ≤ p)
    (hQ : ∀ s ∈ I, ∫ t in 0..1, ‖f (s, t)‖ ^ p ≤ Q) :
    ∫⁻ z in I ×ˢ Icc 0 1, ‖f z‖ₑ ^ p ≤ volume I * ENNReal.ofReal Q := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (hf.eNorm.measurable.pow_const _).aemeasurable]
  calc ∫⁻ s in I, ∫⁻ t in Icc 0 1, ‖f (s, t)‖ₑ ^ p
      ≤ ∫⁻ _ in I, ENNReal.ofReal Q := by
        refine setLIntegral_mono' hI fun s hs ↦ ?_
        have hc : Continuous fun t ↦ ‖f (s, t)‖ ^ p :=
          (by fun_prop : Continuous fun t ↦ ‖f (s, t)‖).rpow_const fun _ ↦ Or.inr hp
        calc ∫⁻ t in Icc 0 1, ‖f (s, t)‖ₑ ^ p
            = ENNReal.ofReal (∫ t in Icc 0 1, ‖f (s, t)‖ ^ p) := by
              rw [ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
                (Eventually.of_forall fun t ↦ by positivity)]
              refine lintegral_congr fun t ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]
          _ ≤ ENNReal.ofReal Q := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
              exact hQ s hs
    _ = volume I * ENNReal.ofReal Q := by rw [setLIntegral_const, mul_comm]

/-- **From `L²` bounds away from a compact interval to `Lᵖ` bounds on every window.** Let `f` be
continuous, `E ≠ ∞`, and `∫_{[s, s + 1] × [0, 1]} ‖f‖² ≤ E e^{2 l s}` for every `s ∈ T` outside
`[s₁, s₂]`. Then there is `C` such that `‖f‖_{Lᵖ([s, s + 1] × [0, 1])} ≤ C e^{l s}` for every
`p ≤ 2` and every `s ∈ T`. -/
theorem exists_eLpNorm_le_mul_exp_of_setLIntegral_sq_le {f : ℝ × ℝ → G} (hf : Continuous f)
    {T : Set ℝ} {s₁ s₂ l : ℝ} {E : ℝ≥0∞} (hE : E ≠ ∞)
    (hfar : ∀ s ∈ T, s ∉ Icc s₁ s₂ → ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (2 : ℝ) ≤
      E * ENNReal.ofReal (Real.exp (2 * (l * s)))) :
    ∃ C : ℝ, ∀ p : ℝ≥0∞, p ≤ 2 → ∀ s ∈ T,
      eLpNorm f p (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
        ENNReal.ofReal (C * Real.exp (l * s)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn (s := Icc s₁ (s₂ + 1) ×ˢ Icc 0 1) hf.continuousOn
  set E' := E + ENNReal.ofReal (B ^ 2 * Real.exp (2 * (|l| * max |s₁| |s₂|)))
  have hE' : E' ≠ ∞ := ENNReal.add_ne_top.2 ⟨hE, ENNReal.ofReal_ne_top⟩
  have hL2 : ∀ s ∈ T, ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (2 : ℝ) ≤
      E' * ENNReal.ofReal (Real.exp (2 * (l * s))) := by
    intro s hs
    by_cases hs' : s ∈ Icc s₁ s₂
    · calc ∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ z in Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (B ^ 2) := by
            refine setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ ?_
            have hzB := hB z ⟨⟨hs'.1.trans hz.1.1, hz.1.2.trans (by linarith [hs'.2])⟩, hz.2⟩
            rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hzB 2)
        _ = ENNReal.ofReal (B ^ 2) := by
            rw [setLIntegral_const, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
              add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
        _ ≤ ENNReal.ofReal (B ^ 2 * Real.exp (2 * (|l| * max |s₁| |s₂|)) *
              Real.exp (2 * (l * s))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc, ← Real.exp_add]
            refine le_mul_of_one_le_right (sq_nonneg B) (Real.one_le_exp ?_)
            have : |l * s| ≤ |l| * max |s₁| |s₂| := by
              rw [abs_mul]
              gcongr
              exact abs_le_max_abs_abs hs'.1 hs'.2
            linarith [neg_abs_le (l * s)]
        _ ≤ E' * ENNReal.ofReal (Real.exp (2 * (l * s))) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            gcongr
            exact le_add_self
    · exact (hfar s hs hs').trans (by gcongr; exact le_self_add)
  refine ⟨(E' ^ (1 / 2 : ℝ)).toReal, fun p hp s hs ↦ ?_⟩
  have : IsProbabilityMeasure (volume.restrict (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_prod_Icc_zero_one, Real.volume_Icc,
      add_sub_cancel_left, ENNReal.ofReal_one]⟩
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  calc (∫⁻ z in Icc s (s + 1) ×ˢ Icc 0 1, ‖f z‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (E' * ENNReal.ofReal (Real.exp (2 * (l * s)))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (hL2 s hs) (by norm_num)
    _ = ENNReal.ofReal ((E' ^ (1 / 2 : ℝ)).toReal * Real.exp (l * s)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hE')]
        ring_nf

end MeasureTheory

end

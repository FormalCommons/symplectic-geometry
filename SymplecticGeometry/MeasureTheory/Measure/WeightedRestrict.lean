/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Weighted measures on a set

For a measure `μ`, a set `Ω` and a weight `ψ : M → ℝ`, the weighted measure
`μ.weightedRestrict Ω ψ` (`MeasureTheory.Measure.weightedRestrict`) is `μ` restricted to `Ω`,
with density `exp (-ψ)`.
Its `Lᵖ` spaces are the weighted `Lᵖ` spaces of Hörmander's `L²` theory.

The density of smooth compactly supported functions in these spaces, on a manifold, is in
`Geometry/Manifold/WeightedL2/Basic.lean`.

## Main definitions

* `MeasureTheory.Measure.weightedRestrict μ Ω ψ`: the measure `exp (-ψ) • μ` restricted to `Ω`.

## Main results

* `MeasureTheory.ae_weightedRestrict_iff`: almost everywhere for the weighted measure is
  almost everywhere on `Ω` for `μ`.
* `MeasureTheory.integral_weightedRestrict`: integrals for the weighted measure are
  integrals over `Ω` against `exp (-ψ) • μ`; `MeasureTheory.integrable_weightedRestrict_iff`
  is the same for integrability and `MeasureTheory.lintegral_weightedRestrict` for lower
  Lebesgue integrals, also as integrals for `μ` of an indicator
  (`MeasureTheory.lintegral_weightedRestrict_eq_lintegral_indicator`).
* `MeasureTheory.lintegral_mul_exp_sub_weightedRestrict`: the lower integral of `f e^{ψ - φ}` for
  the weight `ψ` is the integral of `f e^{-φ}` over `Ω`. The factor `e^{ψ - φ}` is almost
  everywhere measurable for that weight
  (`MeasureTheory.aemeasurable_ofReal_exp_sub_weightedRestrict`).
* `MeasureTheory.Lp.eNorm_sq_weightedRestrict`: the square of the weighted `L²` norm is the
  integral of `‖u‖² e^{-ψ}` over `Ω`.
* `MeasureTheory.memLp_two_weightedRestrict_of_norm_le_mul`: a pointwise bound
  `‖s‖² e^{-ψ'} ≤ C ‖t‖² e^{-ψ}` on `Ω` carries square integrability of `t` for the weight `ψ` to
  `s` for the weight `ψ'`.
* `MeasureTheory.Lp.exists_ae_eq_indicator_weightedRestrict`: the truncation of a class for the
  weight `φ` to a set where `φ = ψ` is a class for the weight `ψ`, with no larger norm.
* `MeasureTheory.weightedRestrict_lt_top_of_isCompact`,
  `MeasureTheory.memLp_weightedRestrict_of_hasCompactSupport`: compact subsets of an open
  set `Ω` have finite weighted measure, so continuous functions with compact support in `Ω` are
  in `Lᵖ`.
* `MeasureTheory.isFiniteMeasure_weightedRestrict`: the weighted measure is finite when
  `μ Ω` is finite and the weight is bounded below on `Ω`, by Tau Ceti's
  `MeasureTheory.isFiniteMeasure_withDensity_ofReal_exp`.
* `MeasureTheory.setIntegral_norm_sq_le_exp_mul_of_setLIntegral_le`: if `w ≤ C` on a set, the
  integral of `‖g‖ ^ 2` over it is at most `e^C` times that of `‖g‖ ^ 2 e^{-w}`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {Ω s : Set M}
  {ψ : M → ℝ}

namespace Measure

/-- The measure `μ` restricted to `Ω`, with density `exp (-ψ)`: the measure of the weighted `L²`
spaces on `Ω` with weight `ψ`. -/
def weightedRestrict (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) : Measure M :=
  (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x))

theorem weightedRestrict_def (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) :
    μ.weightedRestrict Ω ψ =
      (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x)) :=
  (rfl)

end Measure

/-- The weighted measure of a measurable set `s` is the integral of `exp (-ψ)` over `s ∩ Ω`. -/
@[simp]
theorem weightedRestrict_apply (hs : MeasurableSet s) :
    μ.weightedRestrict Ω ψ s = ∫⁻ x in s ∩ Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ := by
  rw [Measure.weightedRestrict_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- For `Ω` measurable and `ψ` almost everywhere measurable on `Ω`, a set is null for the weighted
measure exactly when its part in `Ω` is null for `μ`. -/
theorem weightedRestrict_apply_eq_zero_iff (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    μ.weightedRestrict Ω ψ s = 0 ↔ μ (s ∩ Ω) = 0 := by
  rw [Measure.weightedRestrict_def, withDensity_apply_eq_zero' (by fun_prop)]
  simp [Real.exp_pos, Measure.restrict_apply' hΩ]

/-- For `ψ` almost everywhere measurable on `Ω`, a property holds almost everywhere for the
weighted measure exactly when it holds at almost every point of `Ω` for `μ`. -/
theorem ae_weightedRestrict_iff (hψ : AEMeasurable ψ (μ.restrict Ω)) {P : M → Prop} :
    (∀ᵐ x ∂μ.weightedRestrict Ω ψ, P x) ↔ ∀ᵐ x ∂μ.restrict Ω, P x := by
  rw [Measure.weightedRestrict_def, ae_withDensity_iff' (by fun_prop)]
  simp [Real.exp_pos]

/-- The weighted measure is absolutely continuous with respect to `μ` restricted to `Ω`. -/
theorem weightedRestrict_absolutelyContinuous : μ.weightedRestrict Ω ψ ≪ μ.restrict Ω := by
  rw [Measure.weightedRestrict_def]
  exact withDensity_absolutelyContinuous _ _

/-- For `Ω` measurable, almost every point for the weighted measure lies in `Ω`: the analogue of
`MeasureTheory.ae_restrict_mem`. -/
theorem ae_weightedRestrict_mem (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂μ.weightedRestrict Ω ψ, x ∈ Ω :=
  weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ)

/-- For `ψ` almost everywhere measurable on `Ω`, the integral of `F` for the weighted measure is
the integral of `exp (-ψ) • F` over `Ω`. -/
theorem integral_weightedRestrict {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (F : M → G) :
    ∫ x, F x ∂μ.weightedRestrict Ω ψ = ∫ x in Ω, Real.exp (-ψ x) • F x ∂μ := by
  rw [Measure.weightedRestrict_def]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) F

/-- For `ψ` almost everywhere measurable on `Ω`, the lower Lebesgue integral of `f ≥ 0` for the
weighted measure is the integral of `exp (-ψ) * f` over `Ω`. The function `f` need not be
measurable. -/
theorem lintegral_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω)) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.weightedRestrict Ω ψ =
      ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-ψ x)) * f x ∂μ := by
  rw [Measure.weightedRestrict_def]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f

/-- **Change of weight in a lower integral.** For `ψ` almost everywhere measurable on `Ω`, the
lower Lebesgue integral of `f * exp (ψ - φ)` for the weighted measure of weight `ψ` is the integral
of `f * exp (-φ)` over `Ω`. The function `f` need not be measurable. -/
theorem lintegral_mul_exp_sub_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω))
    (φ : M → ℝ) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x * ENNReal.ofReal (Real.exp (ψ x - φ x)) ∂μ.weightedRestrict Ω ψ =
      ∫⁻ x in Ω, f x * ENNReal.ofReal (Real.exp (-φ x)) ∂μ := by
  rw [lintegral_weightedRestrict hψ]
  refine lintegral_congr fun x ↦ ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-- For `ψ` and `φ` almost everywhere measurable on `Ω`, the factor `exp (ψ - φ)` that turns the
weight `ψ` into `φ` in `MeasureTheory.lintegral_mul_exp_sub_weightedRestrict` is almost everywhere
measurable for the weighted measure of weight `ψ`. -/
theorem aemeasurable_ofReal_exp_sub_weightedRestrict {φ : M → ℝ}
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (hφ : AEMeasurable φ (μ.restrict Ω)) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (ψ x - φ x))) (μ.weightedRestrict Ω ψ) :=
  (hψ.sub hφ).exp.ennreal_ofReal.mono_ac weightedRestrict_absolutelyContinuous

/-- For `ψ` almost everywhere measurable on `Ω`, the square of the norm of `u` in `L²` of the
weighted measure is the integral of `‖u‖² exp (-ψ)` over `Ω`. -/
theorem Lp.eNorm_sq_weightedRestrict {G : Type*} [NormedAddCommGroup G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (u : Lp G 2 (μ.weightedRestrict Ω ψ)) :
    ‖u‖ₑ ^ 2 = ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ∂μ := by
  rw [Lp.eNorm_def, TauCeti.eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _),
    lintegral_weightedRestrict hψ]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- For `Ω` measurable and `ψ` almost everywhere measurable on `Ω`, the lower Lebesgue integral of
`f ≥ 0` for the weighted measure is the integral for `μ` of `exp (-ψ) * f` extended by zero off
`Ω`. The function `f` need not be measurable. -/
theorem lintegral_weightedRestrict_eq_lintegral_indicator (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ.weightedRestrict Ω ψ =
      ∫⁻ x, Ω.indicator (fun x ↦ ENNReal.ofReal (Real.exp (-ψ x)) * f x) x ∂μ := by
  rw [lintegral_weightedRestrict hψ, lintegral_indicator hΩ]

/-- For `ψ` almost everywhere measurable on `Ω`, a function `g` is integrable for the weighted
measure exactly when `exp (-ψ) • g` is integrable over `Ω`. -/
theorem integrable_weightedRestrict_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {g : M → G} :
    Integrable g (μ.weightedRestrict Ω ψ) ↔
      Integrable (fun x ↦ Real.exp (-ψ x) • g x) (μ.restrict Ω) := by
  rw [Measure.weightedRestrict_def]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- **Change of weight.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω`, and `s`, `t`
functions with `‖s‖ ≤ a ‖t‖` and `a² exp (-ψ') ≤ C exp (-ψ)` at almost every point of `Ω`. If `t`
is square integrable for the weight `ψ` and `s` is almost everywhere strongly measurable on `Ω`,
then `s` is square integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_of_norm_le_mul {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {ψ' : M → ℝ} (hψ : AEMeasurable ψ (μ.restrict Ω))
    (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {s : M → F} {t : M → G} {a : M → ℝ} {C : ℝ}
    (hs : AEStronglyMeasurable s (μ.restrict Ω)) (ht : MemLp t 2 (μ.weightedRestrict Ω ψ))
    (hst : ∀ᵐ x ∂μ.restrict Ω, ‖s x‖ ≤ a x * ‖t x‖)
    (ha : ∀ᵐ x ∂μ.restrict Ω, a x ^ 2 * Real.exp (-ψ' x) ≤ C * Real.exp (-ψ x)) :
    MemLp s 2 (μ.weightedRestrict Ω ψ') := by
  have ht2 := (integrable_weightedRestrict_iff hψ).1
    ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).1 ht)
  rw [memLp_two_iff_integrable_sq_norm (hs.mono_ac weightedRestrict_absolutelyContinuous),
    integrable_weightedRestrict_iff hψ']
  refine (ht2.const_mul C).mono' (hψ'.neg.exp.aestronglyMeasurable.smul (hs.norm.pow 2)) ?_
  filter_upwards [hst, ha] with x h₁ h₂
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_norm, smul_eq_mul]
  calc Real.exp (-ψ' x) * ‖s x‖ ^ 2
      ≤ Real.exp (-ψ' x) * (a x * ‖t x‖) ^ 2 := by gcongr
    _ = ‖t x‖ ^ 2 * (a x ^ 2 * Real.exp (-ψ' x)) := by ring
    _ ≤ ‖t x‖ ^ 2 * (C * Real.exp (-ψ x)) := by gcongr
    _ = C * (Real.exp (-ψ x) * ‖t x‖ ^ 2) := by ring

/-- If `Ω` is measurable with finite measure and `ψ` is bounded below on `Ω`, the weighted measure
is finite: its density `exp (-ψ)` is bounded on `Ω`. -/
theorem isFiniteMeasure_weightedRestrict (hΩ : MeasurableSet Ω) (hμΩ : μ Ω ≠ (∞ : ℝ≥0∞))
    (hψ : BddBelow (ψ '' Ω)) : IsFiniteMeasure (μ.weightedRestrict Ω ψ) := by
  have : Fact (μ Ω < (∞ : ℝ≥0∞)) := ⟨hμΩ.lt_top⟩
  obtain ⟨C, hC⟩ := hψ
  rw [Measure.weightedRestrict_def]
  exact isFiniteMeasure_withDensity_ofReal_exp (M := -C)
    ((ae_restrict_mem hΩ).mono fun x hx ↦ neg_le_neg (hC (mem_image_of_mem ψ hx)))

/-- For `ψ` almost everywhere measurable on `Ω`, `μ` restricted to `Ω` is absolutely continuous
with respect to the weighted measure: both have the same null sets. -/
theorem absolutelyContinuous_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    μ.restrict Ω ≪ μ.weightedRestrict Ω ψ := by
  rw [Measure.weightedRestrict_def]
  exact absolutelyContinuous_withDensity_ofReal (by fun_prop) (ae_of_all _ fun _ ↦ Real.exp_pos _)

/-- **Change of weight by a factor.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω` and
`0 ≤ c`. If `f` is square integrable for the weight `ψ`, then `√(c exp (ψ' - ψ)) f` is square
integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul {ψ' : M → ℝ}
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {f : M → ℝ}
    (hf : MemLp f 2 (μ.weightedRestrict Ω ψ)) {c : ℝ} (hc : 0 ≤ c) :
    MemLp (fun x ↦ √(c * Real.exp (ψ' x - ψ x)) * f x) 2 (μ.weightedRestrict Ω ψ') := by
  refine memLp_two_weightedRestrict_of_norm_le_mul (a := fun x ↦ √(c * Real.exp (ψ' x - ψ x)))
    (C := c) hψ hψ' ?_ hf (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact ((hψ'.sub hψ).exp.const_mul c).sqrt.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mono_ac (absolutelyContinuous_weightedRestrict hψ))
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · refine le_of_eq ?_
    rw [Real.sq_sqrt (by positivity), mul_assoc, ← Real.exp_add]
    ring_nf

/-- **Truncation to a set where two weights agree.** Let `φ`, `ψ` be almost everywhere
measurable on `Ω`, and `s` a measurable set on which `φ = ψ`. For `u` in the weighted `L²`
space of weight `φ` on `Ω`, the truncation `s.indicator u` agrees almost everywhere on `Ω` with
some `v` in the weighted `L²` space of weight `ψ` on `Ω`, and
`∫_Ω ‖v‖² e^{-ψ} dμ ≤ ∫_Ω ‖u‖² e^{-φ} dμ`. -/
theorem Lp.exists_ae_eq_indicator_weightedRestrict {G : Type*} [NormedAddCommGroup G]
    {φ : M → ℝ} (hφ : AEMeasurable φ (μ.restrict Ω)) (hψ : AEMeasurable ψ (μ.restrict Ω))
    (hs : MeasurableSet s) (hφψ : ∀ x ∈ s, φ x = ψ x) (u : Lp G 2 (μ.weightedRestrict Ω φ)) :
    ∃ v : Lp G 2 (μ.weightedRestrict Ω ψ), (∀ᵐ x ∂μ.restrict Ω, v x = s.indicator u x) ∧
      ∫⁻ x in Ω, ‖v x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) ∂μ ≤
        ∫⁻ x in Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) ∂μ := by
  have hmem : MemLp (s.indicator u) 2 (μ.weightedRestrict Ω ψ) := by
    refine memLp_two_weightedRestrict_of_norm_le_mul (a := s.indicator 1) (C := 1) hφ hψ
      (((Lp.aestronglyMeasurable u).mono_ac (absolutelyContinuous_weightedRestrict hφ)).indicator
        hs) (Lp.memLp u) (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ s <;> simp [hx]
    · by_cases hx : x ∈ s
      · simp [hx, hφψ x hx]
      · simp [hx, (Real.exp_pos _).le]
  have hv := (ae_weightedRestrict_iff hψ).1 hmem.coeFn_toLp
  refine ⟨hmem.toLp, hv, lintegral_mono_ae (hv.mono fun x hx ↦ ?_)⟩
  rw [hx]
  by_cases hxs : x ∈ s
  · simp [hxs, hφψ x hxs]
  · simp [hxs]

variable [TopologicalSpace M]

/-- If `μ` charges every nonempty open set, the weighted measure charges every nonempty open
subset of `Ω`. -/
theorem weightedRestrict_pos_of_isOpen [μ.IsOpenPosMeasure] (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) : 0 < μ.weightedRestrict Ω ψ U := by
  rw [pos_iff_ne_zero, Ne, weightedRestrict_apply_eq_zero_iff hΩ hψ, inter_eq_left.2 hUΩ]
  exact hU.measure_ne_zero μ hne

variable [OpensMeasurableSpace M]

/-- If `μ` is locally finite, every compact subset of `Ω` has finite weighted measure: the weight
`exp (-ψ)` is bounded on a neighbourhood of finite measure of it. -/
theorem weightedRestrict_lt_top_of_isCompact [IsLocallyFiniteMeasure μ] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    μ.weightedRestrict Ω ψ K < (∞ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hψ.neg.mono hKΩ)
  obtain ⟨U, hKU, hU, hμU⟩ := hK.exists_open_superset_measure_lt_top μ
  set W := U ∩ (Ω ∩ (fun x ↦ -ψ x) ⁻¹' Iio (C + 1))
  have hW : IsOpen W := hU.inter (hψ.neg.isOpen_inter_preimage hΩ isOpen_Iio)
  have hKW : K ⊆ W := fun x hx ↦
    ⟨hKU hx, hKΩ hx, (hC (mem_image_of_mem _ hx)).trans_lt (lt_add_one C)⟩
  calc μ.weightedRestrict Ω ψ K ≤ μ.weightedRestrict Ω ψ W := measure_mono hKW
    _ = ∫⁻ x in W ∩ Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ :=
      weightedRestrict_apply hW.measurableSet
    _ ≤ ∫⁻ _ in W ∩ Ω, ENNReal.ofReal (Real.exp (C + 1)) ∂μ :=
      setLIntegral_mono measurable_const fun x hx ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx.1.2.2.le)
    _ = ENNReal.ofReal (Real.exp (C + 1)) * μ (W ∩ Ω) := setLIntegral_const _ _
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hμU)

/-- If `μ` is locally finite, a continuous function with compact support inside `Ω` is in `Lᵖ` of
the weighted measure, for every `p`. Mathlib's `Continuous.memLp_of_hasCompactSupport` does not
apply, since the weighted measure need not be finite on compact sets that leave `Ω`. -/
theorem memLp_weightedRestrict_of_hasCompactSupport [IsLocallyFiniteMeasure μ] {G : Type*}
    [NormedAddCommGroup G] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) {g : M → G}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) {p : ℝ≥0∞} :
    MemLp g p (μ.weightedRestrict Ω ψ) :=
  hg.memLp_of_hasCompactSupport_of_measure_tsupport_ne_top hgc
    (weightedRestrict_lt_top_of_isCompact hΩ hψ hgc hgΩ).ne

/-- **An unweighted `L²` bound from a weighted one.** If `w ≤ C` on a measurable set `S`, so that
the weight `e^{-w}` is at least `e^{-C}` there, and the integral of `‖g‖ₑ ^ 2 * e^{-w}` over `S`
is at most `a ≥ 0`, then the integral of `‖g‖ ^ 2` over `S` is at most `e^C * a`. -/
theorem setIntegral_norm_sq_le_exp_mul_of_setLIntegral_le {α G : Type*}
    [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup G] {g : α → G} {w : α → ℝ}
    {S : Set α} {C a : ℝ} (hS : MeasurableSet S) (ha : 0 ≤ a) (hw : ∀ y ∈ S, w y ≤ C)
    (hint : ∫⁻ y in S, ‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y)) ∂ν ≤ ENNReal.ofReal a) :
    ∫ y in S, ‖g y‖ ^ 2 ∂ν ≤ Real.exp C * a := by
  have hpt : ∀ y ∈ S, ENNReal.ofReal (‖g y‖ ^ 2) ≤ ENNReal.ofReal (Real.exp C) *
      (‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y))) := fun y hy ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_left_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine le_mul_of_one_le_right' ?_
    rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    linarith [hw y hy]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (Real.exp_pos _).le]
  calc ENNReal.ofReal (∫ y in S, ‖g y‖ ^ 2 ∂ν)
      ≤ ∫⁻ y in S, ENNReal.ofReal (‖g y‖ ^ 2) ∂ν :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (Real.exp C) *
          (‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y))) ∂ν :=
        setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (Real.exp C) *
          ∫⁻ y in S, ‖g y‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-w y)) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp C) * ENNReal.ofReal a := by gcongr

end MeasureTheory

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.LpOpen
import SymplecticGeometry.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Weighted measures on an open set

For a measure `μ`, an open set `Ω` and a weight `ψ : M → ℝ`, the weighted measure
`SymplecticGeometry.weightedRestrict μ Ω ψ` is `μ` restricted to `Ω`, with density `exp (-ψ)`.
Its `Lᵖ` spaces are the weighted `Lᵖ` spaces of Hörmander's `L²` theory.

The comparison of the weighted measure of a Riemannian volume with Haar measure in the charts is
in `Geometry/Manifold/WeightedL2/ChartComparison.lean`, and the chart readings of weighted
functions and square-integrable forms in `Geometry/Manifold/WeightedL2/ChartReading.lean`.

## Main definitions

* `SymplecticGeometry.weightedRestrict μ Ω ψ`: the measure `exp (-ψ) • μ` restricted to `Ω`.

## Main results

* `SymplecticGeometry.ae_weightedRestrict_iff`: almost everywhere for the weighted measure is
  almost everywhere on `Ω` for `μ`.
* `SymplecticGeometry.integral_weightedRestrict`: integrals for the weighted measure are
  integrals over `Ω` against `exp (-ψ) • μ`; `SymplecticGeometry.integrable_weightedRestrict_iff`
  is the same for integrability and `SymplecticGeometry.lintegral_weightedRestrict` for lower
  Lebesgue integrals.
* `SymplecticGeometry.memLp_two_weightedRestrict_of_norm_le_mul`: a pointwise bound
  `‖s‖² e^{-ψ'} ≤ C ‖t‖² e^{-ψ}` on `Ω` carries square integrability of `t` for the weight `ψ` to
  `s` for the weight `ψ'`.
* `SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`,
  `SymplecticGeometry.memLp_weightedRestrict_of_hasCompactSupport`: compact subsets of `Ω` have
  finite weighted measure, so continuous functions with compact support in `Ω` are in `Lᵖ`.
* `SymplecticGeometry.isFiniteMeasure_weightedRestrict`: the weighted measure is finite when
  `μ Ω` is finite and the weight is bounded below on `Ω`, by Tau Ceti's
  `MeasureTheory.isFiniteMeasure_withDensity_ofReal_exp`.
* `SymplecticGeometry.dense_hasCompactSupport_contMDiff_weightedRestrict`: smooth functions with
  compact support in `Ω` are dense in the weighted `Lᵖ` spaces, `1 ≤ p < ∞`, for `μ` locally
  finite, by `MeasureTheory.Lp.dense_hasCompactSupport_contMDiff_tsupport_subset`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace SymplecticGeometry

section WeightedMeasure

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {Ω s : Set M}
  {ψ : M → ℝ}

/-- The measure `μ` restricted to `Ω`, with density `exp (-ψ)`: the measure of the weighted `L²`
spaces on `Ω` with weight `ψ`. -/
def weightedRestrict (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) : Measure M :=
  (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x))

theorem weightedRestrict_def (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) :
    weightedRestrict μ Ω ψ =
      (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x)) :=
  (rfl)

/-- The weighted measure of a measurable set `s` is the integral of `exp (-ψ)` over `s ∩ Ω`. -/
theorem weightedRestrict_apply (hs : MeasurableSet s) :
    weightedRestrict μ Ω ψ s = ∫⁻ x in s ∩ Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ := by
  rw [weightedRestrict_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- For `Ω` measurable and `ψ` almost everywhere measurable on `Ω`, a set is null for the weighted
measure exactly when its part in `Ω` is null for `μ`. -/
theorem weightedRestrict_apply_eq_zero_iff (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    weightedRestrict μ Ω ψ s = 0 ↔ μ (s ∩ Ω) = 0 := by
  rw [weightedRestrict_def, withDensity_apply_eq_zero' (by fun_prop)]
  simp [Real.exp_pos, Measure.restrict_apply' hΩ]

/-- For `ψ` almost everywhere measurable on `Ω`, a property holds almost everywhere for the
weighted measure exactly when it holds at almost every point of `Ω` for `μ`. -/
theorem ae_weightedRestrict_iff (hψ : AEMeasurable ψ (μ.restrict Ω)) {P : M → Prop} :
    (∀ᵐ x ∂weightedRestrict μ Ω ψ, P x) ↔ ∀ᵐ x ∂μ.restrict Ω, P x := by
  rw [weightedRestrict_def, ae_withDensity_iff' (by fun_prop)]
  simp [Real.exp_pos]

/-- The weighted measure is absolutely continuous with respect to `μ` restricted to `Ω`. -/
theorem weightedRestrict_absolutelyContinuous : weightedRestrict μ Ω ψ ≪ μ.restrict Ω := by
  rw [weightedRestrict_def]
  exact withDensity_absolutelyContinuous _ _

/-- For `Ω` measurable, almost every point for the weighted measure lies in `Ω`: the analogue of
`MeasureTheory.ae_restrict_mem`. -/
theorem ae_weightedRestrict_mem (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂weightedRestrict μ Ω ψ, x ∈ Ω :=
  weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ)

/-- For `ψ` almost everywhere measurable on `Ω`, the integral of `F` for the weighted measure is
the integral of `exp (-ψ) • F` over `Ω`. -/
theorem integral_weightedRestrict {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (F : M → G) :
    ∫ x, F x ∂weightedRestrict μ Ω ψ = ∫ x in Ω, Real.exp (-ψ x) • F x ∂μ := by
  rw [weightedRestrict_def]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) F

/-- For `ψ` almost everywhere measurable on `Ω`, the lower Lebesgue integral of `f ≥ 0` for the
weighted measure is the integral of `exp (-ψ) * f` over `Ω`. The function `f` need not be
measurable. -/
theorem lintegral_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω)) (f : M → ℝ≥0∞) :
    ∫⁻ x, f x ∂weightedRestrict μ Ω ψ =
      ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-ψ x)) * f x ∂μ := by
  rw [weightedRestrict_def]
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f

/-- For `ψ` almost everywhere measurable on `Ω`, a function `g` is integrable for the weighted
measure exactly when `exp (-ψ) • g` is integrable over `Ω`. -/
theorem integrable_weightedRestrict_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {g : M → G} :
    Integrable g (weightedRestrict μ Ω ψ) ↔
      Integrable (fun x ↦ Real.exp (-ψ x) • g x) (μ.restrict Ω) := by
  rw [weightedRestrict_def]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- **Change of weight.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω`, and `s`, `t`
functions with `‖s‖ ≤ a ‖t‖` and `a² exp (-ψ') ≤ C exp (-ψ)` at almost every point of `Ω`. If `t`
is square integrable for the weight `ψ` and `s` is almost everywhere strongly measurable on `Ω`,
then `s` is square integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_of_norm_le_mul {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {ψ' : M → ℝ} (hψ : AEMeasurable ψ (μ.restrict Ω))
    (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {s : M → F} {t : M → G} {a : M → ℝ} {C : ℝ}
    (hs : AEStronglyMeasurable s (μ.restrict Ω)) (ht : MemLp t 2 (weightedRestrict μ Ω ψ))
    (hst : ∀ᵐ x ∂μ.restrict Ω, ‖s x‖ ≤ a x * ‖t x‖)
    (ha : ∀ᵐ x ∂μ.restrict Ω, a x ^ 2 * Real.exp (-ψ' x) ≤ C * Real.exp (-ψ x)) :
    MemLp s 2 (weightedRestrict μ Ω ψ') := by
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
    (hψ : BddBelow (ψ '' Ω)) : IsFiniteMeasure (weightedRestrict μ Ω ψ) := by
  have : Fact (μ Ω < (∞ : ℝ≥0∞)) := ⟨hμΩ.lt_top⟩
  obtain ⟨C, hC⟩ := hψ
  rw [weightedRestrict_def]
  exact isFiniteMeasure_withDensity_ofReal_exp (M := -C)
    ((ae_restrict_mem hΩ).mono fun x hx ↦ neg_le_neg (hC (mem_image_of_mem ψ hx)))

/-- For `ψ` almost everywhere measurable on `Ω`, `μ` restricted to `Ω` is absolutely continuous
with respect to the weighted measure: both have the same null sets. -/
theorem absolutelyContinuous_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    μ.restrict Ω ≪ weightedRestrict μ Ω ψ :=
  Measure.ae_le_iff_absolutelyContinuous.1 fun _ hs ↦ (ae_weightedRestrict_iff hψ).1 hs

/-- **Change of weight by a factor.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω` and
`0 ≤ c`. If `f` is square integrable for the weight `ψ`, then `√(c exp (ψ' - ψ)) f` is square
integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul {ψ' : M → ℝ}
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {f : M → ℝ}
    (hf : MemLp f 2 (weightedRestrict μ Ω ψ)) {c : ℝ} (hc : 0 ≤ c) :
    MemLp (fun x ↦ √(c * Real.exp (ψ' x - ψ x)) * f x) 2 (weightedRestrict μ Ω ψ') := by
  refine memLp_two_weightedRestrict_of_norm_le_mul (a := fun x ↦ √(c * Real.exp (ψ' x - ψ x)))
    (C := c) hψ hψ' ?_ hf (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact ((hψ'.sub hψ).exp.const_mul c).sqrt.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mono_ac (absolutelyContinuous_weightedRestrict hψ))
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · refine le_of_eq ?_
    rw [Real.sq_sqrt (by positivity), mul_assoc, ← Real.exp_add]
    ring_nf

variable [TopologicalSpace M]

/-- If `μ` charges every nonempty open set, the weighted measure charges every nonempty open
subset of `Ω`. -/
theorem weightedRestrict_pos_of_isOpen [μ.IsOpenPosMeasure] (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) : 0 < weightedRestrict μ Ω ψ U := by
  rw [pos_iff_ne_zero, Ne, weightedRestrict_apply_eq_zero_iff hΩ hψ, inter_eq_left.2 hUΩ]
  exact hU.measure_ne_zero μ hne

variable [OpensMeasurableSpace M]

/-- If `μ` is locally finite, every compact subset of `Ω` has finite weighted measure: the weight
`exp (-ψ)` is bounded on a neighbourhood of finite measure of it. -/
theorem weightedRestrict_lt_top_of_isCompact [IsLocallyFiniteMeasure μ] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    weightedRestrict μ Ω ψ K < (∞ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hψ.neg.mono hKΩ)
  obtain ⟨U, hKU, hU, hμU⟩ := hK.exists_open_superset_measure_lt_top μ
  set W := U ∩ (Ω ∩ (fun x ↦ -ψ x) ⁻¹' Iio (C + 1))
  have hW : IsOpen W := hU.inter (hψ.neg.isOpen_inter_preimage hΩ isOpen_Iio)
  have hKW : K ⊆ W := fun x hx ↦
    ⟨hKU hx, hKΩ hx, (hC (mem_image_of_mem _ hx)).trans_lt (lt_add_one C)⟩
  calc weightedRestrict μ Ω ψ K ≤ weightedRestrict μ Ω ψ W := measure_mono hKW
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
    MemLp g p (weightedRestrict μ Ω ψ) :=
  hg.memLp_of_hasCompactSupport_of_measure_tsupport_ne_top hgc
    (weightedRestrict_lt_top_of_isCompact hΩ hψ hgc hgΩ).ne

end WeightedMeasure

section WeightedDense

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure M} {Ω : Set M} {ψ : M → ℝ} {p : ℝ≥0∞}

/-- On a finite-dimensional Hausdorff second-countable manifold with a locally finite measure `μ`,
for `Ω` open, `ψ` continuous on `Ω` and `1 ≤ p < ∞`, the classes of smooth functions with compact
support inside `Ω` are dense in the weighted space `Lp F p (weightedRestrict μ Ω ψ)`. -/
theorem dense_hasCompactSupport_contMDiff_weightedRestrict [IsLocallyFiniteMeasure μ]
    (hp : p ≠ ⊤) [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) :
    Dense {u : Lp F p (weightedRestrict μ Ω ψ) | ∃ g : M → F,
      u =ᵐ[weightedRestrict μ Ω ψ] g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
        ContMDiff I 𝓘(ℝ, F) ∞ g} :=
  Lp.dense_hasCompactSupport_contMDiff_tsupport_subset I hp hΩ
    (ae_weightedRestrict_mem hΩ.measurableSet)
    fun _ hK hKΩ ↦ weightedRestrict_lt_top_of_isCompact hΩ hψ hK hKΩ

end WeightedDense

end SymplecticGeometry

end

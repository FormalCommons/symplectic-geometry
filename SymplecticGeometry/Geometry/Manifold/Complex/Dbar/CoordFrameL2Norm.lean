/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameNorm
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartReading
import SymplecticGeometry.MeasureTheory.Function.LpSection.Basic

/-!
# Weighted `L²` norms of form classes against their coordinate-frame readings

Let `M` be a manifold with a continuous Riemannian metric and its volume, `Ω ⊆ M` open, `ψ`
continuous on `Ω`, `w` the weighted measure `(riemannianVolume I M).weightedRestrict Ω ψ`,
`φ = extChartAt I x` and `K` a compact subset of `φ.target ∩ φ.symm ⁻¹' Ω`. For a class `f` of
square-integrable `1`-forms (resp. `2`-forms) for `w`, read through a representative in the
chart by `TauCeti.RoughForm.coordFrameReading b x` (resp. `coordFrameReading₂`) and cut off to
`K`, this file compares the `L²` norm of the reading for Haar measure with the norm `‖f‖ₑ` of the
class.

The reading is bounded by a constant times `‖f‖ₑ` for every class, every finite family `b` of
vectors of the model and every additive Haar measure. The reverse bound holds on a complex
manifold, for a complex basis `b`, the Haar measure of a real basis `b'`, and classes of type
`(0,1)` (resp. `(0,2)`) that vanish almost everywhere off `φ.symm '' K`. Both follow from the
comparison of `Lᵖ` norms through a chart from pointwise bounds
(`SymplecticGeometry.exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le`,
`SymplecticGeometry.exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le`), applied to the
fibre norm of the class, with the pointwise bounds of `Dbar/CoordFrameNorm.lean`. In the reverse
direction the type of the form, which holds almost everywhere for the weighted measure, is carried
to almost every point of `K` by
`SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict`.

## Main results

* `SymplecticGeometry.ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm`,
  `SymplecticGeometry.ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm`:
  the readings on `K` are bounded in `L²` by a constant times the norm of the class.
* `SymplecticGeometry.ComplexL2Form.memLp_indicator_coordFrameReading`,
  `SymplecticGeometry.ComplexL2Form.memLp_indicator_coordFrameReading₂`: the readings on `K` are
  square-integrable.
* `SymplecticGeometry.ComplexL2Form.exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading`,
  `SymplecticGeometry.ComplexL2Form.exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading₂`:
  the norm of a class of type `(0,1)` (resp. `(0,2)`) vanishing off `φ.symm '' K` is bounded by a
  constant times the `L²` norm of its readings on `K`.
* `SymplecticGeometry.ComplexL2Form.indicator_coordFrameReading_sub_ae_eq`,
  `SymplecticGeometry.ComplexL2Form.indicator_coordFrameReading₂_sub_ae_eq`: up to a null set,
  the reading on `K` of a difference of classes is the difference of their readings.
* `SymplecticGeometry.ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading_sub`,
  `SymplecticGeometry.ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading₂_sub`:
  for classes of type `(0,1)` (resp. `(0,2)`) vanishing off `φ.symm '' K`, convergence in the
  weighted space is equivalent to `L²` convergence of their readings on `K`, by the two bounds
  applied to differences.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace SymplecticGeometry

namespace ComplexL2Form

section Readings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {K : Set E} {ι : Type*} (b : ι → E) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]

/-- On a compact subset `K` of the chart image of `Ω`, the `L²` norm, for an additive Haar
measure `μ`, of the readings `RoughForm.coordFrameReading b x` of a class `f` of
square-integrable `1`-forms for the weighted measure, cut off to `K`, is at most a constant,
independent of `f`, times the norm of `f`. -/
theorem exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm [Fintype ι] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ),
      eLpNorm (K.indicator (RoughForm.coordFrameReading b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q))) 2 μ ≤ C * ‖f‖ₑ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le (V := ℝ)
    (W := ι → ℂ) 2 hΩ hψ x μ hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_coordFrameReading_le_norm_toWithHermitianGram b x hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun f ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖f q‖) _ (aestronglyMeasurable_indicator_coordFrameReading b x μ hΩ hψ
    hK.measurableSet hKD f) (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q))
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω`, the `L²` norm, for an additive Haar
measure `μ`, of the readings `RoughForm.coordFrameReading₂ b x` of a class `h` of
square-integrable `2`-forms for the weighted measure, cut off to `K`, is at most a constant,
independent of `h`, times the norm of `h`. -/
theorem exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm [Fintype ι] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ),
      eLpNorm (K.indicator (RoughForm.coordFrameReading₂ b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q))) 2 μ ≤ C * ‖h‖ₑ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le (V := ℝ)
    (W := ι → ι → ℂ) 2 hΩ hψ x μ hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_coordFrameReading₂_le_norm_toWithHermitianGram b x hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun h ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖h q‖) _ (aestronglyMeasurable_indicator_coordFrameReading₂ b x μ hΩ hψ
    hK.measurableSet hKD h) (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q))
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading b x` of a class of square-integrable `1`-forms for the weighted
measure, cut off to `K`, are square-integrable for any additive Haar measure. -/
theorem memLp_indicator_coordFrameReading [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    MemLp (K.indicator (RoughForm.coordFrameReading b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q))) 2 μ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm b x μ hΩ hψ hK hKD
  exact memLp_iff.2 ((hle f).trans_lt (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top))

/-- On a compact subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` of a class of square-integrable `2`-forms for the weighted
measure, cut off to `K`, are square-integrable for any additive Haar measure. -/
theorem memLp_indicator_coordFrameReading₂ [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    MemLp (K.indicator (RoughForm.coordFrameReading₂ b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q))) 2 μ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm b x μ hΩ hψ hK hKD
  exact memLp_iff.2 ((hle h).trans_lt (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top))

/-- On a compact subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading b x` of the difference `f - g` of two classes of square-integrable
`1`-forms for the weighted measure, cut off to `K`, agree almost everywhere, for any additive
Haar measure, with the difference of the readings of `f` and of `g`, cut off to `K`. -/
theorem indicator_coordFrameReading_sub_ae_eq (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (f g : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    K.indicator (RoughForm.coordFrameReading b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm ((f - g) q)) =ᵐ[μ]
      K.indicator (RoughForm.coordFrameReading b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) -
        K.indicator (RoughForm.coordFrameReading b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (g q)) := by
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ x μ hK hKD
      (LpSection.coeFn_sub f g))] with z hz
  by_cases hzK : z ∈ K
  · ext k
    simp only [indicator_of_mem hzK, Pi.sub_apply,
      RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin, hz hzK, map_sub,
      ContinuousAlternatingMap.sub_apply]
  · simp [indicator_of_notMem hzK]

/-- On a compact subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` of the difference `h - h'` of two classes of
square-integrable `2`-forms for the weighted measure, cut off to `K`, agree almost everywhere, for
any additive Haar measure, with the difference of the readings of `h` and of `h'`, cut off to
`K`. -/
theorem indicator_coordFrameReading₂_sub_ae_eq (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (h h' : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    K.indicator (RoughForm.coordFrameReading₂ b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm ((h - h') q)) =ᵐ[μ]
      K.indicator (RoughForm.coordFrameReading₂ b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) -
        K.indicator (RoughForm.coordFrameReading₂ b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h' q)) := by
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ x μ hK hKD
      (LpSection.coeFn_sub h h'))] with z hz
  by_cases hzK : z ∈ K
  · ext i l
    simp only [indicator_of_mem hzK, Pi.sub_apply,
      RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin, hz hzK, map_sub,
      ContinuousAlternatingMap.sub_apply]
  · simp [indicator_of_notMem hzK]

end Readings

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M} {ψ : M → ℝ} {K : Set E}
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Module.Basis ι ℂ E) (p : M)
  (b' : Module.Basis ι' ℝ E)

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, the
norm of a class `f` of square-integrable `(0,1)`-forms for the weighted measure that vanishes
almost everywhere off `φ.symm '' K` is at most a constant, independent of `f`, times the `L²`
norm, for the Haar measure of `b'`, of its readings `RoughForm.coordFrameReading b p` in the
complex basis `b`, cut off to `K`. -/
theorem exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ f : ComplexL2Form 𝓘(ℝ, E) M 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ),
      f ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) →
      (∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
        y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → f y = 0) →
      ‖f‖ₑ ≤ C * eLpNorm (K.indicator (RoughForm.coordFrameReading b p
        fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (f q))) 2
          b'.addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℝ)
    (W := ι → ℂ) (p := 2) ENNReal.ofNat_ne_top hΩ hψ p b' hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_toWithHermitianGram_le_norm_coordFrameReading b p hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun f hf hf0 ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖f q‖) _ f.aestronglyMeasurable_norm
    (hf0.mono fun y hy hyK ↦ by simp [hy hyK]) ?_
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ p b'.addHaar hK hKD
      (mem_ofType_iff.1 hf))] with z hzt hz
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (f q))
    (hzt hz)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, the
norm of a class `h` of square-integrable `(0,2)`-forms for the weighted measure that vanishes
almost everywhere off `φ.symm '' K` is at most a constant, independent of `h`, times the `L²`
norm, for the Haar measure of `b'`, of its readings `RoughForm.coordFrameReading₂ b p` in the
complex basis `b`, cut off to `K`. -/
theorem exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading₂ (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ h : ComplexL2Form 𝓘(ℝ, E) M 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ),
      h ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) →
      (∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
        y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → h y = 0) →
      ‖h‖ₑ ≤ C * eLpNorm (K.indicator (RoughForm.coordFrameReading₂ b p
        fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q))) 2
          b'.addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℝ)
    (W := ι → ι → ℂ) (p := 2) ENNReal.ofNat_ne_top hΩ hψ p b' hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂ b p hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun h hh hh0 ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖h q‖) _ h.aestronglyMeasurable_norm
    (hh0.mono fun y hy hyK ↦ by simp [hy hyK]) ?_
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ p b'.addHaar hK hKD
      (mem_ofType_iff.1 hh))] with z hzt hz
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q))
    (hzt hz)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, let
`F` be a family of classes of square-integrable `(0,1)`-forms for the weighted measure and `f`
another, all vanishing almost everywhere off `φ.symm '' K`. Then `F` tends to `f` along a filter
`l` if and only if their readings `RoughForm.coordFrameReading b p` in the complex basis `b`, cut
off to `K`, converge in `L²` for the Haar measure of `b'`. -/
theorem tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {α : Type*} {l : Filter α}
    {F : α → ComplexL2Form 𝓘(ℝ, E) M 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    {f : ComplexL2Form 𝓘(ℝ, E) M 1 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    (hF : ∀ n, F n ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (hf : f ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (hF0 : ∀ n, ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → F n y = 0)
    (hf0 : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → f y = 0) :
    Filter.Tendsto F l (nhds f) ↔ Filter.Tendsto (fun n ↦
      eLpNorm (K.indicator (RoughForm.coordFrameReading b p
          fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (F n q)) -
        K.indicator (RoughForm.coordFrameReading b p
          fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (f q)))
        2 b'.addHaar) l (nhds 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm (ψ := ψ) b p
    b'.addHaar hΩ hψ hK hKD
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading (ψ := ψ) b p b' hΩ hψ hK hKD
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub, ← eLpNorm_congr_ae
    (indicator_coordFrameReading_sub_ae_eq b p b'.addHaar hΩ hψ hK hKD (F _) f)]
  refine ⟨fun hl ↦ tendsto_nhds_bot_mono'
    (by simpa using ENNReal.Tendsto.const_mul hl (.inr hC₁)) fun n ↦ h₁ _,
    fun hl ↦ tendsto_nhds_bot_mono' (by simpa using ENNReal.Tendsto.const_mul hl (.inr hC₂))
    fun n ↦ h₂ _ (sub_mem (hF n) hf) ?_⟩
  filter_upwards [hF0 n, hf0, LpSection.coeFn_sub (F n) f] with y hy hy₀ hsub hyK
  rw [hsub, hy hyK, hy₀ hyK, sub_zero]

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, let
`H` be a family of classes of square-integrable `(0,2)`-forms for the weighted measure and `h`
another, all vanishing almost everywhere off `φ.symm '' K`. Then `H` tends to `h` along a filter
`l` if and only if their readings `RoughForm.coordFrameReading₂ b p` in the complex basis `b`, cut
off to `K`, converge in `L²` for the Haar measure of `b'`. -/
theorem tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading₂_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {α : Type*} {l : Filter α}
    {H : α → ComplexL2Form 𝓘(ℝ, E) M 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    {h : ComplexL2Form 𝓘(ℝ, E) M 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    (hH : ∀ n, H n ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (hh : h ∈ ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
      ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (hH0 : ∀ n, ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → H n y = 0)
    (hh0 : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → h y = 0) :
    Filter.Tendsto H l (nhds h) ↔ Filter.Tendsto (fun n ↦
      eLpNorm (K.indicator (RoughForm.coordFrameReading₂ b p
          fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (H n q)) -
        K.indicator (RoughForm.coordFrameReading₂ b p
          fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q)))
        2 b'.addHaar) l (nhds 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm (ψ := ψ) b p
    b'.addHaar hΩ hψ hK hKD
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading₂ (ψ := ψ) b p b' hΩ hψ hK hKD
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub, ← eLpNorm_congr_ae
    (indicator_coordFrameReading₂_sub_ae_eq b p b'.addHaar hΩ hψ hK hKD (H _) h)]
  refine ⟨fun hl ↦ tendsto_nhds_bot_mono'
    (by simpa using ENNReal.Tendsto.const_mul hl (.inr hC₁)) fun n ↦ h₁ _,
    fun hl ↦ tendsto_nhds_bot_mono' (by simpa using ENNReal.Tendsto.const_mul hl (.inr hC₂))
    fun n ↦ h₂ _ (sub_mem (hH n) hh) ?_⟩
  filter_upwards [hH0 n, hh0, LpSection.coeFn_sub (H n) h] with y hy hy₀ hsub hyK
  rw [hsub, hy hyK, hy₀ hyK, sub_zero]

end Complex

end ComplexL2Form

end SymplecticGeometry

end

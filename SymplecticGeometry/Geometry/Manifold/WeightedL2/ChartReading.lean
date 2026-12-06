/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.MeasureTheory.Measure.WeightedRestrict
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexL2Form
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
import SymplecticGeometry.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# Weighted functions and square-integrable forms read in a chart

Let `M` be a manifold with a continuous Riemannian metric and its volume, `Ω` an open subset and
`ψ` a weight continuous on `Ω`. This file collects what is known about the readings, in a
preferred chart `φ = extChartAt I x`, of classes in the weighted spaces
`Lp F p ((riemannianVolume I M).weightedRestrict Ω ψ)` and
`ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ)` of
`MeasureTheory/Measure/WeightedRestrict.lean` and
`Geometry/Manifold/Riemannian/ComplexL2Form.lean`.

A class `f` of square-integrable `k`-forms is read on vectors `v` of the model through the
pullback `y ↦ (φ⁻¹)^* f (y) (v)` by the inverse chart. Over a compact subset of the chart image
of `Ω`, this reading is bounded by a constant multiple of the Hermitian Gram norm of `f`
(`SymplecticGeometry.WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`),
and it is measurable there (`ComplexL2Form.aestronglyMeasurable_mpullbackWithin_extChartAt_symm`).
With the comparison of Haar measure and the weighted measure on compact sets of
`ChartComparison.lean` (`SymplecticGeometry.integrableOn_comp_extChartAt_symm_of_memLp`), the
reading is locally integrable on the chart image of `Ω`
(`ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm`). So are the entries
`TauCeti.RoughForm.coordFrameReading` and `TauCeti.RoughForm.coordFrameReading₂` of `1`- and
`2`-forms on a finite family of vectors, for any Haar measure
(`ComplexL2Form.locallyIntegrableOn_coordFrameReading`,
`ComplexL2Form.locallyIntegrableOn_coordFrameReading₂`), each entry being such a reading.

On a compact set, the coordinate `L¹` distance between the readings of two weighted functions,
or of two forms on fixed vectors, is at most a constant multiple of their distance in the
weighted space (`SymplecticGeometry.exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub`,
`ComplexL2Form.exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub`), by the
`L¹` norm bounds of `ChartComparison.lean`. Hence the integral of a reading against a continuous
function with compact support in the chart image of `Ω` is Lipschitz in the class
(`SymplecticGeometry.exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul`,
`ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul`), by
`MeasureTheory.lipschitzWith_setIntegral_smul`. This is what makes the weak `∂̄` operators closed,
in `Geometry/Manifold/Complex/Dbar/Closed.lean`.

## Main results

* `SymplecticGeometry.ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm`:
  square-integrable forms for the weighted measure read in a chart are locally integrable.
* `ComplexL2Form.locallyIntegrableOn_coordFrameReading`,
  `ComplexL2Form.locallyIntegrableOn_coordFrameReading₂`: the readings of square-integrable
  forms on a family of vectors are locally integrable on the chart image of `Ω`.
* `ComplexL2Form.aestronglyMeasurable_indicator_coordFrameReading`,
  `ComplexL2Form.aestronglyMeasurable_indicator_coordFrameReading₂`: these readings, cut off to a
  measurable subset of the chart image of `Ω`, are almost everywhere strongly measurable.
* `SymplecticGeometry.exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub`,
  `ComplexL2Form.exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub`:
  `L¹` distances of chart readings on compact sets are bounded by the weighted distance.
* `SymplecticGeometry.exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul`,
  `ComplexL2Form.exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul`:
  pairings of chart readings with test functions are Lipschitz in the class.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

section ChartReadings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {k : ℕ}

/-- On a compact subset `K` of the chart image of an open set `Ω`, the coordinate integral of
`‖u - u'‖` read in the preferred chart at `x` is at most a constant multiple, independent of `u`
and `u'`, of the distance between `u` and `u'` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`. -/
theorem exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub {F : Type*}
    [NormedAddCommGroup F] [LindelofSpace M] {K : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ u u' : Lp F p ((riemannianVolume I M).weightedRestrict Ω ψ),
      ∫ y in K, ‖u ((extChartAt I x).symm y) - u' ((extChartAt I x).symm y)‖
          ∂(Module.finBasis ℝ E).addHaar ≤ C * ‖u - u'‖ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (F := F) (p := p)
    Fact.out hΩ hψ x (Module.finBasis ℝ E).addHaar hK hKD
  refine ⟨C.toReal, fun u u' ↦ ?_⟩
  have hi := integrableOn_comp_extChartAt_symm_of_memLp Fact.out
    ((Lp.memLp u).sub (Lp.memLp u')) hΩ hψ x (Module.finBasis ℝ E).addHaar hK hKD
  rw [← dist_eq_norm, Lp.dist_def, ← ENNReal.toReal_mul]
  calc _ = (eLpNorm (fun y ↦ (⇑u - ⇑u') ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K)).toReal :=
        (integral_norm_eq_lintegral_eNorm hi.1).trans
          (congrArg _ (eLpNorm_one_eq_lintegral_eNorm hi.1).symm)
    _ ≤ _ := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hC (by rw [← Lp.edist_def]; exact edist_ne_top u u'))
          (hle _ ((Lp.aestronglyMeasurable u).sub (Lp.aestronglyMeasurable u')))

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, the integral over `D` of the reading of `u` times `g` is
Lipschitz in `u` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`. -/
theorem exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul [LindelofSpace M] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) {g : E → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K fun u : Lp ℂ p ((riemannianVolume I M).weightedRestrict Ω ψ) ↦
      ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
        u ((extChartAt I x).symm y) * g y ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub (F := ℂ)
    (p := p) hΩ hψ x hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * C).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun u y ↦ u ((extChartAt I x).symm y))
    (fun u ↦ locallyIntegrableOn_comp_extChartAt_symm_of_memLp Fact.out (Lp.memLp u) hΩ hψ x
      (Module.finBasis ℝ E).addHaar)
    hg.continuousOn hgc hgD hB hC

namespace ComplexL2Form

variable [SecondCountableTopology M]

/-- For a weight `ψ` continuous on an open set `Ω`, the reading of a class of square-integrable
forms for the weighted measure in the preferred chart at `x`, the pullback of a representative by
the inverse chart evaluated on `v`, is locally integrable on the chart image of `Ω` for Haar
measure. -/
theorem locallyIntegrableOn_mpullbackWithin_extChartAt_symm (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ)) (x : M)
    (v : Fin k → E) :
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
        (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) (Module.finBasis ℝ E).addHaar := by
  refine (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun K hKD hK ↦ ?_
  obtain ⟨C, hC⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  have hn := (integrableOn_comp_extChartAt_symm_of_memLp one_le_two f.memLp_norm hΩ hψ x
    (Module.finBasis ℝ E).addHaar hK hKD).const_mul (C * ∏ i, ‖v i‖)
  refine hn.mono' ((f.aestronglyMeasurable_mpullbackWithin_extChartAt_symm hΩ
    (absolutelyContinuous_weightedRestrict (hψ.aemeasurable hΩ.measurableSet)) x v).mono_set
      hKD) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  refine (congrArg norm (mpullbackWithin_apply _ _ _ y v)).trans_le ?_
  exact (hC y hy _ v).trans_eq (by ring)

/-- For a weight `ψ` continuous on an open set `Ω` and a compact subset `K` of the chart image of
`Ω` in the preferred chart at `x`, the coordinate integral over `K` of the distance between the
readings of two classes `f` and `g` of square-integrable forms for the weighted measure, evaluated
on `v`, is at most `C ∏ ‖vᵢ‖ ‖f - g‖`, for a constant `C` independent of `f`, `g` and `v`. -/
theorem exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) {K : Set E} (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ (f g : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ))
      (v : Fin k → E),
      ∫ y in K, ‖mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v -
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (g p)) y v‖
          ∂(Module.finBasis ℝ E).addHaar ≤ C * (∏ i, ‖v i‖) * ‖f - g‖ := by
  set ν := (riemannianVolume I M).weightedRestrict Ω ψ
  obtain ⟨C₁, hC₁⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  obtain ⟨C₂, hC₂, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (F := ℝ)
    (p := 2) one_le_two hΩ hψ x (Module.finBasis ℝ E).addHaar hK hKD
  refine ⟨C₁ * C₂.toReal, fun f g v ↦ ?_⟩
  -- The pointwise distance of the representatives, a real function in `L²(ν)`.
  set h : M → ℝ := fun p ↦ ‖f p - g p‖
  have hh : MemLp h 2 ν := memLp_norm_sub f.aestronglyMeasurableSection f.memLp_norm
    g.aestronglyMeasurableSection g.memLp_norm
  have hhn : eLpNorm h 2 ν = eLpNorm (fun p ↦ ‖(f - g) p‖) 2 ν :=
    eLpNorm_congr_ae (by filter_upwards [LpSection.coeFn_sub f g] with p hp; rw [hp])
  have hi := integrableOn_comp_extChartAt_symm_of_memLp one_le_two hh hΩ hψ x
    (Module.finBasis ℝ E).addHaar hK hKD
  calc _ ≤ ∫ y in K, C₁ * (∏ i, ‖v i‖) * ‖h ((extChartAt I x).symm y)‖
          ∂(Module.finBasis ℝ E).addHaar := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hi.norm.const_mul _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        refine (congrArg norm ((congrArg₂ (· - ·) (mpullbackWithin_apply _ _ _ y v)
          (mpullbackWithin_apply _ _ _ y v)).trans ?_)).trans_le
            ((hC₁ y hy (f _ - g _) v).trans_eq ?_)
        · rw [map_sub, ContinuousAlternatingMap.sub_apply]
        · rw [norm_norm]
          ring
    _ = C₁ * (∏ i, ‖v i‖) * (eLpNorm (fun y ↦ h ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K)).toReal := by
        rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hi.1,
          eLpNorm_one_eq_lintegral_eNorm hi.1]
    _ ≤ C₁ * (∏ i, ‖v i‖) * (C₂ * eLpNorm h 2 ν).toReal := by
        gcongr
        · exact ENNReal.mul_ne_top hC₂ hh.eLpNorm_ne_top
        · exact hle h hh.aestronglyMeasurable
    _ = _ := by
        rw [ENNReal.toReal_mul, hhn, ← LpSection.norm_def]
        ring

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, and vectors `v`, the integral over `D` of the reading of
`f` on `v` times `g` is Lipschitz in the class `f` of square-integrable forms for the weighted
measure on `Ω`. -/
theorem exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (v : Fin k → E) {g : E → ℂ} (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K
      fun f : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ) ↦
        ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v * g y
          ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC⟩ := exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub
    (k := k) hΩ hψ x hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * (C * ∏ i, ‖v i‖)).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun f y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
      (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
    (fun f ↦ f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x v)
    hg.continuousOn hgc hgD hB fun f f' ↦ hC f f' v

/-- For a weight `ψ` continuous on an open set `Ω`, the readings
`RoughForm.coordFrameReading b x` in the chart at `x` of (a representative of) a class `f` of
square-integrable `1`-forms for the weighted measure are locally integrable, for any Haar measure,
on the chart image of `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) {ι : Type*}
    [Fintype ι] (b : ι → E) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading b x
        fun p ↦ (WithHermitianGram.toWithHermitianGram I M 1 p).symm (f p))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun k ↦ ?_
  simp only [RoughForm.coordFrameReading_apply_eq_mpullbackWithin]
  exact (f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x
    ![b k]).integrableOn_compact_subset hKS hK

/-- For a weight `ψ` continuous on an open set `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` in the chart at `x` of (a representative of) a class `h` of
square-integrable `2`-forms for the weighted measure are locally integrable, for any Haar measure,
on the chart image of `Ω`. -/
theorem locallyIntegrableOn_coordFrameReading₂ (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) {ι : Type*}
    [Fintype ι] (b : ι → E) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading₂ b x
        fun p ↦ (WithHermitianGram.toWithHermitianGram I M 2 p).symm (h p))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun i ↦ Integrable.of_eval fun l ↦ ?_
  simp only [RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin]
  exact (h.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x
    ![b i, b l]).integrableOn_compact_subset hKS hK

/-- On a measurable subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading b x` of a class of square-integrable `1`-forms for the weighted
measure, cut off to `K`, are almost everywhere strongly measurable for any additive Haar
measure. -/
theorem aestronglyMeasurable_indicator_coordFrameReading {ι : Type*} [Finite ι] (b : ι → E)
    (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    {K : Set E} (hK : MeasurableSet K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    AEStronglyMeasurable (K.indicator (RoughForm.coordFrameReading b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q))) μ :=
  have := Fintype.ofFinite ι
  (aestronglyMeasurable_indicator_iff hK).2
    ((f.locallyIntegrableOn_coordFrameReading hΩ hψ b x μ).aestronglyMeasurable.mono_set hKD)

/-- On a measurable subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` of a class of square-integrable `2`-forms for the weighted
measure, cut off to `K`, are almost everywhere strongly measurable for any additive Haar
measure. -/
theorem aestronglyMeasurable_indicator_coordFrameReading₂ {ι : Type*} [Finite ι] (b : ι → E)
    (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    {K : Set E} (hK : MeasurableSet K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    AEStronglyMeasurable (K.indicator (RoughForm.coordFrameReading₂ b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q))) μ :=
  have := Fintype.ofFinite ι
  (aestronglyMeasurable_indicator_iff hK).2
    ((h.locallyIntegrableOn_coordFrameReading₂ hΩ hψ b x μ).aestronglyMeasurable.mono_set hKD)

end ComplexL2Form

end ChartReadings

end SymplecticGeometry

end

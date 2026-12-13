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
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.MeasureTheory.Function.LpSection.Basic

/-!
# Weighted functions and square-integrable forms read in a chart

Let `M` be a manifold with a continuous Riemannian metric and its volume, `Ω` an open subset and
`ψ` a weight. This file collects what is known about the readings, in a preferred chart
`φ = extChartAt I x`, of classes in the weighted spaces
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
`2`-forms on a finite family of vectors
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

For a finite family `b` of vectors of the model, the readings of a `1`-form (resp. `2`-form) on
`b` at points of a compact subset `K` of the chart target are bounded by a constant times its
Gram norm (`SymplecticGeometry.exists_norm_coordFrameReading_le_norm_toWithHermitianGram`), by
the bound on the pullback quoted above. With the forward comparison of `Lᵖ` norms of
`ChartComparison.lean`
(`SymplecticGeometry.exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le`), the readings of
a square-integrable class, cut off to a compact subset `K` of the chart image of `Ω`, are
square-integrable, with `L²` norm at most a constant times the norm of the class
(`ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm`). The converse bound
for forms of type `(0,k)` on a complex manifold is in
`Geometry/Manifold/Complex/Dbar/CoordFrame/L2Norm.lean`.

When the class vanishes almost everywhere off `φ.symm '' K`, its readings vanish almost
everywhere on the chart image of `Ω` off `K`
(`SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_notMem_image` of
`ChartComparison.lean`, since each reading at `z` only depends on the form at `φ.symm z`). So
they agree there with their cut-off to `K`, and are square-integrable on any set between `K`
and the chart image of `Ω`.

The statements about integrals hold for any additive Haar measure `μ` on the model, an explicit
argument of each.

The pointwise bounds of readings by the Gram norm involve no weight. The `L¹` and `L²` norm
bounds, the local integrability and the square-integrability above take `ψ` continuous on `Ω`,
since they compare the weighted measure with Haar measure on compact sets. The results on
measurability and on almost everywhere equalities need less: `ψ` almost everywhere measurable for
the volume restricted to `Ω`, which makes that restricted volume absolutely continuous with respect
to the weighted measure (`SymplecticGeometry.absolutelyContinuous_weightedRestrict`). These are
`ComplexL2Form.aestronglyMeasurable_indicator_coordFrameReading`,
`ComplexL2Form.indicator_coordFrameReading_sub_ae_eq`,
`ComplexL2Form.ae_restrict_coordFrameReading_eq_zero`,
`ComplexL2Form.coordFrameReading_ae_eq_indicator`, and their analogues for `2`-forms.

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
* `SymplecticGeometry.exists_norm_coordFrameReading_le_norm_toWithHermitianGram`,
  `SymplecticGeometry.exists_norm_coordFrameReading₂_le_norm_toWithHermitianGram`: the readings
  of every `1`-form (resp. `2`-form) on a compact set are bounded by a constant times its Gram
  norm.
* `ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm`,
  `ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm`,
  `ComplexL2Form.memLp_indicator_coordFrameReading`,
  `ComplexL2Form.memLp_indicator_coordFrameReading₂`: the readings of square-integrable classes,
  cut off to a compact subset of the chart image of `Ω`, are square-integrable, with `L²` norm
  bounded by a constant times the norm of the class.
* `ComplexL2Form.indicator_coordFrameReading_sub_ae_eq`,
  `ComplexL2Form.indicator_coordFrameReading₂_sub_ae_eq`: up to a null set, the reading on `K`
  of a difference of classes is the difference of their readings.
* `ComplexL2Form.ae_restrict_coordFrameReading_eq_zero`,
  `ComplexL2Form.coordFrameReading_ae_eq_indicator`,
  `ComplexL2Form.memLp_restrict_coordFrameReading`, and their analogues for `2`-forms: for a
  class vanishing almost everywhere off `φ.symm '' K`, its readings vanish almost everywhere off
  `K` on the chart image of `Ω`, equal their cut-off to `K` there, and are square-integrable on
  every set between `K` and the chart image of `Ω`.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV and §5.2.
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
and `u'`, of the distance between `u` and `u'` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`
and any additive Haar measure `μ` on the model. -/
theorem exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub {F : Type*}
    [NormedAddCommGroup F] [LindelofSpace M] {K : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ u u' : Lp F p ((riemannianVolume I M).weightedRestrict Ω ψ),
      ∫ y in K, ‖u ((extChartAt I x).symm y) - u' ((extChartAt I x).symm y)‖ ∂μ ≤
        C * ‖u - u'‖ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (V := F) (p := p)
    Fact.out hΩ hψ x μ hK hKD
  refine ⟨C.toReal, fun u u' ↦ ?_⟩
  have hi := integrableOn_comp_extChartAt_symm_of_memLp Fact.out
    ((Lp.memLp u).sub (Lp.memLp u')) hΩ hψ x μ hK hKD
  rw [← dist_eq_norm, Lp.dist_def, ← ENNReal.toReal_mul]
  calc _ = (eLpNorm (fun y ↦ (⇑u - ⇑u') ((extChartAt I x).symm y)) 1 (μ.restrict K)).toReal :=
        (integral_norm_eq_lintegral_eNorm hi.1).trans
          (congrArg _ (eLpNorm_one_eq_lintegral_eNorm hi.1).symm)
    _ ≤ _ := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hC (by rw [← Lp.edist_def]; exact edist_ne_top u u'))
          (hle _)

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, the integral over `D` of the reading of `u` times `g` is
Lipschitz in `u` in the weighted `Lᵖ` space on `Ω`, for `1 ≤ p`, the integral being for any additive
Haar measure `μ` on the model. -/
theorem exists_lipschitzWith_setIntegral_comp_extChartAt_symm_mul [LindelofSpace M] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E)
    [μ.IsAddHaarMeasure] {g : E → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K fun u : Lp ℂ p ((riemannianVolume I M).weightedRestrict Ω ψ) ↦
      ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
        u ((extChartAt I x).symm y) * g y ∂μ := by
  obtain ⟨C, hC⟩ := exists_integral_norm_comp_extChartAt_symm_sub_le_mul_norm_sub (F := ℂ)
    (p := p) hΩ hψ x μ hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * C).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun u y ↦ u ((extChartAt I x).symm y))
    (fun u ↦ locallyIntegrableOn_comp_extChartAt_symm_of_memLp Fact.out (Lp.memLp u) hΩ hψ x μ)
    hg.continuousOn hgc hgD hB hC

namespace ComplexL2Form

variable [SecondCountableTopology M]

/-- For a weight `ψ` continuous on an open set `Ω`, the reading of a class of square-integrable
forms for the weighted measure in the preferred chart at `x`, the pullback of a representative by
the inverse chart evaluated on `v`, is locally integrable on the chart image of `Ω` for any
additive Haar measure `μ` on the model. -/
theorem locallyIntegrableOn_mpullbackWithin_extChartAt_symm (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ)) (x : M)
    (v : Fin k → E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
        (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun K hKD hK ↦ ?_
  obtain ⟨C, hC⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  have hn := (integrableOn_comp_extChartAt_symm_of_memLp one_le_two f.memLp_norm hΩ hψ x μ hK
    hKD).const_mul (C * ∏ i, ‖v i‖)
  refine hn.mono' ((f.aestronglyMeasurable_mpullbackWithin_extChartAt_symm hΩ
    (absolutelyContinuous_weightedRestrict (hψ.aemeasurable hΩ.measurableSet)) x v μ).mono_set
      hKD) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  refine (congrArg norm (mpullbackWithin_apply _ _ _ y v)).trans_le ?_
  exact (hC y hy _ v).trans_eq (by ring)

/-- For a weight `ψ` continuous on an open set `Ω` and a compact subset `K` of the chart image of
`Ω` in the preferred chart at `x`, the coordinate integral over `K` of the distance between the
readings of two classes `f` and `g` of square-integrable forms for the weighted measure, evaluated
on `v`, is at most `C ∏ ‖vᵢ‖ ‖f - g‖`, for a constant `C` independent of `f`, `g` and `v`. The
coordinate integral is for any additive Haar measure `μ` on the model. -/
theorem exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] {K : Set E}
    (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ, ∀ (f g : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ))
      (v : Fin k → E),
      ∫ y in K, ‖mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v -
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (g p)) y v‖ ∂μ ≤
        C * (∏ i, ‖v i‖) * ‖f - g‖ := by
  set ν := (riemannianVolume I M).weightedRestrict Ω ψ
  obtain ⟨C₁, hC₁⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  obtain ⟨C₂, hC₂, hle⟩ := exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm (V := ℝ)
    (p := 2) one_le_two hΩ hψ x μ hK hKD
  refine ⟨C₁ * C₂.toReal, fun f g v ↦ ?_⟩
  -- The pointwise distance of the representatives, a real function in `L²(ν)`.
  set h : M → ℝ := fun p ↦ ‖f p - g p‖
  have hh : MemLp h 2 ν := memLp_norm_sub f.aestronglyMeasurableSection f.memLp_norm
    g.aestronglyMeasurableSection g.memLp_norm
  have hhn : eLpNorm h 2 ν = eLpNorm (fun p ↦ ‖(f - g) p‖) 2 ν :=
    eLpNorm_congr_ae (by filter_upwards [LpSection.coeFn_sub f g] with p hp; rw [hp])
  have hi := integrableOn_comp_extChartAt_symm_of_memLp one_le_two hh hΩ hψ x μ hK hKD
  calc _ ≤ ∫ y in K, C₁ * (∏ i, ‖v i‖) * ‖h ((extChartAt I x).symm y)‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (hi.norm.const_mul _) ?_
        filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
        refine (congrArg norm ((congrArg₂ (· - ·) (mpullbackWithin_apply _ _ _ y v)
          (mpullbackWithin_apply _ _ _ y v)).trans ?_)).trans_le
            ((hC₁ y hy (f _ - g _) v).trans_eq ?_)
        · rw [map_sub, sub_apply]
        · rw [norm_norm]
          ring
    _ = C₁ * (∏ i, ‖v i‖) * (eLpNorm (fun y ↦ h ((extChartAt I x).symm y)) 1
          (μ.restrict K)).toReal := by
        rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hi.1,
          eLpNorm_one_eq_lintegral_eNorm hi.1]
    _ ≤ C₁ * (∏ i, ‖v i‖) * (C₂ * eLpNorm h 2 ν).toReal := by
        gcongr
        · exact ENNReal.mul_ne_top hC₂ hh.eLpNorm_ne_top
        · exact hle h
    _ = _ := by
        rw [ENNReal.toReal_mul, hhn, ← LpSection.norm_def]
        ring

/-- For a continuous `g : E → ℂ` with compact support inside the chart image `D` of an open set
`Ω` in the preferred chart at `x`, and vectors `v`, the integral over `D` of the reading of
`f` on `v` times `g` is Lipschitz in the class `f` of square-integrable forms for the weighted
measure on `Ω`, the integral being for any additive Haar measure `μ` on the model. -/
theorem exists_lipschitzWith_setIntegral_mpullbackWithin_extChartAt_symm_mul (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (v : Fin k → E)
    {g : E → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgD : tsupport g ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ K, LipschitzWith K
      fun f : ComplexL2Form I M k ((riemannianVolume I M).weightedRestrict Ω ψ) ↦
        ∫ y in (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
            (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v * g y ∂μ := by
  obtain ⟨C, hC⟩ := exists_integral_norm_mpullbackWithin_extChartAt_symm_sub_le_mul_norm_sub
    (k := k) hΩ hψ x μ hgc hgD
  obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
  refine ⟨(B * (C * ∏ i, ‖v i‖)).toNNReal, ?_⟩
  simpa only [smul_eq_mul, mul_comm (g _)] using lipschitzWith_setIntegral_smul
    (R := fun f y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
      (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
    (fun f ↦ f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x v μ)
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
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun k ↦ ?_
  simp only [RoughForm.coordFrameReading_apply_eq_mpullbackWithin]
  exact (f.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x ![b k]
    μ).integrableOn_compact_subset hKS hK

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
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun i ↦ Integrable.of_eval fun l ↦ ?_
  simp only [RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin]
  exact (h.locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ x ![b i, b l]
    μ).integrableOn_compact_subset hKS hK

/-- On a measurable subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading b x` of a class of square-integrable `1`-forms for the weighted
measure, cut off to `K`, are almost everywhere strongly measurable for any additive Haar
measure. -/
theorem aestronglyMeasurable_indicator_coordFrameReading {ι : Type*} [Finite ι] (b : ι → E)
    (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω)) {K : Set E} (hK : MeasurableSet K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    AEStronglyMeasurable (K.indicator (RoughForm.coordFrameReading b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q))) μ := by
  refine (aestronglyMeasurable_indicator_iff hK).2 (AEMeasurable.aestronglyMeasurable ?_)
  refine (aemeasurable_pi_iff.2 fun k ↦ ?_).mono_set hKD
  simp only [RoughForm.coordFrameReading_apply_eq_mpullbackWithin]
  exact (f.aestronglyMeasurable_mpullbackWithin_extChartAt_symm hΩ
    (absolutelyContinuous_weightedRestrict hψ) x ![b k] μ).aemeasurable

/-- On a measurable subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` of a class of square-integrable `2`-forms for the weighted
measure, cut off to `K`, are almost everywhere strongly measurable for any additive Haar
measure. -/
theorem aestronglyMeasurable_indicator_coordFrameReading₂ {ι : Type*} [Finite ι] (b : ι → E)
    (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω)) {K : Set E} (hK : MeasurableSet K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    AEStronglyMeasurable (K.indicator (RoughForm.coordFrameReading₂ b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q))) μ := by
  refine (aestronglyMeasurable_indicator_iff hK).2 (AEMeasurable.aestronglyMeasurable ?_)
  refine (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun l ↦ ?_).mono_set hKD
  simp only [RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin]
  exact (h.aestronglyMeasurable_mpullbackWithin_extChartAt_symm hΩ
    (absolutelyContinuous_weightedRestrict hψ) x ![b i, b l] μ).aemeasurable

end ComplexL2Form

end ChartReadings

section CoordFrameReadingNorm

open WithHermitianGram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {ι : Type*} [Fintype ι] (b : ι → E) (p : M)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The readings of a `1`-form against its Gram norm.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`1`-form `f`, the readings `RoughForm.coordFrameReading b p f z` of `f` on the vectors `b k` have
norm at most `C` times the Hermitian Gram norm of `f` at `φ.symm z`. -/
theorem exists_norm_coordFrameReading_le_norm_toWithHermitianGram {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ f : RoughForm I M ℂ 1,
      ‖RoughForm.coordFrameReading b p f z‖ ≤
        C * ‖toWithHermitianGram I M 1 ((extChartAt I p).symm z)
          (f ((extChartAt I p).symm z))‖ := by
  obtain ⟨C, hC⟩ := exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le (k := 1) (M := M) p hK
    hKt
  refine ⟨C * ∑ l, ‖b l‖, fun z hz f ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_⟩
  have h := hC z hz (toWithHermitianGram I M 1 _ (f ((extChartAt I p).symm z)))
    ![b l]
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  rw [RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin]
  have hl : ‖b l‖ ≤ ∑ l, ‖b l‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  calc _ ≤ C * ‖toWithHermitianGram I M 1 _ (f ((extChartAt I p).symm z))‖ *
        ∏ i, ‖![b l] i‖ := by
        convert h using 3
        ext i
        fin_cases i
        rfl
    _ ≤ _ := by
        rw [Fin.prod_univ_one, Matrix.cons_val_zero, mul_right_comm]
        gcongr

/-- **The readings of a `2`-form against its Gram norm.** Let `φ` be the chart at `p` and `K` a
compact subset of its target. There is a constant `C` such that, for every `z ∈ K` and every rough
`2`-form `h`, the readings `RoughForm.coordFrameReading₂ b p h z` of `h` on the pairs of vectors
`(b i, b l)` have norm at most `C` times the Hermitian Gram norm of `h` at `φ.symm z`. -/
theorem exists_norm_coordFrameReading₂_le_norm_toWithHermitianGram {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt I p).target) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ h : RoughForm I M ℂ 2,
      ‖RoughForm.coordFrameReading₂ b p h z‖ ≤
        C * ‖toWithHermitianGram I M 2 ((extChartAt I p).symm z)
          (h ((extChartAt I p).symm z))‖ := by
  obtain ⟨C, hC⟩ := exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le (k := 2) (M := M) p hK
    hKt
  refine ⟨C * (∑ l, ‖b l‖) ^ 2, fun z hz h ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun i ↦ (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_⟩
  have h' := hC z hz (toWithHermitianGram I M 2 _ (h ((extChartAt I p).symm z)))
    ![b i, b l]
  rw [ContinuousLinearEquiv.symm_apply_apply] at h'
  rw [RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin]
  have hl (l : ι) : ‖b l‖ ≤ ∑ l, ‖b l‖ :=
    Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)
  calc _ ≤ C * ‖toWithHermitianGram I M 2 _ (h ((extChartAt I p).symm z))‖ *
        ∏ j, ‖![b i, b l] j‖ := by
        convert h' using 3
        ext j
        fin_cases j <;> rfl
    _ ≤ _ := by
        rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
          mul_right_comm, sq]
        gcongr
        · exact hl i
        · exact hl l

end CoordFrameReadingNorm

namespace ComplexL2Form

section CoordFrameReadingL2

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
  refine hle A (fun q ↦ ‖f q‖) _ (aestronglyMeasurable_indicator_coordFrameReading b x μ hΩ
    (hψ.aemeasurable hΩ.measurableSet) hK.measurableSet hKD f)
    (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)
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
  refine hle A (fun q ↦ ‖h q‖) _ (aestronglyMeasurable_indicator_coordFrameReading₂ b x μ hΩ
    (hψ.aemeasurable hΩ.measurableSet) hK.measurableSet hKD h)
    (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)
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
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hle f).trans_lt (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top))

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
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((hle h).trans_lt (ENNReal.mul_lt_top hC.lt_top eNorm_lt_top))

/-- On a subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading b x` of the difference `f - g` of two classes of square-integrable
`1`-forms for the weighted measure, cut off to `K`, agree almost everywhere, for any additive
Haar measure, with the difference of the readings of `f` and of `g`, cut off to `K`. -/
theorem indicator_coordFrameReading_sub_ae_eq (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (f g : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    K.indicator (RoughForm.coordFrameReading b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm ((f - g) q)) =ᵐ[μ]
      K.indicator (RoughForm.coordFrameReading b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) -
        K.indicator (RoughForm.coordFrameReading b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (g q)) := by
  filter_upwards [(ae_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ x μ
    (LpSection.coeFn_sub f g)).mono
      fun _ hP hz ↦ hP (hKD hz)] with z hz
  by_cases hzK : z ∈ K
  · rw [Pi.sub_apply, indicator_of_mem hzK, indicator_of_mem hzK, indicator_of_mem hzK,
      ← Pi.sub_apply, ← RoughForm.coordFrameReading_sub]
    exact RoughForm.coordFrameReading_congr b x (by rw [Pi.sub_apply, hz hzK, map_sub])
  · simp [indicator_of_notMem hzK]

/-- On a subset `K` of the chart image of `Ω`, the readings
`RoughForm.coordFrameReading₂ b x` of the difference `h - h'` of two classes of
square-integrable `2`-forms for the weighted measure, cut off to `K`, agree almost everywhere, for
any additive Haar measure, with the difference of the readings of `h` and of `h'`, cut off to
`K`. -/
theorem indicator_coordFrameReading₂_sub_ae_eq (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    (h h' : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)) :
    K.indicator (RoughForm.coordFrameReading₂ b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm ((h - h') q)) =ᵐ[μ]
      K.indicator (RoughForm.coordFrameReading₂ b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) -
        K.indicator (RoughForm.coordFrameReading₂ b x
          fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h' q)) := by
  filter_upwards [(ae_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ x μ
    (LpSection.coeFn_sub h h')).mono
      fun _ hP hz ↦ hP (hKD hz)] with z hz
  by_cases hzK : z ∈ K
  · rw [Pi.sub_apply, indicator_of_mem hzK, indicator_of_mem hzK, indicator_of_mem hzK,
      ← Pi.sub_apply, ← RoughForm.coordFrameReading₂_sub]
    exact RoughForm.coordFrameReading₂_congr b x (by rw [Pi.sub_apply, hz hzK, map_sub])
  · simp [indicator_of_notMem hzK]


/-- Let `K` be a subset of the target of the preferred chart `φ` at `x`. If a class `f` of
square-integrable `1`-forms for the weighted measure vanishes almost everywhere off `φ.symm '' K`,
then its readings `RoughForm.coordFrameReading b x` vanish at almost every point of the chart
image of `Ω` off `K`, for any additive Haar measure. -/
theorem ae_restrict_coordFrameReading_eq_zero (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKt : K ⊆ (extChartAt I x).target)
    {f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hf : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → f q = 0) :
    ∀ᵐ z ∂μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω), z ∉ K →
      RoughForm.coordFrameReading b x
        (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) z = 0 :=
  (ae_restrict_comp_extChartAt_symm_of_ae_notMem_image hΩ hψ x
    μ hKt hf).mono fun z hz hzK ↦ by
    ext k
    rw [Pi.zero_apply, RoughForm.coordFrameReading_apply_eq_apply_mfderivWithin, hz hzK, map_zero,
      FunLike.coe_zero, Pi.zero_apply]

/-- Let `K` be a subset of the target of the preferred chart `φ` at `x`. If a class `h` of
square-integrable `2`-forms for the weighted measure vanishes almost everywhere off `φ.symm '' K`,
then its readings `RoughForm.coordFrameReading₂ b x` vanish at almost every point of the chart
image of `Ω` off `K`, for any additive Haar measure. -/
theorem ae_restrict_coordFrameReading₂_eq_zero (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKt : K ⊆ (extChartAt I x).target)
    {h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hh : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → h q = 0) :
    ∀ᵐ z ∂μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω), z ∉ K →
      RoughForm.coordFrameReading₂ b x
        (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) z = 0 :=
  (ae_restrict_comp_extChartAt_symm_of_ae_notMem_image hΩ hψ x
    μ hKt hh).mono fun z hz hzK ↦ by
    ext i l
    rw [Pi.zero_apply, Pi.zero_apply,
      RoughForm.coordFrameReading₂_apply_eq_apply_mfderivWithin, hz hzK, map_zero,
      FunLike.coe_zero, Pi.zero_apply]

/-- Let `K` be a subset of the target of the preferred chart `φ` at `x`. The readings
`RoughForm.coordFrameReading b x` of a class of square-integrable `1`-forms for the weighted
measure that vanishes almost everywhere off `φ.symm '' K` agree almost everywhere on the chart
image of `Ω`, for any additive Haar measure, with their cut-off to `K`. -/
theorem coordFrameReading_ae_eq_indicator (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKt : K ⊆ (extChartAt I x).target)
    {f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hf : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → f q = 0) :
    RoughForm.coordFrameReading b x
        (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) =ᵐ[μ.restrict
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)]
      K.indicator (RoughForm.coordFrameReading b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) :=
  (ae_restrict_coordFrameReading_eq_zero b x μ hΩ hψ hKt hf).mono fun _ hz ↦
    (indicator_apply_eq_self.2 hz).symm

/-- Let `K` be a subset of the target of the preferred chart `φ` at `x`. The readings
`RoughForm.coordFrameReading₂ b x` of a class of square-integrable `2`-forms for the weighted
measure that vanishes almost everywhere off `φ.symm '' K` agree almost everywhere on the chart
image of `Ω`, for any additive Haar measure, with their cut-off to `K`. -/
theorem coordFrameReading₂_ae_eq_indicator (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω))
    (hKt : K ⊆ (extChartAt I x).target)
    {h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hh : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → h q = 0) :
    RoughForm.coordFrameReading₂ b x
        (fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) =ᵐ[μ.restrict
          ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)]
      K.indicator (RoughForm.coordFrameReading₂ b x
        fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) :=
  (ae_restrict_coordFrameReading₂_eq_zero b x μ hΩ hψ hKt hh).mono fun _ hz ↦
    (indicator_apply_eq_self.2 hz).symm

/-- Let `K` be a compact subset of the chart image of `Ω` under the preferred chart `φ` at `x`,
and `D` a set between `K` and the chart image of `Ω`. The readings
`RoughForm.coordFrameReading b x` of a class of square-integrable `1`-forms for the weighted
measure that vanishes almost everywhere off `φ.symm '' K` are square-integrable on `D` for any
additive Haar measure. -/
theorem memLp_restrict_coordFrameReading [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) {D : Set E} (hKD : K ⊆ D)
    (hD : D ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    {f : ComplexL2Form I M 1 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hf : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → f q = 0) :
    MemLp (RoughForm.coordFrameReading b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 1 q).symm (f q)) 2 (μ.restrict D) :=
  ((memLp_indicator_coordFrameReading b x μ hΩ hψ hK (hKD.trans hD) f).restrict D).ae_eq
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hD
      (coordFrameReading_ae_eq_indicator b x μ hΩ (hψ.aemeasurable hΩ.measurableSet)
        (fun _ hz ↦ (hD (hKD hz)).1) hf)))

/-- Let `K` be a compact subset of the chart image of `Ω` under the preferred chart `φ` at `x`,
and `D` a set between `K` and the chart image of `Ω`. The readings
`RoughForm.coordFrameReading₂ b x` of a class of square-integrable `2`-forms for the weighted
measure that vanishes almost everywhere off `φ.symm '' K` are square-integrable on `D` for any
additive Haar measure. -/
theorem memLp_restrict_coordFrameReading₂ [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) {D : Set E} (hKD : K ⊆ D)
    (hD : D ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)
    {h : ComplexL2Form I M 2 ((riemannianVolume I M).weightedRestrict Ω ψ)}
    (hh : ∀ᵐ q ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      q ∉ (extChartAt I x).symm '' K → h q = 0) :
    MemLp (RoughForm.coordFrameReading₂ b x
      fun q ↦ (WithHermitianGram.toWithHermitianGram I M 2 q).symm (h q)) 2 (μ.restrict D) :=
  ((memLp_indicator_coordFrameReading₂ b x μ hΩ hψ hK (hKD.trans hD) h).restrict D).ae_eq
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hD
      (coordFrameReading₂_ae_eq_indicator b x μ hΩ (hψ.aemeasurable hΩ.measurableSet)
        (fun _ hz ↦ (hD (hKD hz)).1) hh)))
end CoordFrameReadingL2

end ComplexL2Form

end SymplecticGeometry

end

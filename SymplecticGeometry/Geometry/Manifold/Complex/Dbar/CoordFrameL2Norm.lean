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
# Weighted `L²` norms of `(0,k)`-form classes against their coordinate-frame readings

Let `M` be a complex manifold modelled on `E` with a continuous Riemannian metric and its volume,
`Ω ⊆ M` open, `ψ` continuous on `Ω`, `w` the weighted measure
`(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ`, `φ = extChartAt 𝓘(ℝ, E) p` and `K` a
compact subset of `φ.target ∩ φ.symm ⁻¹' Ω`. For a class `f` of square-integrable `1`-forms
(resp. `2`-forms) for `w` of type `(0,1)` (resp. `(0,2)`) that vanishes almost everywhere off
`φ.symm '' K`, this file bounds `‖f‖ₑ` by a constant times the `L²` norm, for any additive Haar
measure `μ` on `E`, of its readings `TauCeti.RoughForm.coordFrameReading b p`
(resp. `coordFrameReading₂`) in a complex basis `b`, cut off to `K`.

The reverse bound, which needs no complex structure, is in
`Geometry/Manifold/WeightedL2/ChartReading.lean`
(`SymplecticGeometry.ComplexL2Form.exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm`).

The bound follows from the comparison of `Lᵖ` norms through a chart from pointwise bounds
(`SymplecticGeometry.exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le`), applied to the
fibre norm of the class, with the pointwise bounds of `Dbar/CoordFrameNorm.lean`. The type of the
form, which holds almost everywhere for `w`, is carried to almost every point of `K` by
`SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict`.

## Main results

* `SymplecticGeometry.ComplexL2Form.exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading`,
  `SymplecticGeometry.ComplexL2Form.exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading₂`:
  the norm of a class of type `(0,1)` (resp. `(0,2)`) vanishing off `φ.symm '' K` is bounded by a
  constant times the `L²` norm of its readings on `K`.
* `SymplecticGeometry.ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading_sub`,
  `SymplecticGeometry.ComplexL2Form.tendsto_iff_tendsto_eLpNorm_indicator_coordFrameReading₂_sub`:
  for classes of type `(0,1)` (resp. `(0,2)`) vanishing off `φ.symm '' K`, convergence in the
  weighted space is equivalent to `L²` convergence of their readings on `K`, by the two bounds
  applied to differences
  (with `SymplecticGeometry.ComplexL2Form.indicator_coordFrameReading_sub_ae_eq` of
  `ChartReading.lean`).

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace SymplecticGeometry

namespace ComplexL2Form

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M} {ψ : M → ℝ} {K : Set E}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ E) (p : M) (μ : Measure E) [μ.IsAddHaarMeasure]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, the
norm of a class `f` of square-integrable `(0,1)`-forms for the weighted measure that vanishes
almost everywhere off `φ.symm '' K` is at most a constant, independent of `f`, times the `L²`
norm, for an additive Haar measure `μ`, of its readings `RoughForm.coordFrameReading b p` in the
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
        fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (f q))) 2 μ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℝ)
    (W := ι → ℂ) (p := 2) ENNReal.ofNat_ne_top hΩ hψ p μ hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_toWithHermitianGram_le_norm_coordFrameReading b p hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun f hf hf0 ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖f q‖) _ f.aestronglyMeasurable_norm
    (hf0.mono fun y hy hyK ↦ by simp [hy hyK]) ?_
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ p μ hK hKD
      (mem_ofType_iff.1 hf))] with z hzt hz
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 1 q).symm (f q))
    (hzt hz)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, the
norm of a class `h` of square-integrable `(0,2)`-forms for the weighted measure that vanishes
almost everywhere off `φ.symm '' K` is at most a constant, independent of `h`, times the `L²`
norm, for an additive Haar measure `μ`, of its readings `RoughForm.coordFrameReading₂ b p` in the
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
        fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q))) 2 μ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℝ)
    (W := ι → ι → ℂ) (p := 2) ENNReal.ofNat_ne_top hΩ hψ p μ hK hKD
  obtain ⟨A, hA⟩ :=
    exists_norm_toWithHermitianGram_le_norm_coordFrameReading₂ b p hK fun z hz ↦ (hKD hz).1
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun h hh hh0 ↦ ?_⟩
  rw [LpSection.eNorm_def]
  refine hle A (fun q ↦ ‖h q‖) _ h.aestronglyMeasurable_norm
    (hh0.mono fun y hy hyK ↦ by simp [hy hyK]) ?_
  filter_upwards [(ae_restrict_iff' hK.measurableSet).1
    (ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ p μ hK hKD
      (mem_ofType_iff.1 hh))] with z hzt hz
  rw [indicator_of_mem hz, norm_norm]
  have := hA z hz (fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q))
    (hzt hz)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, let
`F` be a family of classes of square-integrable `(0,1)`-forms for the weighted measure and `f`
another, all vanishing almost everywhere off `φ.symm '' K`. Then `F` tends to `f` along a filter
`l` if and only if their readings `RoughForm.coordFrameReading b p` in the complex basis `b`, cut
off to `K`, converge in `L²` for the additive Haar measure `μ`. -/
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
        2 μ) l (nhds 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_indicator_coordFrameReading_le_mul_eNorm (ψ := ψ) b p
    μ hΩ hψ hK hKD
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading (ψ := ψ) b p μ hΩ hψ hK hKD
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub, ← eLpNorm_congr_ae
    (indicator_coordFrameReading_sub_ae_eq b p μ hΩ hψ hK hKD (F _) f)]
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
off to `K`, converge in `L²` for the additive Haar measure `μ`. -/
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
        2 μ) l (nhds 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_indicator_coordFrameReading₂_le_mul_eNorm (ψ := ψ) b p
    μ hΩ hψ hK hKD
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eNorm_le_mul_eLpNorm_indicator_coordFrameReading₂ (ψ := ψ) b p μ hΩ hψ hK hKD
  rw [tendsto_iff_edist_tendsto_0]
  simp_rw [eDist_eq_eNorm_sub, ← eLpNorm_congr_ae
    (indicator_coordFrameReading₂_sub_ae_eq b p μ hΩ hψ hK hKD (H _) h)]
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

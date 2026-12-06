/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.WeightedL2.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# The weighted measure against Haar measure in a chart

Let `M` carry a continuous Riemannian metric with volume `riemannianVolume I M`, let `Ω ⊆ M` be
open, `ψ` continuous on `Ω`, `φ = extChartAt I x` a preferred chart and `K` a compact subset of
`φ.target ∩ φ.symm ⁻¹' Ω`. This file compares integrals for the weighted measure
`SymplecticGeometry.weightedRestrict (riemannianVolume I M) Ω ψ` with integrals over `K` of
readings through `φ.symm`, for Haar measure on the model, in both directions.

* `exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`, in the
  namespace `SymplecticGeometry`: on `K`, both the chart density of the volume (Tau Ceti's
  `TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral`) and the weight are bounded below
  by positive constants, so the integral over `K` of the reading of `g ≥ 0`, for the Haar measure
  of a basis `b'`, is at most a constant multiple of the weighted integral of `g`. Hence Haar
  measure on `K`, carried to `M` by `φ.symm`, is at most a constant multiple of the weighted
  measure (`SymplecticGeometry.exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict`).
* The chart readings of weighted `Lᵖ` functions, `1 ≤ p`, are therefore locally integrable on the
  chart image of `Ω` (`SymplecticGeometry.locallyIntegrableOn_comp_extChartAt_symm_of_memLp`),
  with `L¹` norms on `K` bounded by a constant multiple of the weighted `Lᵖ` norm
  (`SymplecticGeometry.exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm`).
* `SymplecticGeometry.exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm`:
  conversely, for `g ≥ 0` vanishing on `Ω` off `φ.symm '' K`, the weighted integral of `g` is at
  most a constant multiple of `∫_K g ∘ φ.symm ∂b'.addHaar`. By Tau Ceti's change of variables
  `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn` for `φ.symm` on `K`, the weighted
  integral is the integral over `K` of `g ∘ φ.symm` against `κ e^{-ψ ∘ φ.symm}`, `κ` the
  Riemannian Jacobian of `φ.symm` in `b'`; this density is continuous on `K`
  (`TauCeti.continuousOn_riemannianJacobian`), hence bounded.

Together, these compare weighted `L²` norms on `Ω` of functions and forms vanishing off
`φ.symm '' K` with the `L²` norms of their chart readings, as in the local estimates of
Hörmander, §5.2, and let weak equations in the charts pass to limits in the weighted spaces.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace SymplecticGeometry

section ChartComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {x : M} {K : Set E}

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral over `K`, for the
Haar measure of a basis `b'` of the model, of a function `g ≥ 0` read in the preferred chart at
`x` is at most a constant multiple, independent of `g`, of its integral for the weighted measure
on `Ω`. -/
theorem exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M)
    (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      ∫⁻ y in K, g ((extChartAt I x).symm y) ∂b'.addHaar ≤
        C * ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ := by
  -- Tau Ceti's chart comparison is stated for the Borel σ-algebra `borel E`.
  obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  let _ : MeasurableSpace E := borel E
  set φ := extChartAt I x
  obtain ⟨L, hL, hKL, hLD⟩ :=
    exists_compact_between hK (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x) hKD
  -- On `L`, the chart density is at least `m₁ > 0` and the weight at least `m₂ > 0`.
  obtain ⟨m₁, hm₁, hρ⟩ := hL.exists_forall_le'
    ((continuousOn_chartVolumeDensity_extChartAt_symm (I := I) x).mono fun y hy ↦ (hLD hy).1)
    fun y hy ↦ chartVolumeDensity_pos x (by
      rw [TangentBundle.trivializationAt_baseSet]
      exact extChartAt_symm_mem_chart_source (hLD hy).1)
  obtain ⟨m₂, hm₂, hw⟩ := hL.exists_forall_le' (a := 0)
    (f := fun y ↦ Real.exp (-ψ (φ.symm y))) (Real.continuous_exp.comp_continuousOn
      (hψ.neg.comp ((continuousOn_extChartAt_symm x).mono fun y hy ↦ (hLD hy).1)
        fun y hy ↦ (hLD hy).2)) fun y _ ↦ Real.exp_pos _
  -- `b'.addHaar` is a constant multiple `c` of `(Module.finBasis ℝ E).addHaar`.
  set c := b'.addHaar.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
  refine ⟨c * (ENNReal.ofReal m₂⁻¹ * ENNReal.ofReal m₁⁻¹), by finiteness, fun g ↦ ?_⟩
  set G : M → ℝ≥0∞ := Ω.indicator fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)) * g p
  have hG : ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ =
      ∫⁻ p, G p ∂riemannianVolume I M := by
    rw [lintegral_weightedRestrict (hψ.aemeasurable hΩ.measurableSet),
      lintegral_indicator hΩ.measurableSet]
  rw [Measure.isAddLeftInvariant_eq_smul b'.addHaar (Module.finBasis ℝ E).addHaar,
    Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  gcongr
  calc ∫⁻ y in K, g (φ.symm y) ∂(Module.finBasis ℝ E).addHaar
      ≤ ∫⁻ y in interior L, g (φ.symm y) ∂(Module.finBasis ℝ E).addHaar := lintegral_mono_set hKL
    _ ≤ ∫⁻ y in interior L, ENNReal.ofReal m₂⁻¹ * G (φ.symm y) ∂(Module.finBasis ℝ E).addHaar := by
        refine setLIntegral_mono' isOpen_interior.measurableSet fun y hy ↦ ?_
        have hy := interior_subset hy
        rw [show G (φ.symm y) = ENNReal.ofReal (Real.exp (-ψ (φ.symm y))) * g (φ.symm y) from
          indicator_of_mem (s := Ω) (show φ.symm y ∈ Ω from (hLD hy).2) _,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_)
        rw [inv_mul_eq_div, one_le_div hm₂]
        exact hw y hy
    _ = ENNReal.ofReal m₂⁻¹ * ∫⁻ y in interior L, G (φ.symm y) ∂(Module.finBasis ℝ E).addHaar :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal m₂⁻¹ * (ENNReal.ofReal m₁⁻¹ * ∫⁻ p, G p ∂riemannianVolume I M) := by
        gcongr
        exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral x isOpen_interior
          (fun y hy ↦ (hLD (interior_subset hy)).1) hm₁ (fun y hy ↦ hρ y (interior_subset hy)) G
    _ = _ := by rw [hG, mul_assoc]

/-- Haar measure on a compact subset `K` of the chart image of an open set `Ω`, carried to `M` by
the inverse of the preferred chart at `x`, is at most a constant multiple of the weighted measure
on `Ω`. -/
theorem exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ((Module.finBasis ℝ E).addHaar.restrict K).map (extChartAt I x).symm ≤
      C • weightedRestrict (riemannianVolume I M) Ω ψ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict hΩ hψ x
      (Module.finBasis ℝ E) hK hKD
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  refine ⟨C, hC, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [← lintegral_indicator_one hs, lintegral_map' (measurable_one.indicator hs).aemeasurable hm,
    smul_apply, smul_eq_mul, ← lintegral_indicator_one hs]
  exact hle _

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
the preferred chart at `x` integrable on every compact subset of the chart image of `Ω`. -/
theorem integrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p (weightedRestrict (riemannianVolume I M) Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    IntegrableOn (fun y ↦ f ((extChartAt I x).symm y)) K (Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x hK hKD
  have : IsFiniteMeasure ((Module.finBasis ℝ E).addHaar.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  have hf' := (hf.of_measure_le_smul hC hle).integrable hp
  exact (integrable_map_measure hf'.aestronglyMeasurable hm).1 hf'

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
every preferred chart locally integrable on the chart image of `Ω`, for Haar measure. -/
theorem locallyIntegrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p (weightedRestrict (riemannianVolume I M) Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) :
    LocallyIntegrableOn (fun y ↦ f ((extChartAt I x).symm y))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) (Module.finBasis ℝ E).addHaar :=
  (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun _ hKD hK ↦ integrableOn_comp_extChartAt_symm_of_memLp hp hf hΩ hψ x hK hKD

/-- On a compact subset `K` of the chart image of an open set `Ω`, the `L¹` norm of the reading
in the preferred chart at `x` of a function is at most a constant multiple, independent of the
function, of its `Lᵖ` norm for the weighted measure on `Ω`, for `1 ≤ p`. -/
theorem exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm {F : Type*}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (x : M) (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → F,
      AEStronglyMeasurable f (weightedRestrict (riemannianVolume I M) Ω ψ) →
      eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K) ≤
        C * eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x hK hKD
  set ν := ((Module.finBasis ℝ E).addHaar.restrict K).map (extChartAt I x).symm
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  have hν : ν univ ≠ ⊤ := by
    rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · simp
    · rw [ENNReal.toReal_one, sub_nonneg]
      exact one_div_le_one_div_of_le zero_lt_one
        (by simpa using ENNReal.toReal_mono hp' hp)
  refine ⟨ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * C ^ (1 / p).toReal,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hν)
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC), fun f hf ↦ ?_⟩
  have hfν : AEStronglyMeasurable f ν := hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  calc eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1
        ((Module.finBasis ℝ E).addHaar.restrict K)
      = eLpNorm f 1 ν := (eLpNorm_map_measure hfν hm).symm
    _ ≤ eLpNorm f p ν * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfν
    _ ≤ C ^ (1 / p).toReal * eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) *
          ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
        gcongr
        exact eLpNorm_le_of_measure_le_smul hle
    _ = _ := by ring

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral for the weighted
measure on `Ω` of a function `g ≥ 0` that vanishes on `Ω` off the image of `K` under the inverse
of the preferred chart at `x` is at most a constant multiple, independent of `g`, of the integral
over `K` of its reading in that chart, for the Haar measure of a basis `b'` of the model. -/
theorem exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M)
    (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      (∀ y ∈ Ω, y ∉ (extChartAt I x).symm '' K → g y = 0) →
      ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ ≤
        C * ∫⁻ y in K, g ((extChartAt I x).symm y) ∂b'.addHaar := by
  classical
  set φ := extChartAt I x
  set κ := riemannianJacobian (I := I) b' φ.symm
  -- The density `κ e^{-ψ ∘ φ.symm}` of the weighted measure in the chart is bounded on `K`.
  have hκ : ContinuousOn κ φ.target :=
    continuousOn_riemannianJacobian b' (contMDiffOn_extChartAt_symm x) (isOpen_extChartAt_target x)
  have hw : ContinuousOn (fun y ↦ κ y * Real.exp (-ψ (φ.symm y))) K :=
    (hκ.mono fun y hy ↦ (hKD hy).1).mul (Real.continuous_exp.comp_continuousOn
      (hψ.neg.comp ((continuousOn_extChartAt_symm x).mono fun y hy ↦ (hKD hy).1)
        fun y hy ↦ (hKD hy).2))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hw
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, fun g hg ↦ ?_⟩
  set G : M → ℝ≥0∞ := Ω.indicator fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)) * g p
  have hG : ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ =
      ∫⁻ p, G p ∂riemannianVolume I M := by
    rw [lintegral_weightedRestrict (hψ.aemeasurable hΩ.measurableSet),
      lintegral_indicator hΩ.measurableSet]
  have hGK : Function.support G ⊆ φ.symm '' K := fun p hp ↦ by
    by_contra hpK
    refine hp ?_
    by_cases hpΩ : p ∈ Ω
    · simp only [G, indicator_of_mem hpΩ, hg p hpΩ hpK, mul_zero]
    · exact indicator_of_notMem hpΩ _
  calc ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ
      = ∫⁻ p in φ.symm '' K, G p ∂riemannianVolume I M := by
        rw [hG, setLIntegral_eq_of_support_subset hGK]
    _ = ∫⁻ y in K, ENNReal.ofReal (κ y) * G (φ.symm y) ∂b'.addHaar :=
        b'.setLIntegral_riemannianVolume_image_of_injOn rfl hK.isClosed.measurableSet
          (φ.symm.injOn.mono fun y hy ↦ (hKD hy).1)
          (fun y hy ↦ mdifferentiableAt_extChartAt_symm (hKD hy).1) G
    _ ≤ ∫⁻ y in K, ENNReal.ofReal B * g (φ.symm y) ∂b'.addHaar := by
        refine setLIntegral_mono' hK.isClosed.measurableSet fun y hy ↦ ?_
        rw [show G (φ.symm y) = ENNReal.ofReal (Real.exp (-ψ (φ.symm y))) * g (φ.symm y) from
            indicator_of_mem (s := Ω) (hKD hy).2 _, ← mul_assoc,
          ← ENNReal.ofReal_mul (riemannianJacobian_nonneg b' φ.symm y)]
        gcongr
        exact (Real.le_norm_self _).trans (hB y hy)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end ChartComparison

end SymplecticGeometry

end

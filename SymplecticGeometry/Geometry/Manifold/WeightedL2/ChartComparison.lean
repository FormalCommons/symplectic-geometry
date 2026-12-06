/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.MeasureTheory.Measure.WeightedRestrict
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Data.ENNReal.Inv
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# The weighted measure against Haar measure in a chart, and `Lᵖ` norms

Let `M` carry a continuous Riemannian metric with volume `riemannianVolume I M`, let `Ω ⊆ M` be
open, `ψ` continuous on `Ω`, `φ = extChartAt I x` a preferred chart and `K` a compact subset of
`φ.target ∩ φ.symm ⁻¹' Ω`. This file compares integrals for the weighted measure
`(riemannianVolume I M).weightedRestrict Ω ψ` with integrals over `K` of
readings through `φ.symm`, for Haar measure on the model, in both directions.

* `exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`, in the
  namespace `SymplecticGeometry`: on `K`, both the chart density of the volume (Tau Ceti's
  `TauCeti.setLIntegral_comp_extChartAt_symm_le_mul_lintegral`) and the weight are bounded below
  by positive constants, so the integral over `K` of the reading of `g ≥ 0`, for an additive Haar
  measure `μ` on the model, is at most a constant multiple of the weighted integral of `g`. Hence
  `μ` on `K`, carried to `M` by `φ.symm`, is at most a constant multiple of the weighted
  measure (`SymplecticGeometry.exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict`).
* The chart readings of weighted `Lᵖ` functions, `1 ≤ p`, are therefore locally integrable on the
  chart image of `Ω` (`SymplecticGeometry.locallyIntegrableOn_comp_extChartAt_symm_of_memLp`),
  with `L¹` norms on `K` bounded by a constant multiple of the weighted `Lᵖ` norm
  (`SymplecticGeometry.exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm`).
* `SymplecticGeometry.exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm`:
  conversely, for `g ≥ 0` vanishing on `Ω` off `φ.symm '' K`, the weighted integral of `g` is at
  most a constant multiple of `∫_K g ∘ φ.symm ∂μ`, for any additive Haar measure `μ`. By Tau
  Ceti's change of variables `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn` for
  `φ.symm` on `K`, the weighted integral is the integral over `K` of `g ∘ φ.symm` against
  `κ e^{-ψ ∘ φ.symm}` for `b'.addHaar`, `κ` the Riemannian Jacobian of `φ.symm` in a basis `b'`
  of the model; this density is continuous on `K` (`TauCeti.continuousOn_riemannianJacobian`),
  hence bounded, and `b'.addHaar` is a finite multiple of `μ`.

* `SymplecticGeometry.exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le`: on `K`, this
  density is also bounded away from zero.

Together, these compare weighted `L²` norms on `Ω` of functions and forms vanishing off
`φ.symm '' K` with the `L²` norms of their chart readings, as in the local estimates of
Hörmander, §5.2, and let weak equations in the charts pass to limits in the weighted spaces.
For `Lᵖ` norms, with `μ` any additive Haar measure on the model:

* `SymplecticGeometry.map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict`: a Haar
  measure on `K`, carried to `M` by `φ.symm`, is absolutely continuous with respect to the
  weighted measure. Hence
  `SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict` and
  `SymplecticGeometry.aestronglyMeasurable_comp_extChartAt_symm_restrict`: what holds almost
  everywhere for the weighted measure holds, read through `φ.symm`, almost everywhere on `K`; in
  particular readings of almost everywhere strongly measurable functions are measurable on `K`.
  For second countable `M`,
  `SymplecticGeometry.ae_comp_extChartAt_symm_of_ae_weightedRestrict` reads such a property at
  almost every point of the whole chart image `φ.target ∩ φ.symm ⁻¹' Ω`, without `K`. Hence
  `SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_notMem_image`: for `K` in the chart
  target, a property that holds almost everywhere off `φ.symm '' K` holds at `φ.symm z` for
  almost every `z` of the chart image of `Ω` off `K`, as `φ.symm` is injective on the target.
* `SymplecticGeometry.exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict`,
  `SymplecticGeometry.exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm`: the
  `Lᵖ` norm on `K` of `f ∘ φ.symm` and the weighted `Lᵖ` norm of `f` agree up to constants, the
  first bound for every `p`, the second for `p < ∞` and `f` vanishing almost everywhere off
  `φ.symm '' K`. The first is Tau Ceti's `MeasureTheory.eLpNorm_comp_le_of_map_le_smul` applied
  to the comparison of measures above. The second follows the case split of Tau Ceti's
  `TauCeti.exists_eLpNorm_le_mul_eLpNorm_comp_extChartAt_symm`, there for the Riemannian volume
  itself, and concludes with `TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`.
* `SymplecticGeometry.exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le`,
  `SymplecticGeometry.exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le`: a function `F` on
  `M` and a function `G` on the model with `‖G‖ ≤ A ‖F ∘ φ.symm‖`, resp.
  `‖F ∘ φ.symm‖ ≤ A ‖G‖`, almost everywhere on `K` have their `Lᵖ` norms compared with a factor
  `A C`, `C` independent of `A`, `F` and `G`.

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

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral over `K`, for an
additive Haar measure `μ` on the model, of a function `g ≥ 0` read in the preferred chart at `x`
is at most a constant multiple, independent of `g`, of its integral for the weighted measure on
`Ω`. -/
theorem exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      ∫⁻ y in K, g ((extChartAt I x).symm y) ∂μ ≤
        C * ∫⁻ p, g p ∂(riemannianVolume I M).weightedRestrict Ω ψ := by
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
  -- `μ` is a constant multiple `c` of `(Module.finBasis ℝ E).addHaar`.
  set c := μ.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
  refine ⟨c * (ENNReal.ofReal m₂⁻¹ * ENNReal.ofReal m₁⁻¹), by finiteness, fun g ↦ ?_⟩
  rw [lintegral_weightedRestrict_eq_lintegral_indicator hΩ.measurableSet
    (hψ.aemeasurable hΩ.measurableSet)]
  set G : M → ℝ≥0∞ := Ω.indicator fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)) * g p
  rw [Measure.setLIntegral_eq_addHaarScalarFactor_mul μ (Module.finBasis ℝ E).addHaar, mul_assoc]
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
    _ = _ := by rw [mul_assoc]

/-- An additive Haar measure `μ` on a compact subset `K` of the chart image of an open set `Ω`,
carried to `M` by the inverse of the preferred chart at `x`, is at most a constant multiple of the
weighted measure on `Ω`. -/
theorem exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (μ.restrict K).map (extChartAt I x).symm ≤
      C • (riemannianVolume I M).weightedRestrict Ω ψ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict hΩ hψ x
      μ hK hKD
  have hm := aemeasurable_extChartAt_symm_restrict μ x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  refine ⟨C, hC, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [← lintegral_indicator_one hs, lintegral_map' (measurable_one.indicator hs).aemeasurable hm,
    smul_apply, smul_eq_mul, ← lintegral_indicator_one hs]
  exact hle _

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
the preferred chart at `x` integrable, for an additive Haar measure `μ` on the model, on every
compact subset of the chart image of `Ω`. -/
theorem integrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p ((riemannianVolume I M).weightedRestrict Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    IntegrableOn (fun y ↦ f ((extChartAt I x).symm y)) K μ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x μ hK hKD
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hm := aemeasurable_extChartAt_symm_restrict μ x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  have hf' := (hf.of_measure_le_smul hC hle).integrable hp
  exact (integrable_map_measure hf'.aestronglyMeasurable hm).1 hf'

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
every preferred chart locally integrable on the chart image of `Ω`, for an additive Haar measure
`μ` on the model. -/
theorem locallyIntegrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p ((riemannianVolume I M).weightedRestrict Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (fun y ↦ f ((extChartAt I x).symm y))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ :=
  (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun _ hKD hK ↦ integrableOn_comp_extChartAt_symm_of_memLp hp hf hΩ hψ x μ hK hKD

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral for the weighted
measure on `Ω` of a function `g ≥ 0` that vanishes on `Ω` off the image of `K` under the inverse
of the preferred chart at `x` is at most a constant multiple, independent of `g`, of the integral
over `K` of its reading in that chart, for an additive Haar measure `μ` on the model. -/
theorem exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      (∀ y ∈ Ω, y ∉ (extChartAt I x).symm '' K → g y = 0) →
      ∫⁻ p, g p ∂(riemannianVolume I M).weightedRestrict Ω ψ ≤
        C * ∫⁻ y in K, g ((extChartAt I x).symm y) ∂μ := by
  classical
  -- The Riemannian Jacobian is taken in a basis `b'` of the model, and `b'.addHaar` is the
  -- finite multiple `c` of `μ`.
  set b' := Module.finBasis ℝ E
  set c := b'.addHaar.addHaarScalarFactor μ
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
  refine ⟨ENNReal.ofReal B * c, by finiteness, fun g hg ↦ ?_⟩
  rw [lintegral_weightedRestrict_eq_lintegral_indicator hΩ.measurableSet
    (hψ.aemeasurable hΩ.measurableSet)]
  set G : M → ℝ≥0∞ := Ω.indicator fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)) * g p
  have hGK : Function.support G ⊆ φ.symm '' K := fun p hp ↦ by
    by_contra hpK
    refine hp ?_
    by_cases hpΩ : p ∈ Ω
    · simp only [G, indicator_of_mem hpΩ, hg p hpΩ hpK, mul_zero]
    · exact indicator_of_notMem hpΩ _
  calc ∫⁻ p, G p ∂riemannianVolume I M
      = ∫⁻ p in φ.symm '' K, G p ∂riemannianVolume I M :=
        (setLIntegral_eq_of_support_subset hGK).symm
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
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Measure.setLIntegral_eq_addHaarScalarFactor_mul b'.addHaar μ, mul_assoc]

variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [LindelofSpace M] in
/-- On a compact subset `K` of the chart image of an open set `Ω`, the product
`κ e^{-ψ ∘ φ.symm}` of the Riemannian Jacobian `κ` of the inverse `φ.symm` of the preferred chart
at `x`, in a basis `b'` of the model, and of the weight read in the chart, is bounded above and
away from zero. -/
theorem exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le [DecidableEq ι] (x : M)
    (b' : Module.Basis ι ℝ E) (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ m B : ℝ, 0 < m ∧ ∀ z ∈ K,
      m ≤ riemannianJacobian (I := I) b' (extChartAt I x).symm z *
          Real.exp (-ψ ((extChartAt I x).symm z)) ∧
        riemannianJacobian (I := I) b' (extChartAt I x).symm z *
          Real.exp (-ψ ((extChartAt I x).symm z)) ≤ B := by
  set φ := extChartAt I x
  have hKt : K ⊆ φ.target := fun z hz ↦ (hKD hz).1
  have hK' : IsCompact (φ.symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKt)
  obtain ⟨c₁, C₁, hc₁, hκ⟩ := exists_le_riemannianJacobian_extChartAt_symm_le b' x hK'
    ((image_mono hKt).trans φ.mapsTo_symm.image_subset)
  rw [φ.image_symm_image_of_subset_target hKt] at hκ
  have hw : ContinuousOn (fun z ↦ Real.exp (-ψ (φ.symm z))) K :=
    Real.continuous_exp.comp_continuousOn
      (hψ.neg.comp ((continuousOn_extChartAt_symm x).mono hKt) fun z hz ↦ (hKD hz).2)
  obtain ⟨m₂, hm₂, hm₂w⟩ := hK.exists_forall_le' hw fun z _ ↦ Real.exp_pos _
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hw
  refine ⟨c₁ * m₂, C₁ * B₂, mul_pos hc₁ hm₂, fun z hz ↦ ⟨?_, ?_⟩⟩
  · exact mul_le_mul (hκ z hz).1 (hm₂w z hz) hm₂.le (hc₁.trans_le (hκ z hz).1).le
  · exact mul_le_mul (hκ z hz).2 ((Real.le_norm_self _).trans (hB₂ z hz)) (Real.exp_pos _).le
      ((hc₁.trans_le (hκ z hz).1).le.trans (hκ z hz).2)

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- On a compact subset `K` of the chart image of an open set `Ω`, a Haar measure `ν` of the model
restricted to `K` and carried to `M` by the inverse of the preferred chart at `x` is absolutely
continuous with respect to the weighted measure on `Ω`. -/
theorem map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    (ν.restrict K).map (extChartAt I x).symm ≪ (riemannianVolume I M).weightedRestrict Ω ψ := by
  obtain ⟨C, -, hle⟩ :=
    exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x ν hK hKD
  exact Measure.absolutelyContinuous_of_le_smul hle

/-- On a compact subset `K` of the chart image of an open set `Ω`, a property that holds almost
everywhere for the weighted measure on `Ω` holds, read through the inverse of the preferred chart
at `x`, at almost every point of `K` for any additive Haar measure `μ` on the model. -/
theorem ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) {P : M → Prop}
    (hP : ∀ᵐ y ∂(riemannianVolume I M).weightedRestrict Ω ψ, P y) :
    ∀ᵐ z ∂μ.restrict K, P ((extChartAt I x).symm z) :=
  ae_of_ae_map (aemeasurable_extChartAt_symm_restrict μ x hK.isClosed.measurableSet
      fun _ hy ↦ (hKD hy).1)
    ((map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict μ hΩ hψ x hK
      hKD).ae_le hP)

/-- On a compact subset `K` of the chart image of an open set `Ω`, the reading through the inverse
of the preferred chart at `x` of a function that is almost everywhere strongly measurable for the
weighted measure on `Ω` is almost everywhere strongly measurable on `K`, for any additive Haar
measure `μ` on the model. -/
theorem aestronglyMeasurable_comp_extChartAt_symm_restrict {X : Type*} [TopologicalSpace X]
    {f : M → X} (hf : AEStronglyMeasurable f ((riemannianVolume I M).weightedRestrict Ω ψ))
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    AEStronglyMeasurable (fun z ↦ f ((extChartAt I x).symm z)) (μ.restrict K) :=
  (hf.mono_ac (map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict μ hΩ
    hψ x hK hKD)).comp_aemeasurable (aemeasurable_extChartAt_symm_restrict μ x
      hK.isClosed.measurableSet fun _ hy ↦ (hKD hy).1)

/-- On a compact subset `K` of the chart image of an open set `Ω`, for any `p`, the `Lᵖ` norm
on `K`, for an additive Haar measure `μ` on the model, of the reading of a function through the
inverse of the preferred chart at `x` is at most a constant multiple, independent of the
function, of its `Lᵖ` norm for the weighted measure on `Ω`. -/
theorem exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict (p : ℝ≥0∞)
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → V,
      eLpNorm (fun z ↦ f ((extChartAt I x).symm z)) p (μ.restrict K) ≤
        C * eLpNorm f p ((riemannianVolume I M).weightedRestrict Ω ψ) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x μ hK hKD
  exact ⟨C ^ (1 / p).toReal, ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC,
    fun f ↦ eLpNorm_comp_le_of_map_le_smul (g := f) (aemeasurable_extChartAt_symm_restrict μ x
      hK.isClosed.measurableSet fun _ hy ↦ (hKD hy).1) hle p⟩

/-- On a compact subset `K` of the chart image of an open set `Ω`, the `L¹` norm, for an additive
Haar measure `μ` on the model, of the reading in the preferred chart at `x` of a function is at
most a constant multiple, independent of the function, of its `Lᵖ` norm for the weighted measure
on `Ω`, for `1 ≤ p`. -/
theorem exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → V,
      eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1 (μ.restrict K) ≤
        C * eLpNorm f p ((riemannianVolume I M).weightedRestrict Ω ψ) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict (V := V) p hΩ hψ x μ hK hKD
  refine ⟨μ K ^ (1 - 1 / p.toReal) * C, ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (ENNReal.one_sub_one_div_toReal_nonneg hp)
      hK.measure_lt_top.ne) hC, fun f ↦ ?_⟩
  calc eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1 (μ.restrict K)
      ≤ eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) p (μ.restrict K) *
          μ.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp zero_lt_one
    _ ≤ μ K ^ (1 - 1 / p.toReal) * C *
          eLpNorm f p ((riemannianVolume I M).weightedRestrict Ω ψ) := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one, mul_comm, mul_assoc]
        gcongr
        exact hle f

/-- On a compact subset `K` of the chart image of an open set `Ω`, for `p < ∞`, the `Lᵖ` norm
for the weighted measure on `Ω` of a function that vanishes almost everywhere off the image of `K`
under the inverse of the preferred chart at `x` is at most a constant multiple, independent of the
function, of the `Lᵖ` norm on `K` of its reading in that chart, for an additive Haar measure `μ`
on the model. -/
theorem exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → V,
      AEStronglyMeasurable f ((riemannianVolume I M).weightedRestrict Ω ψ) →
      (∀ᵐ y ∂(riemannianVolume I M).weightedRestrict Ω ψ,
        y ∉ (extChartAt I x).symm '' K → f y = 0) →
      eLpNorm f p ((riemannianVolume I M).weightedRestrict Ω ψ) ≤
        C * eLpNorm (fun z ↦ f ((extChartAt I x).symm z)) p (μ.restrict K) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm hΩ hψ x μ hK hKD
  refine ⟨ENNReal.ofReal (C.toReal ^ (1 / p.toReal)), ENNReal.ofReal_ne_top, fun f hf hf0 ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hf]
    exact zero_le
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- Replace `‖f‖ₑ ^ p` by its restriction `g` to the image of `K`, which vanishes everywhere off
  -- that image, as the comparison of measures asks.
  set g : M → ℝ≥0∞ := ((extChartAt I x).symm '' K).indicator fun y ↦ ‖f y‖ₑ ^ p.toReal
  have hfg : ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂(riemannianVolume I M).weightedRestrict Ω ψ =
      ∫⁻ y, g y ∂(riemannianVolume I M).weightedRestrict Ω ψ := by
    refine lintegral_congr_ae (hf0.mono fun y hy ↦ ?_)
    by_cases hyK : y ∈ (extChartAt I x).symm '' K
    · simp only [g, indicator_of_mem hyK]
    · simp only [g, indicator_of_notMem hyK, hy hyK, eNorm_zero, ENNReal.zero_rpow_of_pos hp']
  have hgK : ∫⁻ z in K, g ((extChartAt I x).symm z) ∂μ =
      ∫⁻ z in K, ‖f ((extChartAt I x).symm z)‖ₑ ^ p.toReal ∂μ :=
    setLIntegral_congr_fun hK.measurableSet fun z hz ↦ indicator_of_mem (mem_image_of_mem _ hz) _
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp hf ?_
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp'.ne', Real.rpow_one,
    ENNReal.ofReal_toReal hC, hfg, ← hgK]
  exact hle g fun y _ hy ↦ indicator_of_notMem hy _

/-- **Comparison of `Lᵖ` norms through a chart, from pointwise bounds.** Let `K` be a compact
subset of the chart image of an open set `Ω` under the preferred chart `φ` at `x`, `μ` an
additive Haar measure on the model and `p` any exponent. There is a constant `C` such that for
every real `A`, every function `F` on `M` and every `μ`-almost everywhere strongly measurable
function `G` on the model vanishing off `K`, with `‖G z‖ ≤ A ‖F (φ.symm z)‖` at `μ`-almost
every `z ∈ K`, the `Lᵖ` norm of `G` for `μ` is at most `A C` times the `Lᵖ` norm of `F` for the
weighted measure on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le (p : ℝ≥0∞)
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : ℝ) (F : M → V) (G : E → W),
      AEStronglyMeasurable G μ → (∀ z ∉ K, G z = 0) →
      (∀ᵐ z ∂μ, z ∈ K → ‖G z‖ ≤ A * ‖F ((extChartAt I x).symm z)‖) →
      eLpNorm G p μ ≤
        ENNReal.ofReal A * C * eLpNorm F p ((riemannianVolume I M).weightedRestrict Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict
    (V := V) p hΩ hψ x μ hK hKD
  refine ⟨C, hC, fun A F G hG hG0 hFG ↦ ?_⟩
  rw [← eLpNorm_restrict_eq_of_support_subset hG (Function.support_subset_iff'.2 hG0), mul_assoc]
  calc eLpNorm G p (μ.restrict K)
      ≤ ENNReal.ofReal A *
          eLpNorm (fun z ↦ F ((extChartAt I x).symm z)) p (μ.restrict K) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hG.restrict
          ((ae_restrict_iff' hK.measurableSet).2 hFG) p
    _ ≤ _ := by
        gcongr
        exact hle F

/-- **Comparison of `Lᵖ` norms through a chart, from pointwise bounds, the other way.** Let `K`
be a compact subset of the chart image of an open set `Ω` under the preferred chart `φ` at `x`,
and `p < ∞`. There is a constant `C` such that for every real `A`, every function `G` on the
model and every almost everywhere strongly measurable function `F` on `M` vanishing almost
everywhere off `φ.symm '' K` for the weighted measure on `Ω`, with `‖F (φ.symm z)‖ ≤ A ‖G z‖` at
almost every `z ∈ K` for an additive Haar measure `μ` on the model, the `Lᵖ` norm of `F` for the
weighted measure is at most `A C` times the `Lᵖ` norm of `G` for `μ`. -/
theorem exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : ℝ) (F : M → V) (G : E → W),
      AEStronglyMeasurable F ((riemannianVolume I M).weightedRestrict Ω ψ) →
      (∀ᵐ y ∂(riemannianVolume I M).weightedRestrict Ω ψ,
        y ∉ (extChartAt I x).symm '' K → F y = 0) →
      (∀ᵐ z ∂μ, z ∈ K → ‖F ((extChartAt I x).symm z)‖ ≤ A * ‖G z‖) →
      eLpNorm F p ((riemannianVolume I M).weightedRestrict Ω ψ) ≤
        ENNReal.ofReal A * C * eLpNorm G p μ := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm
    (V := V) hp hΩ hψ x μ hK hKD
  refine ⟨C, hC, fun A F G hF hF0 hFG ↦ ?_⟩
  calc eLpNorm F p ((riemannianVolume I M).weightedRestrict Ω ψ)
      ≤ C * eLpNorm (fun z ↦ F ((extChartAt I x).symm z)) p (μ.restrict K) :=
        hle F hF hF0
    _ ≤ C * (ENNReal.ofReal A * eLpNorm G p (μ.restrict K)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (aestronglyMeasurable_comp_extChartAt_symm_restrict hF hΩ hψ x μ hK hKD)
          ((ae_restrict_iff' hK.measurableSet).2 hFG) p
    _ ≤ C * (ENNReal.ofReal A * eLpNorm G p μ) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by ring


end ChartComparison

section ChartAE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}

/-- A property that holds almost everywhere for the weighted measure on an open set `Ω` holds, read
through the inverse of the preferred chart at `x`, at almost every point of the chart image
`(extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω` of `Ω`, for any additive Haar measure `μ`
on the model. -/
theorem ae_comp_extChartAt_symm_of_ae_weightedRestrict
    (hΩ : IsOpen Ω) (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω)) (x : M)
    (μ : Measure E) [μ.IsAddHaarMeasure] {P : M → Prop}
    (hP : ∀ᵐ y ∂(riemannianVolume I M).weightedRestrict Ω ψ, P y) :
    ∀ᵐ z ∂μ, z ∈ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω →
      P ((extChartAt I x).symm z) :=
  (ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet).1
    ((ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm μ hΩ).1
      ((ae_weightedRestrict_iff hψ).1 hP) x)

/-- Let `K` be a subset of the target of the preferred chart `φ` at `x`. A property that holds
almost everywhere off `φ.symm '' K` for the weighted measure on an open set `Ω` holds at
`φ.symm z` for almost every `z` of the chart image of `Ω` off `K`, for any additive Haar measure
`μ` on the model. -/
theorem ae_restrict_comp_extChartAt_symm_of_ae_notMem_image {K : Set E} (hΩ : IsOpen Ω)
    (hψ : AEMeasurable ψ ((riemannianVolume I M).restrict Ω)) (x : M) (μ : Measure E)
    [μ.IsAddHaarMeasure] (hKt : K ⊆ (extChartAt I x).target) {P : M → Prop}
    (hP : ∀ᵐ y ∂(riemannianVolume I M).weightedRestrict Ω ψ,
      y ∉ (extChartAt I x).symm '' K → P y) :
    ∀ᵐ z ∂μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω),
      z ∉ K → P ((extChartAt I x).symm z) := by
  rw [ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ x).measurableSet]
  filter_upwards [ae_comp_extChartAt_symm_of_ae_weightedRestrict hΩ hψ x μ hP] with z hz hzS hzK
  refine hz hzS fun ⟨k, hk, hkz⟩ ↦ hzK ?_
  rwa [← (extChartAt I x).symm.injOn (by simpa using hKt hk) (by simpa using hzS.1) hkz]

end ChartAE

end SymplecticGeometry

end

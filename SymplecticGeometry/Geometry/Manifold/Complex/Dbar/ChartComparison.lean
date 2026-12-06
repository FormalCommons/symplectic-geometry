/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# The weighted measure against Haar measure in a chart, and `Lᵖ` norms

Let `M` carry a continuous Riemannian metric with volume `riemannianVolume I M`, let `Ω ⊆ M` be
open, `ψ` continuous on `Ω`, `φ = extChartAt I x` a preferred chart and `K` a compact subset of
`φ.target ∩ φ.symm ⁻¹' Ω`. This file bounds, for the Haar measure of any real basis `b'` of the
model, integrals for the weighted measure
`SymplecticGeometry.weightedRestrict (riemannianVolume I M) Ω ψ` by integrals over `K` of
readings through `φ.symm`.

* `SymplecticGeometry.exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm`:
  for `g ≥ 0` vanishing on `Ω` off `φ.symm '' K`, the weighted integral of `g` is at
  most a constant multiple of `∫_K g ∘ φ.symm ∂b'.addHaar`. By Tau Ceti's change of variables
  `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn` for `φ.symm` on `K`, the weighted
  integral is the integral over `K` of `g ∘ φ.symm` against `κ e^{-ψ ∘ φ.symm}`, `κ` the
  Riemannian Jacobian of `φ.symm` in `b'`; this density is continuous on `K`
  (`TauCeti.continuousOn_riemannianJacobian`), hence bounded.
* `SymplecticGeometry.exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le`: on `K`, this
  density is also bounded away from zero.

Together with the reverse bound, in the namespace `SymplecticGeometry`,
`exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`
of `SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak`, this compares `Lᵖ` norms, `p < ∞`,
for the weighted measure with `Lᵖ` norms for `b'.addHaar` of readings in the chart, as in the
local estimates of Hörmander, §5.2:

* `SymplecticGeometry.map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict`: a Haar
  measure on `K`, carried to `M` by `φ.symm`, is absolutely continuous with respect to the
  weighted measure. Hence
  `SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict` and
  `SymplecticGeometry.aestronglyMeasurable_comp_extChartAt_symm_restrict`: what holds almost
  everywhere for the weighted measure holds, read through `φ.symm`, almost everywhere on `K`; in
  particular readings of almost everywhere strongly measurable functions are measurable on `K`.
* `SymplecticGeometry.exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict`,
  `SymplecticGeometry.exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm`: the
  `Lᵖ` norm on `K` of `f ∘ φ.symm` and the weighted `Lᵖ` norm of `f` agree up to constants, the
  second bound for `f` vanishing almost everywhere off `φ.symm '' K`. Their proofs follow Tau
  Ceti's `TauCeti.exists_eLpNorm_le_mul_eLpNorm_comp_extChartAt_symm`, there for the Riemannian
  volume itself.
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

open Bundle MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace SymplecticGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {x : M} {K : Set E} {ι : Type*} [Fintype ι]

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral for the weighted
measure on `Ω` of a function `g ≥ 0` that vanishes on `Ω` off the image of `K` under the inverse
of the preferred chart at `x` is at most a constant multiple, independent of `g`, of the integral
over `K` of its reading in that chart, for the Haar measure of a basis `b'` of the model. -/
theorem exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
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
    (ν.restrict K).map (extChartAt I x).symm ≪ weightedRestrict (riemannianVolume I M) Ω ψ := by
  obtain ⟨C, -, hle⟩ := exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x hK hKD
  have hm (ν' : Measure E) := aemeasurable_extChartAt_symm_restrict ν' x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have h0' := Measure.absolutelyContinuous_of_le_smul hle h0
  rw [Measure.map_apply_of_aemeasurable (hm _) hs] at h0' ⊢
  exact (Measure.absolutelyContinuous_isAddHaarMeasure ν _).restrict K h0'

/-- On a compact subset `K` of the chart image of an open set `Ω`, a property that holds almost
everywhere for the weighted measure on `Ω` holds, read through the inverse of the preferred chart
at `x`, at almost every point of `K` for the Haar measure of any basis `b'` of the model. -/
theorem ae_restrict_comp_extChartAt_symm_of_ae_weightedRestrict (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) {P : M → Prop}
    (hP : ∀ᵐ y ∂weightedRestrict (riemannianVolume I M) Ω ψ, P y) :
    ∀ᵐ z ∂b'.addHaar.restrict K, P ((extChartAt I x).symm z) :=
  ae_of_ae_map (aemeasurable_extChartAt_symm_restrict b'.addHaar x hK.isClosed.measurableSet
      fun _ hy ↦ (hKD hy).1)
    ((map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict b'.addHaar hΩ hψ x hK
      hKD).ae_le hP)

/-- On a compact subset `K` of the chart image of an open set `Ω`, the reading through the inverse
of the preferred chart at `x` of a function that is almost everywhere strongly measurable for the
weighted measure on `Ω` is almost everywhere strongly measurable on `K`, for the Haar measure of
any basis `b'` of the model. -/
theorem aestronglyMeasurable_comp_extChartAt_symm_restrict {X : Type*} [TopologicalSpace X]
    {f : M → X} (hf : AEStronglyMeasurable f (weightedRestrict (riemannianVolume I M) Ω ψ))
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    AEStronglyMeasurable (fun z ↦ f ((extChartAt I x).symm z)) (b'.addHaar.restrict K) :=
  (hf.mono_ac (map_restrict_extChartAt_symm_absolutelyContinuous_weightedRestrict b'.addHaar hΩ
    hψ x hK hKD)).comp_aemeasurable (aemeasurable_extChartAt_symm_restrict b'.addHaar x
      hK.isClosed.measurableSet fun _ hy ↦ (hKD hy).1)

/-- On a compact subset `K` of the chart image of an open set `Ω`, for `p < ∞`, the `Lᵖ` norm
on `K`, for the Haar measure of a basis `b'` of the model, of the reading of a function through
the inverse of the preferred chart at `x` is at most a constant multiple, independent of the
function, of its `Lᵖ` norm for the weighted measure on `Ω`. -/
theorem exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → V,
      eLpNorm (fun z ↦ f ((extChartAt I x).symm z)) p (b'.addHaar.restrict K) ≤
        C * eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict hΩ hψ x
      b' hK hKD
  -- Use `C + 1`, which is positive, so that the bound also holds when the right side is infinite.
  have hC1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
  have hC1pos : 0 < (C + 1).toReal := ENNReal.toReal_pos (by simp) hC1
  refine ⟨ENNReal.ofReal ((C + 1).toReal ^ (1 / p.toReal)), ENNReal.ofReal_ne_top, fun f ↦ ?_⟩
  by_cases hf : AEStronglyMeasurable f (weightedRestrict (riemannianVolume I M) Ω ψ)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hC1pos _)).ne'
  have hfK := aestronglyMeasurable_comp_extChartAt_symm_restrict hf hΩ hψ x b' hK hKD
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hfK]
    exact zero_le
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp hfK ?_
  rw [← Real.rpow_mul hC1pos.le, one_div_mul_cancel (ENNReal.toReal_pos hp0 hp).ne',
    Real.rpow_one, ENNReal.ofReal_toReal hC1]
  exact (hle fun y ↦ ‖f y‖ₑ ^ p.toReal).trans (by gcongr; exact le_self_add)

/-- On a compact subset `K` of the chart image of an open set `Ω`, for `p < ∞`, the `Lᵖ` norm
for the weighted measure on `Ω` of a function that vanishes almost everywhere off the image of `K`
under the inverse of the preferred chart at `x` is at most a constant multiple, independent of the
function, of the `Lᵖ` norm on `K` of its reading in that chart, for the Haar measure of a basis
`b'` of the model. -/
theorem exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → V,
      AEStronglyMeasurable f (weightedRestrict (riemannianVolume I M) Ω ψ) →
      (∀ᵐ y ∂weightedRestrict (riemannianVolume I M) Ω ψ,
        y ∉ (extChartAt I x).symm '' K → f y = 0) →
      eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) ≤
        C * eLpNorm (fun z ↦ f ((extChartAt I x).symm z)) p (b'.addHaar.restrict K) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm hΩ hψ x b' hK hKD
  refine ⟨ENNReal.ofReal (C.toReal ^ (1 / p.toReal)), ENNReal.ofReal_ne_top, fun f hf hf0 ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero hf]
    exact zero_le
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  -- Replace `‖f‖ₑ ^ p` by its restriction `g` to the image of `K`, which vanishes everywhere off
  -- that image, as the comparison of measures asks.
  set g : M → ℝ≥0∞ := ((extChartAt I x).symm '' K).indicator fun y ↦ ‖f y‖ₑ ^ p.toReal
  have hfg : ∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂weightedRestrict (riemannianVolume I M) Ω ψ =
      ∫⁻ y, g y ∂weightedRestrict (riemannianVolume I M) Ω ψ := by
    refine lintegral_congr_ae (hf0.mono fun y hy ↦ ?_)
    by_cases hyK : y ∈ (extChartAt I x).symm '' K
    · simp only [g, indicator_of_mem hyK]
    · simp only [g, indicator_of_notMem hyK, hy hyK, eNorm_zero, ENNReal.zero_rpow_of_pos hp']
  have hgK : ∫⁻ z in K, g ((extChartAt I x).symm z) ∂b'.addHaar =
      ∫⁻ z in K, ‖f ((extChartAt I x).symm z)‖ₑ ^ p.toReal ∂b'.addHaar :=
    setLIntegral_congr_fun hK.measurableSet fun z hz ↦ indicator_of_mem (mem_image_of_mem _ hz) _
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp hf ?_
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp'.ne', Real.rpow_one,
    ENNReal.ofReal_toReal hC, hfg, ← hgK]
  exact hle g fun y _ hy ↦ indicator_of_notMem hy _

/-- **Comparison of `Lᵖ` norms through a chart, from pointwise bounds.** Let `K` be a compact
subset of the chart image of an open set `Ω` under the preferred chart `φ` at `x`, and
`p < ∞`. There is a constant `C` such that for every real `A`, every function `F` on `M` and
every almost everywhere strongly measurable function `G` on the model vanishing off `K`, with
`‖G z‖ ≤ A ‖F (φ.symm z)‖` at almost every `z ∈ K` for the Haar measure of a basis `b'`, the
`Lᵖ` norm of `G` for that Haar measure is at most `A C` times the `Lᵖ` norm of `F` for the
weighted measure on `Ω`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : ℝ) (F : M → V) (G : E → W),
      AEStronglyMeasurable G b'.addHaar → (∀ z ∉ K, G z = 0) →
      (∀ᵐ z ∂b'.addHaar, z ∈ K → ‖G z‖ ≤ A * ‖F ((extChartAt I x).symm z)‖) →
      eLpNorm G p b'.addHaar ≤
        ENNReal.ofReal A * C * eLpNorm F p (weightedRestrict (riemannianVolume I M) Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_comp_extChartAt_symm_le_mul_eLpNorm_weightedRestrict
    (V := V) hp hΩ hψ x b' hK hKD
  refine ⟨C, hC, fun A F G hG hG0 hFG ↦ ?_⟩
  rw [← eLpNorm_restrict_eq_of_support_subset hG (Function.support_subset_iff'.2 hG0), mul_assoc]
  calc eLpNorm G p (b'.addHaar.restrict K)
      ≤ ENNReal.ofReal A *
          eLpNorm (fun z ↦ F ((extChartAt I x).symm z)) p (b'.addHaar.restrict K) :=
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
almost every `z ∈ K` for the Haar measure of a basis `b'`, the `Lᵖ` norm of `F` for the weighted
measure is at most `A C` times the `Lᵖ` norm of `G` for that Haar measure. -/
theorem exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le {p : ℝ≥0∞}
    (hp : p ≠ ⊤) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E)
    (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (A : ℝ) (F : M → V) (G : E → W),
      AEStronglyMeasurable F (weightedRestrict (riemannianVolume I M) Ω ψ) →
      (∀ᵐ y ∂weightedRestrict (riemannianVolume I M) Ω ψ,
        y ∉ (extChartAt I x).symm '' K → F y = 0) →
      (∀ᵐ z ∂b'.addHaar, z ∈ K → ‖F ((extChartAt I x).symm z)‖ ≤ A * ‖G z‖) →
      eLpNorm F p (weightedRestrict (riemannianVolume I M) Ω ψ) ≤
        ENNReal.ofReal A * C * eLpNorm G p b'.addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_comp_extChartAt_symm
    (V := V) hp hΩ hψ x b' hK hKD
  refine ⟨C, hC, fun A F G hF hF0 hFG ↦ ?_⟩
  calc eLpNorm F p (weightedRestrict (riemannianVolume I M) Ω ψ)
      ≤ C * eLpNorm (fun z ↦ F ((extChartAt I x).symm z)) p (b'.addHaar.restrict K) :=
        hle F hF hF0
    _ ≤ C * (ENNReal.ofReal A * eLpNorm G p (b'.addHaar.restrict K)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          (aestronglyMeasurable_comp_extChartAt_symm_restrict hF hΩ hψ x b' hK hKD)
          ((ae_restrict_iff' hK.measurableSet).2 hFG) p
    _ ≤ C * (ENNReal.ofReal A * eLpNorm G p b'.addHaar) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by ring

end SymplecticGeometry

end

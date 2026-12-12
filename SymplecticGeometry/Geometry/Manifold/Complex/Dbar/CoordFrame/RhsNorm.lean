/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrame.System
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartComparison
import SymplecticGeometry.Geometry.Manifold.WeightedL2.ChartReading
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import SymplecticGeometry.Topology.Instances.ENNReal.Lemmas

/-!
# Weighted `L²` norms of functions against the first component of the chart right side

Let `M` be a manifold modelled on a finite-dimensional complex normed space `E`, with a continuous
Riemannian metric and its volume, `Ω ⊆ M` open, `ψ` continuous on `Ω`, `φ = extChartAt 𝓘(ℝ, E) p`
and `K` a compact subset of `φ.target ∩ φ.symm ⁻¹' Ω`. The first component of
`SymplecticGeometry.weakDbarChartRhs b p b' ψ u h` is `κ (u ∘ φ.symm) e^{-ψ ∘ φ.symm}`, `κ` the
Riemannian Jacobian of `φ.symm` in the real basis `b'`. On `K`, the factor `κ e^{-ψ ∘ φ.symm}` is
bounded above and away from zero
(`SymplecticGeometry.exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le`), so the
comparison of `Lᵖ` norms through a chart in `WeightedL2/ChartComparison.lean` shows that the
weighted `L²` norm of `u` and the `L²` norm, for the Haar measure of `b'`, of this component cut
off to `K` agree up to a constant factor, when `u` vanishes almost everywhere off `φ.symm '' K`.

## Main results

* `SymplecticGeometry.aestronglyMeasurable_indicator_fst_weakDbarChartRhs`: for `u` almost
  everywhere strongly measurable for the weighted measure, the first component cut off to `K` is
  almost everywhere strongly measurable for Haar measure.
* `SymplecticGeometry.exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm`,
  `SymplecticGeometry.exists_eLpNorm_le_mul_eLpNorm_indicator_fst_weakDbarChartRhs`: the two
  comparisons of `L²` norms, with a constant independent of `u`.
* `SymplecticGeometry.memLp_indicator_fst_weakDbarChartRhs`: for `u` square-integrable for the
  weighted measure, the first component cut off to `K` is square-integrable for Haar measure.
* `SymplecticGeometry.tendsto_iff_tendsto_eLpNorm_indicator_fst_weakDbarChartRhs_sub`: for
  square-integrable functions vanishing almost everywhere off `φ.symm '' K`, convergence in the
  weighted `L²` space is equivalent to `L²` convergence, for Haar measure, of these cut-off first
  components. It applies the two comparisons to differences.
* `SymplecticGeometry.ae_restrict_fst_weakDbarChartRhs_eq_zero`,
  `SymplecticGeometry.fst_weakDbarChartRhs_ae_eq_indicator`,
  `SymplecticGeometry.memLp_restrict_fst_weakDbarChartRhs`: for `u` vanishing almost everywhere
  off `φ.symm '' K`, the first component vanishes almost everywhere on the chart image of `Ω` off
  `K`, by `SymplecticGeometry.ae_restrict_comp_extChartAt_symm_of_ae_notMem_image`, so it equals
  its cut-off to `K` there and, for `u` square-integrable, is square-integrable on every set `D`
  between `K` and the chart image of `Ω`. The first two take `ψ` only almost everywhere
  measurable for the volume restricted to `Ω`.
* `SymplecticGeometry.memLp_restrict_weakDbarChartRhs`: for `u` and a class `h` of `2`-forms,
  square-integrable for weights `ψ₁` and `ψ₃` and vanishing almost everywhere off `φ.symm '' K`,
  the whole right side, of weight `ψ₁`, is square-integrable on such a `D`, its second component
  by `SymplecticGeometry.ComplexL2Form.memLp_restrict_coordFrameReading₂`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {ι ι' : Type*} [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι ℂ E) (p : M)
  (b' : Module.Basis ι' ℝ E)

variable [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M} {ψ : M → ℝ}
  {K : Set E}

/-- On a compact subset `K` of the chart image of `Ω`, for `u` almost everywhere strongly
measurable for the weighted measure, the first component of the chart right side, cut off to `K`,
is almost everywhere strongly measurable for the Haar measure of `b'`. -/
theorem aestronglyMeasurable_indicator_fst_weakDbarChartRhs (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {u : M → ℂ} (hu : AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    AEStronglyMeasurable (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1)
      b'.addHaar := by
  set φ := extChartAt 𝓘(ℝ, E) p
  have hKt : K ⊆ φ.target := fun z hz ↦ (hKD hz).1
  rw [aestronglyMeasurable_indicator_iff hK.measurableSet,
    funext (fst_weakDbarChartRhs b p b' ψ u h)]
  have hκ : ContinuousOn (riemannianJacobian (I := 𝓘(ℝ, E)) b' φ.symm) K :=
    (continuousOn_riemannianJacobian b' (contMDiffOn_extChartAt_symm p)
      (isOpen_extChartAt_target p)).mono hKt
  have hw : ContinuousOn (fun z ↦ (Real.exp (-ψ (φ.symm z)) : ℂ)) K :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
      (hψ.neg.comp ((continuousOn_extChartAt_symm p).mono hKt) fun z hz ↦ (hKD hz).2))
  exact (hκ.aestronglyMeasurable hK.measurableSet).smul
    ((aestronglyMeasurable_comp_extChartAt_symm_restrict hu hΩ hψ p b'.addHaar hK hKD).mul
      (hw.aestronglyMeasurable hK.measurableSet))

/-- On a compact subset `K` of the chart image of `Ω`, the `L²` norm, for the Haar measure of
`b'`, of the first component of the chart right side cut off to `K` is at most a constant
multiple, independent of `u`, of the weighted `L²` norm of `u`. -/
theorem exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2),
      eLpNorm (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar ≤
        C * eLpNorm u 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le (V := ℂ)
    (W := ℂ) 2 hΩ hψ p b'.addHaar hK hKD
  obtain ⟨m, B, -, hmB⟩ :=
    exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le p b' hψ hK hKD
  -- Add `1` to the constant, so that the bound also holds when the right side is infinite.
  refine ⟨ENNReal.ofReal B * C + 1,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, ENNReal.one_ne_top⟩,
    fun u h ↦ ?_⟩
  by_cases hu : AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hu, ENNReal.mul_top (by simp)]
    exact le_top
  refine (hle B u _ (aestronglyMeasurable_indicator_fst_weakDbarChartRhs b p b' hΩ hψ hK hKD hu h)
      (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)).trans
    (by gcongr; exact le_self_add)
  rw [indicator_of_mem hz, norm_fst_weakDbarChartRhs]
  exact mul_le_mul_of_nonneg_right (hmB z hz).2 (norm_nonneg _)

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, the
weighted `L²` norm of a function `u` vanishing almost everywhere off `φ.symm '' K` is at most a
constant multiple, independent of `u`, of the `L²` norm, for the Haar measure of `b'`, of the first
component of the chart right side cut off to `K`. -/
theorem exists_eLpNorm_le_mul_eLpNorm_indicator_fst_weakDbarChartRhs (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2),
      AEStronglyMeasurable u ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) →
      (∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
        y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0) →
      eLpNorm u 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ) ≤
        C * eLpNorm (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℂ)
    (W := ℂ) (p := 2) ENNReal.ofNat_ne_top hΩ hψ p b'.addHaar hK hKD
  obtain ⟨m, B, hm, hmB⟩ :=
    exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le p b' hψ hK hKD
  refine ⟨ENNReal.ofReal m⁻¹ * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,
    fun u h hu hu0 ↦ hle m⁻¹ u _ hu hu0 (ae_of_all _ fun z hz ↦ ?_)⟩
  rw [indicator_of_mem hz, norm_fst_weakDbarChartRhs, le_inv_mul_iff₀ hm]
  exact mul_le_mul_of_nonneg_right (hmB z hz).1 (norm_nonneg _)

/-- On a compact subset `K` of the chart image of `Ω`, for `u` square-integrable for the weighted
measure, the first component of the chart right side, cut off to `K`, is square-integrable for
the Haar measure of `b'`. -/
theorem memLp_indicator_fst_weakDbarChartRhs (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {u : M → ℂ} (hu : MemLp u 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    MemLp (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar := by
  obtain ⟨C, hC, hle⟩ :=
    exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm (ψ := ψ) b p b' hΩ hψ hK hKD
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hle u h).trans_lt
    (ENNReal.mul_lt_top hC.lt_top ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).1 hu)))

/-- On a compact subset `K` of the chart image of `Ω` under the preferred chart `φ` at `p`, let
`u` be a family of square-integrable functions for the weighted measure and `u₀` another, all
vanishing almost everywhere off `φ.symm '' K`. Then `u` tends to `u₀` in the weighted `L²` space
along a filter `l` if and only if the first components of the chart right sides, cut off to `K`,
converge in `L²` for the Haar measure of `b'`. -/
theorem tendsto_iff_tendsto_eLpNorm_indicator_fst_weakDbarChartRhs_sub (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) {α : Type*} {l : Filter α}
    {u : α → Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    {u₀ : Lp ℂ 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ)}
    (hu : ∀ n, ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u n y = 0)
    (hu₀ : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u₀ y = 0) :
    Filter.Tendsto u l (nhds u₀) ↔ Filter.Tendsto (fun n ↦
      eLpNorm (K.indicator (fun z ↦ (weakDbarChartRhs b p b' ψ (u n) h z).1) -
        K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u₀ h z).1) 2 b'.addHaar) l (nhds 0) := by
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm (ψ := ψ) b p b' hΩ hψ hK hKD
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eLpNorm_le_mul_eLpNorm_indicator_fst_weakDbarChartRhs (ψ := ψ) b p b' hΩ hψ hK hKD
  -- The cut-off first component of the right side of `u n - u₀` is the difference of those of
  -- `u n` and `u₀`.
  have hsub : ∀ n, K.indicator (fun z ↦ (weakDbarChartRhs b p b' ψ (u n) h z).1) -
      K.indicator (fun z ↦ (weakDbarChartRhs b p b' ψ u₀ h z).1) =
      K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ (⇑(u n) - ⇑u₀) h z).1 := fun n ↦ by
    rw [← indicator_sub']
    exact congrArg K.indicator (funext fun z ↦ (fst_weakDbarChartRhs_sub b p b' ψ _ _ h z).symm)
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  simp_rw [hsub]
  refine ENNReal.tendsto_nhds_zero_iff_of_le_const_mul hC₂ hC₁
    (.of_forall fun n ↦ h₂ _ h ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)) ?_)
    (.of_forall fun n ↦ h₁ _ h)
  filter_upwards [hu n, hu₀] with y hy hy₀ hyK
  simp [hy hyK, hy₀ hyK]

/-- Let `K` be a subset of the target of the preferred chart `φ` at `p`. For `u` vanishing almost
everywhere off `φ.symm '' K` for the weighted measure, the first component of the chart right side
vanishes at almost every point of the chart image of `Ω` off `K`, for any additive Haar measure
`μ`. -/
theorem ae_restrict_fst_weakDbarChartRhs_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : IsOpen Ω) (hψ : AEMeasurable ψ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    {u : M → ℂ} (hu : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0)
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    ∀ᵐ z ∂μ.restrict ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω),
      z ∉ K → (weakDbarChartRhs b p b' ψ u h z).1 = 0 :=
  (ae_restrict_comp_extChartAt_symm_of_ae_notMem_image hΩ hψ p μ hKt hu).mono fun z hz hzK ↦ by
    rw [fst_weakDbarChartRhs, hz hzK, zero_mul, smul_zero]

/-- Let `K` be a subset of the target of the preferred chart `φ` at `p`. For `u` vanishing almost
everywhere off `φ.symm '' K` for the weighted measure, the first component of the chart right side
agrees almost everywhere on the chart image of `Ω`, for any additive Haar measure `μ`, with its
cut-off to `K`. -/
theorem fst_weakDbarChartRhs_ae_eq_indicator (μ : Measure E) [μ.IsAddHaarMeasure]
    (hΩ : IsOpen Ω) (hψ : AEMeasurable ψ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hKt : K ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    {u : M → ℂ} (hu : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0)
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    (fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) =ᵐ[μ.restrict
        ((extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)]
      K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1 :=
  (ae_restrict_fst_weakDbarChartRhs_eq_zero b p b' μ hΩ hψ hKt hu h).mono fun _ hz ↦
    (indicator_apply_eq_self (f := fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1).2 hz).symm

/-- Let `K` be a compact subset of the chart image of `Ω` under the preferred chart `φ` at `p`,
and `D` a set between `K` and the chart image of `Ω`. For `u` square-integrable for the weighted
measure and vanishing almost everywhere off `φ.symm '' K`, the first component of the chart right
side is square-integrable on `D` for the Haar measure of `b'`. -/
theorem memLp_restrict_fst_weakDbarChartRhs (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (hK : IsCompact K) {D : Set E} (hKD : K ⊆ D)
    (hD : D ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {u : M → ℂ} (hu : MemLp u 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ))
    (hu0 : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0)
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    MemLp (fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 (b'.addHaar.restrict D) :=
  ((memLp_indicator_fst_weakDbarChartRhs b p b' hΩ hψ hK (hKD.trans hD) hu h).restrict D).ae_eq
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hD
      (fst_weakDbarChartRhs_ae_eq_indicator b p b' _ hΩ (hψ.aemeasurable hΩ.measurableSet)
        (fun _ hz ↦ (hD (hKD hz)).1) hu0 h)))

/-- Let `K` be a compact subset of the chart image of `Ω` under the preferred chart `φ` at `p`,
and `D` a set between `K` and the chart image of `Ω`. For `u` a square-integrable function and
`h` a class of square-integrable `2`-forms, of weights `ψ₁` and `ψ₃` continuous on `Ω`, each
vanishing almost everywhere off `φ.symm '' K` for its weighted measure, the chart right side
`weakDbarChartRhs b p b' ψ₁ u h'`, `h'` a representative of `h`, is square-integrable on `D` for
the Haar measure of `b'`. -/
theorem memLp_restrict_weakDbarChartRhs [SecondCountableTopology M] [Fintype ι] {ψ₁ ψ₃ : M → ℝ}
    (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₃ : ContinuousOn ψ₃ Ω) (hK : IsCompact K)
    {D : Set E} (hKD : K ⊆ D)
    (hD : D ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω)
    {u : M → ℂ} (hu : MemLp u 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁))
    (hu0 : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₁,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0)
    {h : ComplexL2Form 𝓘(ℝ, E) M 2 ((riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃)}
    (hh0 : ∀ᵐ y ∂(riemannianVolume 𝓘(ℝ, E) M).weightedRestrict Ω ψ₃,
      y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → h y = 0) :
    MemLp (weakDbarChartRhs b p b' ψ₁ u
      fun q ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M 2 q).symm (h q)) 2
      (b'.addHaar.restrict D) := by
  refine memLp_prod_iff.2
    ⟨memLp_restrict_fst_weakDbarChartRhs b p b' hΩ hψ₁ hK hKD hD hu hu0 _, ?_⟩
  simp only [snd_weakDbarChartRhs]
  exact ComplexL2Form.memLp_restrict_coordFrameReading₂ b p _ hΩ hψ₃ hK hKD hD hh0

end SymplecticGeometry

end

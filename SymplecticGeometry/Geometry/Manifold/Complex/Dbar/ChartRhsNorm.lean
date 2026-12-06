/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.CoordFrameSystem
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.ChartComparison

/-!
# Weighted `L²` norms of functions against the first component of the chart right side

Let `M` be a manifold modelled on a finite-dimensional complex normed space `E`, with a continuous
Riemannian metric and its volume, `Ω ⊆ M` open, `ψ` continuous on `Ω`, `φ = extChartAt 𝓘(ℝ, E) p`
and `K` a compact subset of `φ.target ∩ φ.symm ⁻¹' Ω`. The first component of
`SymplecticGeometry.weakDbarChartRhs b p b' ψ u h` is `κ (u ∘ φ.symm) e^{-ψ ∘ φ.symm}`, `κ` the
Riemannian Jacobian of `φ.symm` in the real basis `b'`. On `K`, the factor `κ e^{-ψ ∘ φ.symm}` is
bounded above and away from zero
(`SymplecticGeometry.exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le`), so the
comparison of `Lᵖ` norms through a chart in
`Dbar/ChartComparison.lean` shows that the weighted `L²` norm of `u` and the `L²` norm, for the
Haar measure of `b'`, of this component cut off to `K` agree up to a constant factor, when `u`
vanishes almost everywhere off `φ.symm '' K`.

## Main results

* `SymplecticGeometry.norm_fst_weakDbarChartRhs`: the norm of the first component is
  `κ e^{-ψ ∘ φ.symm} ‖u ∘ φ.symm‖`.
* `SymplecticGeometry.aestronglyMeasurable_indicator_fst_weakDbarChartRhs`: for `u` almost
  everywhere strongly measurable for the weighted measure, the first component cut off to `K` is
  almost everywhere strongly measurable for Haar measure.
* `SymplecticGeometry.exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm`,
  `SymplecticGeometry.exists_eLpNorm_le_mul_eLpNorm_indicator_fst_weakDbarChartRhs`: the two
  comparisons of `L²` norms, with a constant independent of `u`.
* `SymplecticGeometry.memLp_indicator_fst_weakDbarChartRhs`: for `u` square-integrable for the
  weighted measure, the first component cut off to `K` is square-integrable for Haar measure.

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

/-- The norm of the first component of `weakDbarChartRhs b p b' ψ u h z` is
`κ z e^{-ψ (φ.symm z)} ‖u (φ.symm z)‖`, for `κ` the Riemannian Jacobian of the inverse chart
`φ.symm` in the real basis `b'`. -/
theorem norm_fst_weakDbarChartRhs (ψ : M → ℝ) (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2)
    (z : E) :
    ‖(weakDbarChartRhs b p b' ψ u h z).1‖ =
      riemannianJacobian (I := 𝓘(ℝ, E)) b' (extChartAt 𝓘(ℝ, E) p).symm z *
        Real.exp (-ψ ((extChartAt 𝓘(ℝ, E) p).symm z)) * ‖u ((extChartAt 𝓘(ℝ, E) p).symm z)‖ := by
  rw [fst_weakDbarChartRhs, norm_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (riemannianJacobian_nonneg b' _ z), Real.norm_of_nonneg (Real.exp_pos _).le]
  ring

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
    {u : M → ℂ} (hu : AEStronglyMeasurable u (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ))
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
    ((aestronglyMeasurable_comp_extChartAt_symm_restrict hu hΩ hψ p b' hK hKD).mul
      (hw.aestronglyMeasurable hK.measurableSet))

/-- On a compact subset `K` of the chart image of `Ω`, the `L²` norm, for the Haar measure of
`b'`, of the first component of the chart right side cut off to `K` is at most a constant
multiple, independent of `u`, of the weighted `L²` norm of `u`. -/
theorem exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt 𝓘(ℝ, E) p).target ∩ (extChartAt 𝓘(ℝ, E) p).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (u : M → ℂ) (h : RoughForm 𝓘(ℝ, E) M ℂ 2),
      AEStronglyMeasurable u (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) →
      eLpNorm (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar ≤
        C * eLpNorm u 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_le_mul_eLpNorm_weightedRestrict_of_ae_le (V := ℂ)
    (W := ℂ) two_ne_zero ENNReal.ofNat_ne_top hΩ hψ p b' hK hKD
  obtain ⟨m, B, -, hmB⟩ :=
    exists_pos_le_riemannianJacobian_extChartAt_symm_mul_exp_le p b' hψ hK hKD
  refine ⟨ENNReal.ofReal B * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,
    fun u h hu ↦ hle B u _ hu
      (aestronglyMeasurable_indicator_fst_weakDbarChartRhs b p b' hΩ hψ hK hKD hu h)
      (fun z hz ↦ indicator_of_notMem hz _) (ae_of_all _ fun z hz ↦ ?_)⟩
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
      AEStronglyMeasurable u (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) →
      (∀ᵐ y ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ,
        y ∉ (extChartAt 𝓘(ℝ, E) p).symm '' K → u y = 0) →
      eLpNorm u 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ) ≤
        C * eLpNorm (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_weightedRestrict_le_mul_eLpNorm_of_ae_le (V := ℂ)
    (W := ℂ) two_ne_zero ENNReal.ofNat_ne_top hΩ hψ p b' hK hKD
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
    {u : M → ℂ} (hu : MemLp u 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ))
    (h : RoughForm 𝓘(ℝ, E) M ℂ 2) :
    MemLp (K.indicator fun z ↦ (weakDbarChartRhs b p b' ψ u h z).1) 2 b'.addHaar := by
  obtain ⟨C, hC, hle⟩ :=
    exists_eLpNorm_indicator_fst_weakDbarChartRhs_le_mul_eLpNorm (ψ := ψ) b p b' hΩ hψ hK hKD
  exact memLp_iff.2 ((hle u h hu.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hC.lt_top (memLp_iff.1 hu)))

end SymplecticGeometry

end

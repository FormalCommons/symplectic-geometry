/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Weak
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

/-!
# The weighted measure against Haar measure in a chart

Let `M` carry a continuous Riemannian metric with volume `riemannianVolume I M`, let `Ω ⊆ M` be
open, `ψ` continuous on `Ω`, `φ = extChartAt I x` a preferred chart and `K` a compact subset of
`φ.target ∩ φ.symm ⁻¹' Ω`. This file compares, in both directions and for the Haar measure of any
real basis `b'` of the model, integrals for the weighted measure
`SymplecticGeometry.weightedRestrict (riemannianVolume I M) Ω ψ` with integrals over `K` of
readings through `φ.symm`. Both results are in the namespace `SymplecticGeometry`.

* `exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`:
  `∫_K g ∘ φ.symm ∂b'.addHaar` is at most a constant multiple of the weighted integral of
  `g ≥ 0`. This is
  `SymplecticGeometry.exists_setLIntegral_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`,
  stated there for the Haar measure of `Module.finBasis ℝ E`, carried to `b'.addHaar`, a constant
  multiple of it (`MeasureTheory.Measure.isAddLeftInvariant_eq_smul`).
* `exists_lintegral_weightedRestrict_le_mul_setLIntegral_comp_extChartAt_symm`:
  conversely, for `g ≥ 0` vanishing on `Ω` off `φ.symm '' K`, the weighted integral of `g` is at
  most a constant multiple of `∫_K g ∘ φ.symm ∂b'.addHaar`. By Tau Ceti's change of variables
  `Module.Basis.setLIntegral_riemannianVolume_image_of_injOn` for `φ.symm` on `K`, the weighted
  integral is the integral over `K` of `g ∘ φ.symm` against `κ e^{-ψ ∘ φ.symm}`, `κ` the
  Riemannian Jacobian of `φ.symm` in `b'`; this density is continuous on `K`
  (`TauCeti.continuousOn_riemannianJacobian`), hence bounded.

Together they compare weighted `L²` norms on `Ω` of functions and forms vanishing off `φ.symm '' K`
with the `L²` norms of their chart readings, as in the local estimates of Hörmander, §5.2.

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

/-- On a compact subset `K` of the chart image of an open set `Ω`, the integral over `K`, for the
Haar measure of a basis `b'` of the model, of a function `g ≥ 0` read in the preferred chart at
`x` is at most a constant multiple, independent of `g`, of its integral for the weighted measure
on `Ω`. -/
theorem exists_setLIntegral_addHaar_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (b' : Module.Basis ι ℝ E) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      ∫⁻ y in K, g ((extChartAt I x).symm y) ∂b'.addHaar ≤
        C * ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict hΩ hψ x hK hKD
  set c := b'.addHaar.addHaarScalarFactor (Module.finBasis ℝ E).addHaar
  refine ⟨c * C, ENNReal.mul_ne_top ENNReal.coe_ne_top hC, fun g ↦ ?_⟩
  rw [Measure.isAddLeftInvariant_eq_smul b'.addHaar (Module.finBasis ℝ E).addHaar,
    Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  gcongr
  exact hle g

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

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Measure.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# The Riemannian volume read in charts

This file compares measures on a manifold with measures on the model space, carried through the
inverse of a preferred chart.

* `TauCeti.aemeasurable_extChartAt_symm_restrict`: the inverse of the preferred chart at `x` is
  almost everywhere measurable for any measure on the model restricted to a measurable subset of
  the chart target, since it is continuous there.
* `TauCeti.ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm`: a property holds
  almost everywhere on an open set `Ω` for the Riemannian volume exactly when, in every preferred
  chart, it holds almost everywhere on the chart image of `Ω` for a Haar measure on the model.
* `TauCeti.map_restrict_extChartAt_symm_absolutelyContinuous`: Haar measure on the chart image of
  `Ω`, carried to the manifold by the inverse chart, is absolutely continuous with respect to the
  Riemannian volume restricted to `Ω`.

The last two rest on Tau Ceti's `TauCeti.ae_riemannianVolume`, which identifies the null sets of
the Riemannian volume with those of the atlas, and `Manifold.ae_iff_of_isAddHaarMeasure`.

* `TauCeti.integrableOn_riemannianVolume_iff_integrableOn_extChartAt_symm` and
  `TauCeti.setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm`: for a function that
  vanishes on `Ω` off the source of the preferred chart at `x`, integrability on `Ω` and the
  integral over `Ω` for the Riemannian volume are those of its reading through the inverse
  chart on the chart image of `Ω`, weighted by the Riemannian Jacobian of the inverse chart, for
  the Haar measure of a basis. They are Tau Ceti's
  `Module.Basis.integrableOn_riemannianVolume_image_iff_of_injOn` and
  `Module.Basis.setIntegral_riemannianVolume_image_of_injOn` for the inverse chart.
-/

public section

open Bundle MeasureTheory Set
open scoped Manifold

namespace TauCeti

section Measurable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace E] [OpensMeasurableSpace E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [BorelSpace M]

/-- The inverse of the preferred chart at `x` is almost everywhere measurable for any measure on
the model restricted to a measurable subset of the chart target. -/
theorem aemeasurable_extChartAt_symm_restrict (μ : Measure E) (x : M) {S : Set E}
    (hS : MeasurableSet S) (hSt : S ⊆ (extChartAt I x).target) :
    AEMeasurable (extChartAt I x).symm (μ.restrict S) :=
  ((continuousOn_extChartAt_symm x).mono hSt).aemeasurable hS

end Measurable

section ChartAE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M}

/-- A property holds at almost every point of an open set `Ω` for the Riemannian volume exactly
when, in every preferred chart, it holds at the inverse image of almost every point of the chart
image of `Ω`, for a Haar measure `ν` on the model. -/
theorem ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) {P : M → Prop} :
    (∀ᵐ p ∂(riemannianVolume I M).restrict Ω, P p) ↔
      ∀ x : M, ∀ᵐ y ∂ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω),
        P ((extChartAt I x).symm y) := by
  rw [ae_restrict_iff' hΩ.measurableSet]
  rw [ae_riemannianVolume, Manifold.ae_iff_of_isAddHaarMeasure ν]
  refine forall_congr' fun x ↦ ?_
  rw [ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ _).measurableSet]
  exact Filter.eventually_congr
    (ae_of_all _ fun y ↦ ⟨fun h hy ↦ h hy.1 hy.2, fun h h1 h2 ↦ h ⟨h1, h2⟩⟩)

/-- Haar measure on the chart image of an open set `Ω`, carried to `M` by the inverse of the
preferred chart at `x`, is absolutely continuous with respect to the Riemannian volume restricted
to `Ω`. -/
theorem map_restrict_extChartAt_symm_absolutelyContinuous (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) (x : M) :
    (ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω)).map
      (extChartAt I x).symm ≪ (riemannianVolume I M).restrict Ω := by
  have hm := aemeasurable_extChartAt_symm_restrict ν x
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).measurableSet inter_subset_left
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hm hs, measure_eq_zero_iff_ae_notMem]
  exact (ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm ν hΩ).1
    (measure_eq_zero_iff_ae_notMem.1 h0) x

end ChartAE

section ChartChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {Ω : Set M}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- For a function `h` that vanishes on an open set `Ω` off the source of the preferred chart at
`x`, integrability on `Ω` for the Riemannian volume is integrability on the chart image of `Ω`,
for the Haar measure of a basis `b`, of `h ∘ φ.symm` weighted by the Riemannian Jacobian of
`φ.symm`, where `φ = extChartAt 𝓘(ℝ, E) x`. -/
theorem integrableOn_riemannianVolume_iff_integrableOn_extChartAt_symm (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {h : M → G}
    (hh : ∀ y ∈ Ω, y ∉ (extChartAt 𝓘(ℝ, E) x).source → h y = 0) :
    IntegrableOn h Ω (riemannianVolume 𝓘(ℝ, E) M) ↔
      IntegrableOn (fun z ↦ riemannianJacobian (I := 𝓘(ℝ, E)) b (extChartAt 𝓘(ℝ, E) x).symm z •
          h ((extChartAt 𝓘(ℝ, E) x).symm z))
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) b.addHaar := by
  have hD := (isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x).measurableSet
  rw [← b.integrableOn_riemannianVolume_image_iff_of_injOn rfl hD
    ((extChartAt 𝓘(ℝ, E) x).symm.injOn.mono inter_subset_left)
    (fun z hz ↦ mdifferentiableAt_extChartAt_symm hz.1) h, image_inter_preimage,
    PartialEquiv.symm_image_target_eq_source, inter_comm]
  exact ⟨fun hi ↦ hi.mono_set inter_subset_left, fun hi ↦
    hi.of_forall_sdiff_eq_zero hΩ.measurableSet fun y hy ↦ hh y hy.1 fun hs ↦ hy.2 ⟨hy.1, hs⟩⟩

/-- For a function `h` that vanishes on an open set `Ω` off the source of the preferred chart at
`x`, the integral of `h` over `Ω` for the Riemannian volume is the integral over the chart image
of `Ω`, for the Haar measure of a basis `b`, of `h ∘ φ.symm` weighted by the Riemannian Jacobian
of `φ.symm`, where `φ = extChartAt 𝓘(ℝ, E) x`. -/
theorem setIntegral_riemannianVolume_eq_setIntegral_extChartAt_symm (hΩ : IsOpen Ω)
    (b : Module.Basis ι ℝ E) (x : M) {h : M → G}
    (hh : ∀ y ∈ Ω, y ∉ (extChartAt 𝓘(ℝ, E) x).source → h y = 0) :
    ∫ y in Ω, h y ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ z in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
        riemannianJacobian (I := 𝓘(ℝ, E)) b (extChartAt 𝓘(ℝ, E) x).symm z •
          h ((extChartAt 𝓘(ℝ, E) x).symm z) ∂b.addHaar := by
  have hD := (isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x).measurableSet
  rw [← b.setIntegral_riemannianVolume_image_of_injOn rfl hD
    ((extChartAt 𝓘(ℝ, E) x).symm.injOn.mono inter_subset_left)
    (fun z hz ↦ mdifferentiableAt_extChartAt_symm hz.1) h, image_inter_preimage,
    PartialEquiv.symm_image_target_eq_source, inter_comm,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun y hy ↦ hh y hy.1 fun hs ↦ hy.2 ⟨hy.1, hs⟩]

end ChartChangeOfVariables

end TauCeti

end

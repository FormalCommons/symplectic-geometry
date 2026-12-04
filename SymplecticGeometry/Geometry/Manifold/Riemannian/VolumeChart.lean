/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.Measure.Atlas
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

end TauCeti

end

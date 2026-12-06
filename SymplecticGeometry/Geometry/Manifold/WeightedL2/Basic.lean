/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.MeasureTheory.Measure.WeightedRestrict
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.LpOpen

/-!
# Smooth functions are dense in weighted `Lᵖ` spaces on a manifold

For a locally finite measure `μ` on a finite-dimensional manifold, an open set `Ω` and a weight
`ψ` continuous on `Ω`, smooth functions with compact support in `Ω` are dense in the `Lᵖ` spaces,
`1 ≤ p < ∞`, of the weighted measure `SymplecticGeometry.weightedRestrict μ Ω ψ` of
`MeasureTheory/Measure/WeightedRestrict.lean`.

The comparison of the weighted measure of a Riemannian volume with Haar measure in the charts is
in `Geometry/Manifold/WeightedL2/ChartComparison.lean`, and the chart readings of weighted
functions and square-integrable forms in `Geometry/Manifold/WeightedL2/ChartReading.lean`.

## Main results

* `SymplecticGeometry.dense_hasCompactSupport_contMDiff_weightedRestrict`: smooth functions with
  compact support in `Ω` are dense in the weighted `Lᵖ` spaces, `1 ≤ p < ∞`, for `μ` locally
  finite, by `MeasureTheory.Lp.dense_hasCompactSupport_contMDiff_tsupport_subset`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace SymplecticGeometry

section WeightedDense

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure M} {Ω : Set M} {ψ : M → ℝ} {p : ℝ≥0∞}

/-- On a finite-dimensional Hausdorff second-countable manifold with a locally finite measure `μ`,
for `Ω` open, `ψ` continuous on `Ω` and `1 ≤ p < ∞`, the classes of smooth functions with compact
support inside `Ω` are dense in the weighted space `Lp F p (weightedRestrict μ Ω ψ)`. -/
theorem dense_hasCompactSupport_contMDiff_weightedRestrict [IsLocallyFiniteMeasure μ]
    (hp : p ≠ ⊤) [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) :
    Dense {u : Lp F p (weightedRestrict μ Ω ψ) | ∃ g : M → F,
      u =ᵐ[weightedRestrict μ Ω ψ] g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
        ContMDiff I 𝓘(ℝ, F) ∞ g} :=
  Lp.dense_hasCompactSupport_contMDiff_tsupport_subset I hp hΩ
    (ae_weightedRestrict_mem hΩ.measurableSet)
    fun _ hK hKΩ ↦ weightedRestrict_lt_top_of_isCompact hΩ hψ hK hKΩ

end WeightedDense

end SymplecticGeometry

end

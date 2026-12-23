/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Extended charts

Facts about the extended charts `extChartAt I p` of a charted space that Mathlib's
`Mathlib/Geometry/Manifold/IsManifold/ExtChartAt.lean` does not state.

## Main results

* `Filter.EventuallyEq.of_extChartAt_comp`: two maps that eventually take values in the source of
  the chart at `p`, and that eventually agree after the extended chart at `p`, eventually agree.
* `tendsto_extChartAt_nhdsWithin_target`: the extended chart at `x` tends to its value at `x`
  within the target of the chart.
-/

public section

open Filter Topology

/-- Two maps that eventually take values in the source of the chart at `p`, and that eventually
agree after the extended chart at `p`, eventually agree. -/
theorem Filter.EventuallyEq.of_extChartAt_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {X : Type*} {l : Filter X} {Φ Ψ : X → M} {p : M}
    (hΦ : ∀ᶠ w in l, Φ w ∈ (chartAt H p).source) (hΨ : ∀ᶠ w in l, Ψ w ∈ (chartAt H p).source)
    (h : extChartAt I p ∘ Φ =ᶠ[l] extChartAt I p ∘ Ψ) : Φ =ᶠ[l] Ψ := by
  filter_upwards [hΦ, hΨ, h] with w hwΦ hwΨ hw
  exact (extChartAt I p).injOn (by rwa [extChartAt_source]) (by rwa [extChartAt_source]) hw

/-- The extended chart at `x` tends to its value at `x` within the target of the chart: the
preimage of a neighbourhood of `extChartAt I x x` within the target is a neighbourhood of `x`. -/
theorem tendsto_extChartAt_nhdsWithin_target {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    Tendsto (extChartAt I x) (𝓝 x) (𝓝[(extChartAt I x).target] (extChartAt I x x)) := by
  rw [nhdsWithin_extChartAt_target_eq, ← map_extChartAt_nhds]
  exact tendsto_map

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import TauCeti.Analysis.Calculus.ProjectionGraph
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Straightening a graph over the range of a projection in a chart of a manifold

Let `M` be a `C^n` manifold modelled on a normed space `E`, `a` a point of `M`, `Q` a continuous
projection of `E`, and `G : E → E` a map with values in the kernel of `Q`, with derivative zero at
the origin and `C^n` on a closed ball of radius `ρ`. Read in the extended chart at `a` and
translated to `a`, the graph `z ↦ z + G z` over the part of the range of `Q` in that ball is a
subset of `M`. This file gives a chart of the maximal `C^n` atlas of `M` at `a` that carries
this subset onto the range of `Q`. More precisely, for any set `S` of `M` that agrees with this
subset on an open neighbourhood `U` of `a`, among the points that the chart at `a` sends over the
ball, a point of the chart's source lies in `S` exactly when the chart sends it into the range of
`Q`.

The chart is the centred chart at `a` (`SymplecticGeometry.centeredExtChartAt`) followed by Tau
Ceti's graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball`, restricted to the
neighbourhood; Tau Ceti's `TauCeti.trans_mem_maximalAtlas_of_contDiffAt` shows that it is in the
maximal atlas.

The construction adapts Tau Ceti's `TauCeti.exists_chart_comp_sub`, which restricts a translation
of a normed space to an open set and composes a chart with it, to a chart of the maximal atlas of
a manifold, with the centred chart in place of the translation. The step that rewrites membership
in the range of `Q` through the graph chart follows Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`.

## Main declarations

* `SymplecticGeometry.exists_mem_maximalAtlas_mem_iff_mem_range`: a chart of the maximal atlas
  that carries such a set `S` onto the range of `Q`.
-/

public section

open Function Metric Set
open scoped Manifold

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Straightening a graph in the extended chart.** Let `a` be a point of a `C^n` manifold
modelled on `E`, `U` an open neighbourhood of `a`, `Q` a continuous projection of `E`, and
`G : E → E` a continuous map with values in the kernel of `Q`, with derivative zero at `0` and
`C^n` at each point of the closed ball of radius `ρ > 0`, such that `e a + (z + G z)` lies in the
target of the extended chart `e` at `a` for every `z` in the range of `Q` with `‖z‖ ≤ ρ`. Let `S`
be a set of points that, among the points `y` of `U` in the source of `e` with
`‖Q (e y - e a)‖ ≤ ρ`, are exactly the points `e.symm (e a + (z + G z))` for such `z`. Then there
is a chart `q` of the maximal `C^n` atlas with `a` in its source such that a point `y` of its
source lies in `S` if and only if `q y` lies in the range of `Q`. -/
theorem exists_mem_maximalAtlas_mem_iff_mem_range {n : WithTop ℕ∞}
    [IsManifold 𝓘(𝕜, E) n M] (a : M) {U : Set M} (hU : IsOpen U) (haU : a ∈ U)
    {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q) {G : E → E} (hGc : Continuous G)
    (hQG : ∀ v, Q (G v) = 0) (hGd : HasFDerivAt G (0 : E →L[𝕜] E) 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hGn : ∀ v ∈ closedBall (0 : E) ρ, ContDiffAt 𝕜 n G v)
    (htgt : ∀ z ∈ range Q ∩ closedBall 0 ρ,
      extChartAt 𝓘(𝕜, E) a a + (z + G z) ∈ (extChartAt 𝓘(𝕜, E) a).target)
    {S : Set M} (hS : ∀ y ∈ U, y ∈ (extChartAt 𝓘(𝕜, E) a).source →
      ‖Q (extChartAt 𝓘(𝕜, E) a y - extChartAt 𝓘(𝕜, E) a a)‖ ≤ ρ →
      (y ∈ S ↔ y ∈ (fun z ↦ (extChartAt 𝓘(𝕜, E) a).symm
        (extChartAt 𝓘(𝕜, E) a a + (z + G z))) '' (range Q ∩ closedBall 0 ρ))) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ S ↔ q y ∈ range Q := by
  set e := extChartAt 𝓘(𝕜, E) a
  set κ := centeredExtChartAt 𝓘(𝕜, E) a with hκ
  obtain ⟨qE, hqs, -, -, -, hqC, hqCs, hqP⟩ :=
    Q.exists_projectionGraphChart_ball G hQ hGc hQG hGd hGn
  have hκs : κ.source = e.source := centeredExtChartAt_source_eq_extChartAt_source _ a
  refine ⟨(κ ≫ₕ qE).restr U, restr_mem_maximalAtlas _
    (TauCeti.trans_mem_maximalAtlas_of_contDiffAt (centeredExtChartAt_mem_maximalAtlas a) hqC hqCs)
    hU,
    ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hU, OpenPartialHomeomorph.trans_source, hqs]
    exact ⟨⟨mem_centeredExtChartAt_source _ a, by simpa [hκ] using hρ⟩, haU⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hU, OpenPartialHomeomorph.trans_source, hqs] at hy
  obtain ⟨⟨hyκ, hyP⟩, hyU⟩ := hy
  have hye : y ∈ e.source := hκs ▸ hyκ
  have hκy : κ y = e y - e a := centeredExtChartAt_apply _ a y
  rw [hS y hyU hye (hκy ▸ (mem_ball_zero_iff.1 hyP).le)]
  have hR : range Q = ((Q : E →ₗ[𝕜] E).range : Set E) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  have hqP' : qE (κ y) ∈ range Q ↔ κ y ∈ (fun v ↦ v + G v) '' (range Q ∩ closedBall 0 ρ) := by
    rw [hR]
    exact hqP _ (hqs ▸ hyP)
  rw [OpenPartialHomeomorph.restr_apply, OpenPartialHomeomorph.coe_trans, comp_apply, hqP']
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, ?_⟩
    rw [hκy, e.right_inv (htgt z hz), add_sub_cancel_left]
  · rintro ⟨z, hz, hzy⟩
    simp only at hzy
    refine ⟨z, hz, ?_⟩
    dsimp only
    rw [hzy, hκy, add_sub_cancel, e.left_inv hye]

end SymplecticGeometry

end

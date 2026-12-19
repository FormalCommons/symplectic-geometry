/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import SymplecticGeometry.Analysis.Calculus.ProjectionGraph
import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import TauCeti.Analysis.Calculus.ProjectionGraph
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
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

Conversely, over `ℝ` or `ℂ` and in finite dimension, a graph that a slice chart of the maximal
`C^n` atlas flattens onto the range of `Q` is `C^n`: if the points of `M` over the range of `Q`
near `v` lie in a set `S`, and the point over `v` lies in the source of such a slice chart for
`S`, then `G` is `C^n` at `v`. This is `ContDiffAt.of_comp_graph_mem_range` applied to the change
of charts from the extended chart at `a` to the slice chart, which is `C^n` with invertible
derivative (Tau Ceti's `ModelWithCorners.contDiffOn_extend_comp_extend_symm` and
`ModelWithCorners.isInvertible_fderiv_extend_comp_extend_symm`).

The construction adapts Tau Ceti's `TauCeti.exists_chart_comp_sub`, which restricts a translation
of a normed space to an open set and composes a chart with it, to a chart of the maximal atlas of
a manifold, with the centred chart in place of the translation. The step that rewrites membership
in the range of `Q` through the graph chart follows Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`.

## Main declarations

* `SymplecticGeometry.exists_mem_maximalAtlas_mem_iff_mem_range`: a chart of the maximal atlas
  that carries such a set `S` onto the range of `Q`.
* `SymplecticGeometry.contDiffAt_of_isSliceChart_graph`: a graph flattened by a slice chart of
  the maximal `C^n` atlas is `C^n`.
-/

public section

open Filter Function Metric Set TauCeti Topology
open scoped Manifold

namespace SymplecticGeometry

section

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


end

section Regularity

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **A graph flattened by a slice chart is as regular as the chart.** Let `M` be a `C^n`
manifold, `n ≠ 0`, modelled on a finite-dimensional space `E` over `ℝ` or `ℂ`, `a` a point of
`M` and `e` the extended chart at `a`. Let `Q` be a continuous projection of `E` and `G : E → E`
a map with `Q ∘ G = 0` and `G ∘ Q = G`, differentiable at a point `v` of the range of `Q`, such
that `e a + (v + G v)` lies in the target of `e`. Suppose that `e.symm (e a + (z + G z))` lies in
a set `S` of `M` for every `z` of the range of `Q` near `v`, and that the point over `v` lies in
the source of a chart `q` of the maximal `C^n` atlas that is a slice chart for `S` with slice the
range of `Q`. Then `G` is `C^n` at `v`. -/
theorem contDiffAt_of_isSliceChart_graph {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M] (hn : n ≠ 0)
    (a : M) {Q : E →L[𝕜] E} (hQ : IsIdempotentElem Q) {G : E → E} (hQG : ∀ x, Q (G x) = 0)
    (hGQ : ∀ x, G (Q x) = G x) {v : E} (hv : v ∈ range Q) (hG : DifferentiableAt 𝕜 G v)
    (htgt : extChartAt 𝓘(𝕜, E) a a + (v + G v) ∈ (extChartAt 𝓘(𝕜, E) a).target) {S : Set M}
    (hS : ∀ᶠ z in 𝓝 v, z ∈ range Q →
      (extChartAt 𝓘(𝕜, E) a).symm (extChartAt 𝓘(𝕜, E) a a + (z + G z)) ∈ S)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hvq : (extChartAt 𝓘(𝕜, E) a).symm (extChartAt 𝓘(𝕜, E) a a + (v + G v)) ∈ q.source)
    (hsl : IsSliceChart q (range Q) S) :
    ContDiffAt 𝕜 n G v := by
  set e := extChartAt 𝓘(𝕜, E) a with he
  -- The change of charts from `e` to `q`, `C^n` with invertible derivative near the graph.
  set Φ := q.extend 𝓘(𝕜, E) ∘ ((chartAt E a).extend 𝓘(𝕜, E)).symm with hΦ
  set D := e.target ∩ e.symm ⁻¹' q.source
  have hD : IsOpen D := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) q.open_source
  have hx₀ : e a + (v + G v) ∈ D := ⟨htgt, hvq⟩
  have hΦn : ContDiffAt 𝕜 n Φ (e a + (v + G v)) :=
    ((modelWithCornersSelf 𝕜 E).contDiffOn_extend_comp_extend_symm
      (IsManifold.chart_mem_maximalAtlas a) hq).contDiffAt (hD.mem_nhds hx₀)
  obtain ⟨Φ', hΦ'⟩ := (modelWithCornersSelf 𝕜 E).isInvertible_fderiv_extend_comp_extend_symm hn
    (IsManifold.chart_mem_maximalAtlas a) hq (hD.interior_eq.symm ▸ hx₀)
  have hΦd : HasFDerivAt Φ (Φ' : E →L[𝕜] E) (e a + (v + G v)) :=
    hΦ' ▸ (hΦn.differentiableAt hn).hasFDerivAt
  have hΓc : ContinuousAt (fun z ↦ e.symm (e a + (z + G z))) v :=
    (continuousAt_extChartAt_symm'' htgt).comp (f := fun z ↦ e a + (z + G z))
      (continuousAt_const.add (continuousAt_id.add hG.continuousAt))
  refine ContDiffAt.of_comp_graph_mem_range hQ hQG hGQ (LinearMap.mem_range.2 hv) hG
    (φ := fun x ↦ Φ (e a + x)) (φ' := Φ') (hΦn.comp _ (contDiffAt_const.add contDiffAt_id))
    (by simpa [Function.comp_def] using hΦd.comp _ ((hasFDerivAt_id _).const_add (e a))) hn ?_
  -- The chart `q` sends the graph into the range of `Q`, since the graph lies in `S`.
  filter_upwards [hS, hΓc.preimage_mem_nhds (q.open_source.mem_nhds hvq)] with w hwS hwq hwQ
  have := (isSliceChart_iff.1 hsl _ hwq).1 (hwS (LinearMap.mem_range.1 hwQ))
  exact LinearMap.mem_range.2 (by simpa [hΦ, he] using this)

end Regularity

end SymplecticGeometry

end

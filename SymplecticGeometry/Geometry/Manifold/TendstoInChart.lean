/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform convergence read in a chart

Let `x : ℝ → M` be a continuous curve in a manifold without boundary whose values over a compact
set `S` lie in the source of the chart `e = extChartAt I p`, and let `g T` be maps from a type
`Z`, with a projection `π : Z → ℝ` into `S`, to the model space. If `g T z → e (x (π z))`
uniformly on a set of points `z`, then, read back on `M`, the maps `e.symm ∘ g T` converge to
`x ∘ π` uniformly there, in the sense of neighbourhoods of the diagonal of `M`. The map
`(y, t) ↦ (e.symm y, x t)` sends the graph of `e ∘ x` over `S`, which is compact, into the
diagonal; a uniform thickening of that graph is then sent into any neighbourhood of it.

## Main results

* `SymplecticGeometry.eventually_extChartAt_symm_mem_of_norm_sub_le`: the statement above.
-/

public section

open Filter Set Topology

namespace SymplecticGeometry

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M] [I.Boundaryless]
  {p : M} {x : ℝ → M}

/-- Let `x` be a continuous curve with `x t` in the source of `e = extChartAt I p` for `t` in a
compact set `S`, let `π : Z → ℝ` send a set `s` into `S`, and let `g T : Z → E` be maps such that
`g T z → e (x (π z))` uniformly on `s` along `l`. Then, read back on `M`, the maps converge to
`x ∘ π` uniformly on `s`: for every neighbourhood `W` of the diagonal of `M`, for `T` far out,
`(e.symm (g T z), x (π z)) ∈ W` for all `z ∈ s`. -/
theorem eventually_extChartAt_symm_mem_of_norm_sub_le (hx : Continuous x)
    {S : Set ℝ} (hS : IsCompact S) (hxs : ∀ t ∈ S, x t ∈ (extChartAt I p).source)
    {Z β : Type*} {π : Z → ℝ} {s : Set Z} (hπ : ∀ z ∈ s, π z ∈ S) {l : Filter β}
    {g : β → Z → E} (hg : ∀ ε > 0, ∀ᶠ T in l, ∀ z ∈ s, ‖g T z - extChartAt I p (x (π z))‖ ≤ ε)
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ T in l, ∀ z ∈ s, ((extChartAt I p).symm (g T z), x (π z)) ∈ W := by
  -- The map `(y, t) ↦ (e.symm y, x t)` sends the graph of `e ∘ x` over `S` into the diagonal.
  set F : E × ℝ → M × M := fun q ↦ ((extChartAt I p).symm q.1, x q.2)
  have hF : ContinuousOn F ((extChartAt I p).target ×ˢ univ) :=
    ((continuousOn_extChartAt_symm p).comp continuousOn_fst
      fun q (hq : q ∈ (extChartAt I p).target ×ˢ univ) ↦ hq.1).prodMk
      (hx.comp continuous_snd).continuousOn
  set O := (extChartAt I p).target ×ˢ univ ∩ F ⁻¹' interior W
  have hO : IsOpen O := hF.isOpen_inter_preimage ((isOpen_extChartAt_target p).prod isOpen_univ)
    isOpen_interior
  have hC : IsCompact ((fun t ↦ (extChartAt I p (x t), t)) '' S) := by
    refine hS.image_of_continuousOn (ContinuousOn.prodMk ?_ continuousOn_id)
    exact (continuousOn_extChartAt p).comp hx.continuousOn fun t ht ↦ hxs t ht
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨(extChartAt I p).map_source (hxs t ht), mem_univ _⟩, ?_⟩
    simp only [mem_preimage, F, (extChartAt I p).left_inv (hxs t ht)]
    exact subset_interior_iff_mem_nhdsSet.2 hW (mem_diagonal _))
  filter_upwards [hg (δ / 2) (by positivity)] with T hT z hz
  have hmem : (g T z, π z) ∈ O := by
    refine hδO (Metric.mem_thickening_iff.2 ⟨_, ⟨π z, hπ z hz, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_left (norm_nonneg _)]
    linarith [hT z hz]
  exact interior_subset hmem.2

end SymplecticGeometry

end

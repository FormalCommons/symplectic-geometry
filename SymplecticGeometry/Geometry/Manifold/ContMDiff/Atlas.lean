/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness read in extended charts

Mathlib's `contMDiffOn_extChartAt_symm` says that the inverse of an extended chart is smooth on
the chart target, as a map from the model vector space, and `contMDiffOn_extChartAt` that the
extended chart is smooth on its source. This file draws consequences of these two facts.

When the model has no boundary the chart target is open, so the inverse chart is smooth at each
of its points. Composing with the chart or its inverse, and reading smoothness between normed
spaces by `contMDiffOn_iff_contDiffOn`, a smooth map into a normed space has a smooth coordinate
expression in every chart, and so does a smooth map from a normed space into a manifold.

## Main results

* `contMDiffAt_extChartAt_symm`: on a manifold whose model has no boundary, the inverse of an
  extended chart is `C^n` at each point of the chart target.
* `ContMDiff.contDiffOn_comp_extChartAt_symm`: a `C^n` map into a normed space is `C^n` in every
  chart.
* `ContMDiffOn.contDiffOn_comp_extChartAt_symm`: a map into a normed space that is `C^n` on `s`
  is `C^n` in every chart, on the points of the chart target that the inverse chart sends into `s`.
* `ContMDiffOn.contDiffOn_extend_comp_of_mem_maximalAtlas`: a map from a normed space into a
  manifold, `C^n` on a set, is `C^n` read in every extended chart of the maximal atlas, where its
  reading is defined. It is the counterpart of Tau Ceti's
  `ContMDiffOn.contDiffOn_comp_symm_of_mem_maximalAtlas`, which reads a map out of the manifold
  through the inverse of such a chart.
* `ContMDiffOn.contDiffOn_extChartAt_comp_inter`: the case of the preferred chart at a point.
  Tau Ceti's `ContMDiffOn.contDiffOn_extChartAt_comp` is the form for a set that `g` maps into
  the source of the chart.
-/

public section

open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F}
  {n : WithTop ℕ∞} [IsManifold I n M]

/-- On a `C^n` manifold whose model has no boundary, the inverse of the extended chart at `x` is
`C^n` at each point of the chart target. -/
theorem contMDiffAt_extChartAt_symm [I.Boundaryless] {x : M} {y : E}
    (hy : y ∈ (extChartAt I x).target) :
    ContMDiffAt 𝓘(𝕜, E) I n (extChartAt I x).symm y :=
  (contMDiffOn_extChartAt_symm x).contMDiffAt (extChartAt_target_mem_nhds' hy)

/-- A `C^n` map into a normed space is `C^n` in every chart: its coordinate expression
`f ∘ (extChartAt I x).symm` is `C^n` on the target of the extended chart. -/
theorem ContMDiff.contDiffOn_comp_extChartAt_symm
    (hf : ContMDiff I 𝓘(𝕜, F) n f) (x : M) :
    ContDiffOn 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x).target :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))

/-- A map into a normed space that is `C^n` on a set `s` is `C^n` in every chart: its coordinate
expression `f ∘ (extChartAt I x).symm` is `C^n` on the points of the target of the extended chart
that the inverse chart maps into `s`. -/
theorem ContMDiffOn.contDiffOn_comp_extChartAt_symm
    {s : Set M} (hf : ContMDiffOn I 𝓘(𝕜, F) n f s) (x : M) :
    ContDiffOn 𝕜 n (f ∘ (extChartAt I x).symm)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' s) :=
  contMDiffOn_iff_contDiffOn.mp (hf.comp' (contMDiffOn_extChartAt_symm x))

/-- A map `g` from a normed space into a manifold `N`, `C^n` on a set `s`, read in a chart `e` of
the `C^n` maximal atlas of `N` extended by the model `I`: the map `e.extend I ∘ g` is `C^n` on the
points of `s` that `g` sends into the source of `e`. -/
theorem ContMDiffOn.contDiffOn_extend_comp_of_mem_maximalAtlas {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {m : WithTop ℕ∞} {g : F → N} {s : Set F}
    (hg : ContMDiffOn 𝓘(𝕜, F) I m g s) {e : OpenPartialHomeomorph N H}
    (he : e ∈ IsManifold.maximalAtlas I m N) :
    ContDiffOn 𝕜 m (e.extend I ∘ g) (s ∩ g ⁻¹' e.source) :=
  contMDiffOn_iff_contDiffOn.1 <|
    (e.contMDiffOn_extend he).comp (hg.mono Set.inter_subset_left) fun _ hy ↦ hy.2

/-- A map from a normed space into `M` that is `C^n` on a set `s` is `C^n` in every chart: its
reading `extChartAt I x ∘ g` is `C^n` on the points of `s` that `g` maps into the source of the
chart at `x`. -/
theorem ContMDiffOn.contDiffOn_extChartAt_comp_inter {g : F → M}
    {s : Set F} (hg : ContMDiffOn 𝓘(𝕜, F) I n g s) (x : M) :
    ContDiffOn 𝕜 n (extChartAt I x ∘ g) (s ∩ g ⁻¹' (chartAt H x).source) :=
  hg.contDiffOn_extend_comp_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)

end

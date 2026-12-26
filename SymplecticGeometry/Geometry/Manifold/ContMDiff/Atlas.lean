/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.ExtChartAt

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
  through the inverse of such a chart, and of Tau Ceti's
  `OpenPartialHomeomorph.contDiffOn_extend_comp`, which reads a map between manifolds in charts
  of both maximal atlases. For the preferred chart at a point, Tau Ceti's
  `ContMDiffOn.contDiffOn_extChartAt_comp` is the form for a set that `g` maps into the source
  of the chart.
* `ContMDiffOn.contDiffOn_comp_extChartAt_symm_prodMap`: on a product `M × E'` with a normed
  space `E'`, a map `C^n` on a set `s` is `C^n`, read in the chart `(y, v) ↦ (φ⁻¹ y, v)`, on the
  points that this chart sends into `s`.
* `isOpen_setOf_extChartAt_symm_prodMk_mem`: for a model without boundary and an open `s`, that
  set of points is open.
* `ContMDiffAt.exists_contDiffOn_comp_extChartAt_symm_prodMap`: on a product `M × E'` with a
  normed space `E'`, a map `C¹` at `x` is `C¹`, read in the chart `(y, v) ↦ (φ⁻¹ y, v)`, on the
  part of a neighbourhood of the image of `x` in the range of the model. The chart formulas are
  Tau Ceti's `TauCeti.extChartAt_prod_modelSpace_apply` and
  `TauCeti.extChartAt_prod_modelSpace_symm_apply`.
* `ContMDiff.hasStrictFDerivAt_comp_extChartAt_symm`: a `C^n` map into a normed space, with
  `n ≠ 0`, read in the extended chart at a point, has a strict derivative at the point of it.
* `ContMDiffAt.exists_lipschitzOnWith_comp_symm`: a map into a normed space that is `C¹` at a
  point of a manifold without boundary is Lipschitz near the image of that point in each chart of
  the `C¹` maximal atlas, read through the inverse of the chart, by Mathlib's
  `ContDiffAt.exists_lipschitzOnWith`.
-/

public section

open scoped Manifold Topology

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

/-- Let `g : M × E' → F` be `C^n` on a set `s`, for a normed space `E'`. In the chart
`(y, v) ↦ (φ⁻¹ y, v)`, where `φ` is the extended chart of `M` at `x`, `g` is `C^n` on the points
`(y, v)` with `y` in the target of `φ` and `(φ⁻¹ y, v) ∈ s`. -/
theorem ContMDiffOn.contDiffOn_comp_extChartAt_symm_prodMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {g : M × E' → F} {s : Set (M × E')}
    (hg : ContMDiffOn (I.prod 𝓘(𝕜, E')) 𝓘(𝕜, F) n g s) (x : M) :
    ContDiffOn 𝕜 n (fun p : E × E' ↦ g ((extChartAt I x).symm p.1, p.2))
      {p | p.1 ∈ (extChartAt I x).target ∧ ((extChartAt I x).symm p.1, p.2) ∈ s} := by
  have h := hg.contDiffOn_comp_extChartAt_symm (x, (0 : E'))
  have hg' : g ∘ (extChartAt (I.prod 𝓘(𝕜, E')) (x, (0 : E'))).symm =
      fun p : E × E' ↦ g ((extChartAt I x).symm p.1, p.2) :=
    funext fun p ↦ by rw [Function.comp_apply, TauCeti.extChartAt_prod_modelSpace_symm_apply]
  have hs : (extChartAt (I.prod 𝓘(𝕜, E')) (x, (0 : E'))).target ∩
      (extChartAt (I.prod 𝓘(𝕜, E')) (x, (0 : E'))).symm ⁻¹' s =
      {p | p.1 ∈ (extChartAt I x).target ∧ ((extChartAt I x).symm p.1, p.2) ∈ s} := by
    ext p
    simp only [TauCeti.extChartAt_prod_modelSpace_target, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_univ, and_true, Set.mem_preimage, TauCeti.extChartAt_prod_modelSpace_symm_apply,
      Set.mem_ofPred_eq]
  rwa [hg', hs] at h

/-- On a manifold whose model has no boundary, for an open set `s` of `M × E'`, the points
`(y, v)` of `E × E'` with `y` in the target of the extended chart `φ` of `M` at `x` and
`(φ⁻¹ y, v) ∈ s` form an open set: the set of
`ContMDiffOn.contDiffOn_comp_extChartAt_symm_prodMap`. -/
theorem isOpen_setOf_extChartAt_symm_prodMk_mem [I.Boundaryless] {E' : Type*}
    [TopologicalSpace E'] {s : Set (M × E')} (hs : IsOpen s) (x : M) :
    IsOpen {p : E × E' | p.1 ∈ (extChartAt I x).target ∧ ((extChartAt I x).symm p.1, p.2) ∈ s} := by
  have h := ((continuousOn_extChartAt_symm (I := I) x).prodMap
    continuousOn_id).isOpen_inter_preimage
    ((isOpen_extChartAt_target (I := I) x).prod isOpen_univ) hs
  convert h using 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    Set.mem_preimage, Prod.map_apply', id_eq]

/-- Let `g : M × E' → F` be `C¹` at `x`, for a normed space `E'`. In the chart
`(y, v) ↦ (φ⁻¹ y, v)`, where `φ` is the extended chart of `M` at `x.1`, `g` is `C¹` on the part of
a neighbourhood of the image of `x` in the range `range I ×ˢ univ` of the product model. -/
theorem ContMDiffAt.exists_contDiffOn_comp_extChartAt_symm_prodMap {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {g : M × E' → F} {x : M × E'}
    (hg : ContMDiffAt (I.prod 𝓘(𝕜, E')) 𝓘(𝕜, F) 1 g x) :
    ∃ U ∈ 𝓝 (extChartAt I x.1 x.1, x.2),
      ContDiffOn 𝕜 1 (fun p : E × E' ↦ g ((extChartAt I x.1).symm p.1, p.2))
        (U ∩ Set.range I ×ˢ Set.univ) := by
  have h := contMDiffWithinAt_iff_contDiffWithinAt.1 (contMDiffAt_iff_source.1 hg)
  obtain ⟨u, hu, hxu, hu'⟩ := h.contDiffOn' le_rfl (by simp)
  have hg' : g ∘ (extChartAt (I.prod 𝓘(𝕜, E')) x).symm =
      fun p : E × E' ↦ g ((extChartAt I x.1).symm p.1, p.2) :=
    funext fun p ↦ by rw [Function.comp_apply, TauCeti.extChartAt_prod_modelSpace_symm_apply]
  rw [Set.insert_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x)), hg',
    Set.inter_comm, ModelWithCorners.range_prod_of_boundaryless] at hu'
  rw [TauCeti.extChartAt_prod_modelSpace_apply] at hxu
  exact ⟨u, hu.mem_nhds hxu, hu'⟩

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

section Lipschitz

variable {𝕂 : Type*} [RCLike 𝕂] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕂 F']
  {N : Type*} [TopologicalSpace N] [ChartedSpace E' N]

/-- **A `C^n` map read in a chart has a strict derivative.** On a `C^n` manifold `N` modelled on
`E'`, with `n ≠ 0`, a `C^n` map `h : N → F'` read in the extended chart at `x` has its derivative
at the point of `x` as a strict derivative there. -/
theorem ContMDiff.hasStrictFDerivAt_comp_extChartAt_symm [IsManifold 𝓘(𝕂, E') n N]
    {h : N → F'} (hh : ContMDiff 𝓘(𝕂, E') 𝓘(𝕂, F') n h) (hn : n ≠ 0) (x : N) :
    HasStrictFDerivAt (h ∘ (extChartAt 𝓘(𝕂, E') x).symm)
      (fderiv 𝕂 (h ∘ (extChartAt 𝓘(𝕂, E') x).symm) (extChartAt 𝓘(𝕂, E') x x))
      (extChartAt 𝓘(𝕂, E') x x) :=
  ((hh.contDiffOn_comp_extChartAt_symm x).contDiffAt
    (extChartAt_target_mem_nhds x)).hasStrictFDerivAt_fderiv hn

/-- **A `C¹` map read through a chart is locally Lipschitz.** Let `e` be a chart of the `C¹`
maximal atlas of a manifold `N` modelled on `E'` without boundary, and `y` a point of its target.
If `h : N → F'` is `C¹` at `e.symm y`, then `h ∘ e.symm` is Lipschitz on a neighbourhood of
`y`. -/
theorem ContMDiffAt.exists_lipschitzOnWith_comp_symm {e : OpenPartialHomeomorph N E'}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕂, E') 1 N) {y : E'} (hy : y ∈ e.target) {h : N → F'}
    (hh : ContMDiffAt 𝓘(𝕂, E') 𝓘(𝕂, F') 1 h (e.symm y)) :
    ∃ K : NNReal, ∃ t ∈ 𝓝 y, LipschitzOnWith K (h ∘ e.symm) t :=
  (contMDiffAt_iff_contDiffAt.1 <| hh.comp y <|
    contMDiffAt_symm_of_mem_maximalAtlas he hy).exists_lipschitzOnWith

end Lipschitz

end

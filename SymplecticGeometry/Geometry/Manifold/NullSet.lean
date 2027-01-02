/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.Sard.Basic
import TauCeti.MeasureTheory.Measure.PartialEquiv

/-!
# Null sets and chartwise almost everywhere in a manifold

On a manifold whose model space `E` is finite-dimensional, Tau Ceti's `TauCeti.IsNullSet` says
that a set has measure zero in every chart. This file shows that a discrete set is null when `E`
is nontrivial, and deduces that the points of a manifold of dimension greater than one that lie
neither on a discrete set nor on countably many differentiable curves form a dense set.

It also reads Tau Ceti's filter `TauCeti.Manifold.ae`, of complements of null sets, in a single
chart: a property that holds at the preimage of almost every point of a chart target holds
almost everywhere on the chart source. Finally, two maps continuous on an open set that agree
almost everywhere on it agree at every point of it.

## Main results

* `IsDiscrete.isNullSet`: a discrete set is null.
* `SymplecticGeometry.dense_compl_union_iUnion_range`: if `1 < finrank ℝ E`, the complement of
  the union of a discrete set and the ranges of countably many differentiable curves `ℝ → M` is
  dense.
* `SymplecticGeometry.dense_compl_iUnion_range_addCircle`: if `1 < finrank ℝ E`, the complement
  of the union of the ranges of countably many differentiable loops `AddCircle p → M` is dense.
* `TauCeti.Manifold.ae_of_ae_extend`: a property that holds, in a chart of the `C¹` maximal atlas,
  at the preimage of almost every point of the chart target holds almost everywhere on the chart
  source, for Tau Ceti's filter `TauCeti.Manifold.ae`; this is the converse of Tau Ceti's
  `TauCeti.Manifold.ae_extend_of_ae`.
* `TauCeti.Manifold.ae_imp_eq_comp_extChartAt_of_ae_restrict`: if the reading of a function
  through the inverse of the preferred chart agrees almost everywhere on the chart image of an
  open set `Ω` with a function `G` on the model, then the function agrees with `G` read in the
  chart almost everywhere on the part of `Ω` in the chart source.
* `TauCeti.Manifold.eqOn_of_ae_imp`: two maps that are continuous on an open set and agree almost
  everywhere on it agree on all of it, the local form of Tau Ceti's `TauCeti.Manifold.eq_of_ae_eq`.

The curves are null by Tau Ceti's `MDifferentiable.isNullSet_range_of_finrank_lt_finrank`, and
the complement of a null set is dense by `TauCeti.IsNullSet.dense_compl`.

## References

* J. W. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia
  (1965), §3, for sets of measure zero in a manifold.
-/

public section

open Set Topology Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On a manifold whose model space is finite-dimensional and nontrivial, a discrete set is
null. -/
theorem IsDiscrete.isNullSet [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {s : Set M}
    (hs : IsDiscrete s) : TauCeti.IsNullSet I s := by
  refine TauCeti.isNullSet_iff_forall_exists_nhds.2 fun x hx ↦ ?_
  obtain ⟨u, hu, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hs x hx
  refine ⟨u, hu.mem_nhds ?_, ?_⟩
  · exact (hus.symm.subset (mem_singleton x)).1
  · rw [inter_comm, hus]
    exact (countable_singleton x).isNullSet

namespace TauCeti.Manifold

/-- A property that holds, in a chart `e` of the `C¹` maximal atlas, at the preimage of almost
every point of the chart target, for an additive Haar measure on the model, holds almost everywhere
on the source of `e`. -/
theorem ae_of_ae_extend [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M)
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] {p : M → Prop}
    (h : ∀ᵐ y ∂μ, y ∈ (e.extend I).target → p ((e.extend I).symm y)) :
    ∀ᶠ q in ae I M, q ∈ e.source → p q := by
  have := (PartialEquiv.measure_image_setOf_not_inter_source_eq_zero_iff _ μ).2 h
  rw [e.extend_source] at this
  have := isNullSet_of_measure_extend_image_eq_zero inter_subset_right he μ this
  rw [ae_iff]
  convert this using 1
  ext
  simp [and_comm]

/-- A property that holds at the preimage of almost every point of the target of the preferred
chart at `x`, for an additive Haar measure on the model, holds almost everywhere on the source of
that chart. -/
theorem ae_imp_of_ae_extChartAt_symm [MeasurableSpace E] [BorelSpace E] [IsManifold I 1 M]
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] {x : M} {p : M → Prop}
    (h : ∀ᵐ y ∂μ, y ∈ (extChartAt I x).target → p ((extChartAt I x).symm y)) :
    ∀ᶠ q in ae I M, q ∈ (extChartAt I x).source → p q := by
  rw [extChartAt_source]
  exact ae_of_ae_extend (IsManifold.chart_mem_maximalAtlas x) μ h

/-- If, for an additive Haar measure on the model and an open set `Ω`, the reading
`u ∘ (extChartAt I x).symm` agrees with `G` almost everywhere on the chart image of `Ω`, then `u`
agrees with `G ∘ extChartAt I x` almost everywhere on the part of `Ω` in the chart source. -/
theorem ae_imp_eq_comp_extChartAt_of_ae_restrict [MeasurableSpace E] [BorelSpace E]
    [IsManifold I 1 M] (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    {x : M} {Ω : Set M} (hΩ : IsOpen Ω) {Y : Type*} {u : M → Y} {G : E → Y}
    (h : ∀ᵐ y ∂μ.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω),
      u ((extChartAt I x).symm y) = G y) :
    ∀ᶠ q in ae I M, q ∈ (extChartAt I x).source → q ∈ Ω → u q = G (extChartAt I x q) := by
  refine ae_imp_of_ae_extChartAt_symm (p := fun q ↦ q ∈ Ω → u q = G (extChartAt I x q)) μ ?_
  have hm : MeasurableSet ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) := by
    rw [← (extChartAt I x).image_source_inter_eq']
    exact hΩ.measurableSet_image_extChartAt_source_inter x
  filter_upwards [(MeasureTheory.ae_restrict_iff' hm).1 h] with y hy hyt hyΩ
  rw [(extChartAt I x).right_inv hyt]
  exact hy ⟨hyt, hyΩ⟩

/-- With a finite-dimensional model, two maps to a Hausdorff space that are continuous on an open
set `s` and agree almost everywhere on `s` agree on `s`. -/
theorem eqOn_of_ae_imp [MeasurableSpace E] [BorelSpace E] {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] {s : Set M} {f g : M → Y} (hs : IsOpen s) (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (h : ∀ᶠ q in ae I M, q ∈ s → f q = g q) : EqOn f g s :=
  EqOn.of_subset_closure (s := {q | q ∈ s → f q = g q} ∩ s) (fun _ hq ↦ hq.1 hq.2) hf hg
    inter_subset_right
    (by rw [inter_comm]; exact (dense_of_mem_ae h).open_subset_closure_inter hs)

end TauCeti.Manifold

namespace SymplecticGeometry

/-- On a manifold whose model space has finite dimension greater than one, the points that lie
neither on a discrete set `s` nor on the range of any of countably many differentiable curves
`f i : ℝ → M` form a dense set. -/
theorem dense_compl_union_iUnion_range [IsManifold I 1 M] (hE : 1 < Module.finrank ℝ E)
    {ι : Type*} [Countable ι] {s : Set M} (hs : IsDiscrete s) {f : ι → ℝ → M}
    (hf : ∀ i, MDifferentiable 𝓘(ℝ) I (f i)) :
    Dense (s ∪ ⋃ i, range (f i))ᶜ := by
  borelize E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (zero_lt_one.trans hE)
  refine TauCeti.IsNullSet.dense_compl (I := I) (hs.isNullSet.union (.iUnion fun i ↦ ?_))
  exact (hf i).isNullSet_range_of_finrank_lt_finrank (by simpa using hE)

/-- On a manifold whose model space has finite dimension greater than one, the points that lie
on none of countably many differentiable loops `g i : AddCircle p → M` form a dense set. -/
theorem dense_compl_iUnion_range_addCircle [IsManifold I 1 M] (hE : 1 < Module.finrank ℝ E)
    {p : ℝ} [Fact (0 < p)] {ι : Type*} [Countable ι] {g : ι → AddCircle p → M}
    (hg : ∀ i, MDifferentiable 𝓘(ℝ) I (g i)) :
    Dense (⋃ i, range (g i))ᶜ := by
  have hcoe : MDifferentiable 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) :=
    (AddCircle.contMDiff_coe p 1).mdifferentiable one_ne_zero
  simpa [(QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples p)).range_comp] using
    dense_compl_union_iUnion_range (s := ∅) hE (isDiscrete_iff_discreteTopology.2 inferInstance)
      (f := fun i ↦ g i ∘ (↑)) fun i ↦ (hg i).comp hcoe

end SymplecticGeometry

end

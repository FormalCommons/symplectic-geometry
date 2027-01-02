/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Submersion

/-!
# Strict sublevels near a regular point are locally connected

Let `f : M → ℝ` be a function on a boundaryless finite-dimensional manifold, `C¹` at a regular
point `x`. This file shows that `x` has arbitrarily small open neighbourhoods `W` in which the
strict sublevel `{y ∈ W | f y < f x}` is preconnected
(`TauCeti.IsRegularPoint.exists_isOpen_isPreconnected_inter_lt`). In Tau Ceti's submersion chart
`TauCeti.scalarSubmersionChartAt` at `x`, the function `f` is affine, so the strict sublevel in a
small coordinate ball is the intersection of the ball with an open half-space, a convex set.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Theorem 4.12 (the rank theorem).
-/

public section

open Set Topology
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] {f : M → ℝ} {x : M}

/-- A function `f` that is `C¹` at a regular point `x` of a boundaryless manifold has, inside
every neighbourhood of `x`, an open neighbourhood `W` of `x` on which the strict sublevel
`{y ∈ W | f y < f x}` is preconnected. -/
theorem IsRegularPoint.exists_isOpen_isPreconnected_inter_lt (hx : IsRegularPoint I 𝓘(ℝ) f x)
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ IsPreconnected (W ∩ {y | f y < f x}) := by
  set c := scalarSubmersionChartAt hf hx
  set D := fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x)
  have hxc : x ∈ c.source := mem_scalarSubmersionChartAt_source hf hx
  have h0 : c.extend I x = 0 := scalarSubmersionChartAt_extend_self hf hx
  have h0T : (0 : E) ∈ (c.extend I).target := by
    rw [← h0]
    exact (c.extend I).map_source (by rwa [c.extend_source])
  -- A coordinate ball around `0` in the target whose inverse image lies in `N`.
  have hnhds : (c.extend I).symm ⁻¹' N ∩ (c.extend I).target ∈ 𝓝 (0 : E) := by
    refine Filter.inter_mem ((c.continuousAt_extend_symm' h0T).preimage_mem_nhds ?_)
      (c.isOpen_extend_target.mem_nhds h0T)
    rwa [← h0, c.extend_left_inv hxc]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨c.source ∩ c.extend I ⁻¹' Metric.ball 0 r, c.isOpen_extend_preimage Metric.isOpen_ball,
    ⟨hxc, by rw [mem_preimage, h0]; exact Metric.mem_ball_self hr⟩, fun y hy ↦ ?_, ?_⟩
  · have := (hball hy.2).1
    rwa [mem_preimage, c.extend_left_inv hy.1] at this
  -- In the chart, the strict sublevel is a ball cut by an open half-space.
  have himage : c.source ∩ c.extend I ⁻¹' Metric.ball 0 r ∩ {y | f y < f x} =
      (c.extend I).symm '' (Metric.ball 0 r ∩ {v | D v < 0}) := by
    ext y
    constructor
    · rintro ⟨⟨hyc, hyb⟩, hlt⟩
      have hyT : c.extend I y ∈ (c.extend I).target :=
        (c.extend I).map_source (by rwa [c.extend_source])
      have hfy := apply_scalarSubmersionChartAt_extend_symm hf hx hyT
      rw [c.extend_left_inv hyc] at hfy
      refine ⟨c.extend I y, ⟨hyb, ?_⟩, c.extend_left_inv hyc⟩
      change f y < f x at hlt
      change D (c.extend I y) < 0
      linarith
    · rintro ⟨v, ⟨hvb, hvD⟩, rfl⟩
      have hvT := (hball hvb).2
      have hfv := apply_scalarSubmersionChartAt_extend_symm hf hx hvT
      refine ⟨⟨by simpa [c.extend_source] using (c.extend I).map_target hvT, ?_⟩, ?_⟩
      · rw [mem_preimage, (c.extend I).right_inv hvT]
        exact hvb
      · change D v < 0 at hvD
        change f ((c.extend I).symm v) < f x
        linarith
  rw [himage]
  exact ((convex_ball 0 r).inter (convex_halfSpace_lt D.toLinearMap.isLinear 0)).isPreconnected
    |>.image _ (c.continuousOn_extend_symm.mono fun v hv ↦ (hball hv.1).2)

end TauCeti

end

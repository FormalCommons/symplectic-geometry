/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Trajectory.Divisor

/-!
# The essential boundary of a divisor as a closure

For a divisor `D ⊆ M × S¹ × Δⁿ` that has a chart at each of its points and is closed, this file
shows that its essential boundary is the closure of the points of its boundary that lie over the
interior of the simplex `Δⁿ`.

The argument runs through the charts of `Trajectory/Divisor.lean`. A chart has no corner
coordinates exactly when its point lies over the interior of the simplex: over the interior, the
chart carries a neighbourhood of the point onto a neighbourhood of `0` inside the ambient set, which
has no room for a corner; without corners, the source of the chart lies in `M × S¹ × Δⁿ`. A chart
of the first kind at `p` gives, by recentring, charts of the first kind at the points of `D` near
`p`, so by the uniqueness of the kind the essential boundary is closed in `D`. Finally, at a point
with a chart of the second kind, moving off the corners along the diagonal of the corner
coordinates gives points of the essential boundary with charts without corners, which converge to
the point.

## Main results

* `SymplecticGeometry.Floer.DivisorChart.corners_eq_empty_iff`: a chart has no corner coordinates
  if and only if its point lies over the interior of the simplex.
* `SymplecticGeometry.Floer.DivisorChart.mem_essBoundary_iff_isSome`: whether a point lies in the
  essential boundary can be read off any chart at it.
* `SymplecticGeometry.Floer.DivisorChart.eventually_notMem_essBoundary`: the points of `D` near a
  point with a chart of the first kind are not in the essential boundary.
* `SymplecticGeometry.Floer.closure_essBoundary_inter_subset`: the essential boundary of a
  divisor with charts at all its points is closed in `D`.
* `SymplecticGeometry.Floer.isClosed_essBoundary`: the essential boundary of a closed divisor with
  charts at all its points is closed.
* `SymplecticGeometry.Floer.essBoundary_eq_closure`: it is the closure of the points of
  `divisorBoundary I D` over the interior of the simplex.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the divisors of the thickening data of Floer
  trajectories and the description of their essential boundary as a closure.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.Floer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
  {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}
  {p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)}

namespace DivisorChart

/-- At a point over the interior of the simplex, a chart has no corner coordinates. -/
theorem corners_eq_empty_of_mem_interior (c : DivisorChart I D p)
    (hp : (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n))) :
    c.model.corners = ∅ := by
  set U := c.chart.source ∩ (fun x : M × AddCircle (1 : ℝ) × (Fin n → ℝ) ↦ x.2.2) ⁻¹'
    interior (TauCeti.orderPolytope (Fin n))
  have hU : IsOpen U :=
    c.chart.open_source.inter (isOpen_interior.preimage (continuous_snd.comp continuous_snd))
  have h0 : c.chart '' U ∈ 𝓝 0 := by
    rw [← c.chart_apply]
    exact c.chart.image_mem_nhds c.mem_source (hU.mem_nhds ⟨c.mem_source, by simpa using hp⟩)
  have hsub : c.chart '' U ⊆ c.model.ambientSet := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    have hxr : x ∈ range (simplexIncl M n) := by
      rw [range_simplexIncl]
      exact ⟨mem_univ _, mem_univ _, interior_subset hx'⟩
    exact (c.image_source_inter_range.le (mem_image_of_mem _ ⟨hx, hxr⟩)).2
  exact DivisorModel.ambientSet_mem_nhds_zero_iff.1 (mem_of_superset h0 hsub)

/-- The source of a chart without corner coordinates lies in `M × S¹ × Δⁿ`. -/
theorem source_subset_range_of_corners_eq_empty (c : DivisorChart I D p)
    (h : c.model.corners = ∅) : c.chart.source ⊆ range (simplexIncl M n) := by
  intro x hx
  have hamb : c.chart x ∈ c.chart.target ∩ c.model.ambientSet :=
    ⟨c.chart.map_source hx, by simp [h]⟩
  rw [← c.image_source_inter_range] at hamb
  obtain ⟨y, ⟨hy, hyr⟩, hyx⟩ := hamb
  rwa [← c.chart.injOn hy hx hyx]

/-- A chart without corner coordinates is at a point over the interior of the simplex. -/
theorem mem_interior_of_corners_eq_empty (c : DivisorChart I D p) (h : c.model.corners = ∅) :
    (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n)) := by
  have hs : IsOpen ((fun y : Fin n → ℝ ↦ (p.1, p.2.1, y)) ⁻¹' c.chart.source) :=
    c.chart.open_source.preimage (by fun_prop)
  refine interior_maximal (fun y hy ↦ ?_) hs (by simpa using c.mem_source)
  obtain ⟨q, hq⟩ := c.source_subset_range_of_corners_eq_empty h hy
  simp only [simplexIncl_apply, Prod.mk.injEq] at hq
  exact hq.2.2 ▸ q.2.2.property

/-- A chart has no corner coordinates if and only if its point lies over the interior of the
simplex. -/
theorem corners_eq_empty_iff (c : DivisorChart I D p) :
    c.model.corners = ∅ ↔ (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n)) :=
  ⟨c.mem_interior_of_corners_eq_empty, c.corners_eq_empty_of_mem_interior⟩

/-- A point lies in the essential boundary if and only if a given chart at it has an `extra`
coordinate: all charts at a point are of the same kind. -/
theorem mem_essBoundary_iff_isSome (c : DivisorChart I D p) :
    p ∈ essBoundary I D ↔ c.model.extra.isSome :=
  mem_essBoundary_iff.trans
    ⟨fun ⟨c', hc'⟩ ↦ (c.isSome_extra_eq c').trans hc', fun h ↦ ⟨c, h⟩⟩

/-- Near a point with a chart of the first kind, the points of `D` are not in the essential
boundary: the chart recentred at each of them is of the first kind. -/
theorem eventually_notMem_essBoundary (c : DivisorChart I D p) (h : c.model.extra = none) :
    ∀ᶠ q in 𝓝[D] p, q ∉ essBoundary I D := by
  have hs : ∀ᶠ q in 𝓝 p, simplexIncl M n q ∈ c.chart.source :=
    (isEmbedding_simplexIncl M n).continuous.continuousAt.preimage_mem_nhds
      (c.chart.open_source.mem_nhds c.mem_source)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs, self_mem_nhdsWithin] with q hq hqD
  simp [(c.recenter hqD hq).mem_essBoundary_iff_isSome, h]

end DivisorChart

/-- The essential boundary of a divisor with a chart at each of its points is closed in `D`: a
point of `D` in its closure lies in it. -/
theorem closure_essBoundary_inter_subset (hD : IsDivisorModel I D) :
    closure (essBoundary I D) ∩ D ⊆ essBoundary I D := by
  rintro p ⟨hp, hpD⟩
  obtain ⟨c⟩ := isDivisorModel_iff.1 hD p hpD
  cases he : c.model.extra with
  | some e => exact c.mem_essBoundary_iff_isSome.2 (by simp [he])
  | none =>
    obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.1 hp).and_eventually
      (eventually_nhdsWithin_iff.1 (c.eventually_notMem_essBoundary he))).exists
    exact absurd hq (hq' (essBoundary_subset I D hq))

/-- The essential boundary of a closed divisor with a chart at each of its points is closed. -/
theorem isClosed_essBoundary (hD : IsDivisorModel I D) (hDc : IsClosed D) :
    IsClosed (essBoundary I D) :=
  closure_subset_iff_isClosed.1 fun _ hp ↦ closure_essBoundary_inter_subset hD
    ⟨hp, hDc.closure_subset (closure_mono (essBoundary_subset I D) hp)⟩

/-- The points of the boundary of `D` over the interior of the simplex lie in its essential
boundary: a chart there has no corner coordinates, so it has an `extra` coordinate. -/
theorem setOf_mem_divisorBoundary_mem_interior_subset_essBoundary :
    {p ∈ divisorBoundary I D | (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n))} ⊆
      essBoundary I D := by
  rintro p ⟨hpb, hp⟩
  obtain ⟨c, hc⟩ := mem_divisorBoundary_iff.1 hpb
  refine mem_essBoundary_iff.2 ⟨c, hc.resolve_right ?_⟩
  rw [c.corners_eq_empty_of_mem_interior hp]
  exact Finset.not_nonempty_empty

/-- The essential boundary of a closed divisor `D` with a chart at each of its points is the
closure of the points of the boundary of `D` that lie over the interior of the simplex. For
`n = 0` the simplex is a point, which is its own interior, and this is the closure of the whole
boundary of `D`. -/
theorem essBoundary_eq_closure (hD : IsDivisorModel I D) (hDc : IsClosed D) :
    essBoundary I D =
      closure {p ∈ divisorBoundary I D |
        (p.2.2 : Fin n → ℝ) ∈ interior (TauCeti.orderPolytope (Fin n))} := by
  refine Subset.antisymm ?_ (closure_minimal
    setOf_mem_divisorBoundary_mem_interior_subset_essBoundary (isClosed_essBoundary hD hDc))
  intro p hp
  obtain ⟨c, hc⟩ := mem_essBoundary_iff.1 hp
  -- The points `w t` with coordinate `t` at the corners and `0` elsewhere, `t > 0`, lie in the
  -- divisor set of `c`, and the recentred charts there have no corners but keep `extra`.
  set w : ℝ → Fin (Module.finrank ℝ E + 1 + n) → ℝ :=
    fun t i ↦ if i ∈ c.model.corners then t else 0
  have hw : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous w := continuous_pi fun i ↦ by
      by_cases hi : i ∈ c.model.corners <;> simp [w, hi, continuous_id', continuous_const]
    have h0 : w 0 = 0 := by ext i; simp [w]
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : (0 : Fin (Module.finrank ℝ E + 1 + n) → ℝ) ∈ c.chart.target :=
    c.chart_apply ▸ c.chart.map_source c.mem_source
  rw [(isEmbedding_simplexIncl M n).closure_eq_preimage_closure_image, mem_preimage,
    ← c.chart_symm_zero]
  refine mem_closure_of_tendsto ((c.chart.continuousAt_symm h0).tendsto.comp hw) ?_
  filter_upwards [hw.eventually (c.chart.open_target.mem_nhds h0), self_mem_nhdsWithin]
    with t ht htpos
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hc
  have hdiv : w t ∈ c.model.divisorSet := by
    refine DivisorModel.mem_divisorSet_iff.2
      ⟨DivisorModel.mem_ambientSet_iff.2 fun i hi ↦ by simp [w, hi, le_of_lt htpos],
      by simp [w, c.model.normal₁_notMem_corners], by simp [w, c.model.normal₂_notMem_corners],
      fun e' he' ↦ by simp [w, c.model.extra_notMem_corners e' he']⟩
  obtain ⟨x, ⟨hx, q, hqD, rfl⟩, hxq⟩ := c.image_source_inter_image.ge ⟨ht, hdiv⟩
  have hsymm : c.chart.symm (w t) = simplexIncl M n q := by rw [← hxq, c.chart.left_inv hx]
  rw [Function.comp_apply, hsymm]
  refine mem_image_of_mem _ ?_
  have hcorners : (c.recenter hqD hx).model.corners = ∅ := by
    simp only [DivisorChart.recenter_model, DivisorModel.recenter_corners, hxq]
    exact Finset.filter_eq_empty_iff.2 fun i hi ↦ by simp [w, hi, ne_of_gt htpos]
  have hextra : (c.recenter hqD hx).model.extra.isSome := by
    have he' : e ∉ c.model.corners := c.model.extra_notMem_corners e (by simp [he])
    simp only [DivisorChart.recenter_model, DivisorModel.recenter_extra, hxq, he]
    simp [w, he']
  exact ⟨mem_divisorBoundary_iff.2 ⟨c.recenter hqD hx, .inl hextra⟩,
    (c.recenter hqD hx).mem_interior_of_corners_eq_empty hcorners⟩

end SymplecticGeometry.Floer

end

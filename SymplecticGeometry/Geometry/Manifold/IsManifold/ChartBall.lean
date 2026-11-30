/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff

/-!
# Balls of an extended chart

For a point `x` of a manifold `M` modelled by `I : ModelWithCorners 𝕜 E H` and `r : ℝ`,
`SymplecticGeometry.chartBall I x r` is the open set of points `y` in the source of
`extChartAt I x` whose chart point lies in the ball of radius `r` about the chart point of `x`.
It is a neighbourhood of `x` for `0 < r` (`chartBall_mem_nhds`). When the part of this ball in
`range I` lies in the chart target, the chart carries it onto that part
(`extChartAt_image_chartBall`), and every neighbourhood of `x` contains such a chart ball
(`exists_chartBall_subset`). On a finite-dimensional Hausdorff manifold over `ℝ`, when the ball of
radius `2 * r > 0` about the chart point of `x` lies in the chart target, there is a `C^n` map of
`M` into the chart ball of radius `2 * r` that is the identity on the chart ball of radius `r`
(`exists_contMDiff_eqOn_id_chartBall`).

This is Tau Ceti's `OpenPartialHomeomorph.chartBall` for the extended chart, which is only a
partial equivalence onto a subset of `range I`; `extChartAt_image_chartBall` is the analogue of
Tau Ceti's `OpenPartialHomeomorph.image_chartBall`, with the ball cut down to `range I`.
In the chart, the map of `exists_contMDiff_eqOn_id_chartBall` sends `z` to `c + β z • (z - c)`,
where `c` is the chart point of `x` and `β` a smooth bump equal to `1` on the ball of radius `r`;
Tau Ceti's `TauCeti.Manifold.exists_contMDiff_eq_comp_extChartAt` extends it to `M`.

## Main definitions

* `SymplecticGeometry.chartBall`: the preimage, in the source of the extended chart at `x`, of a
  ball about the chart point of `x`, as an open set of `M`.

## Main results

* `SymplecticGeometry.chartBall_mono`: a chart ball grows with its radius.
* `SymplecticGeometry.extChartAt_image_chartBall`: the image of a chart ball under the chart.
* `SymplecticGeometry.exists_chartBall_subset`: every neighbourhood of `x` contains a chart ball
  about `x` of positive radius whose ball, within `range I`, lies in the chart target.
* `SymplecticGeometry.exists_contMDiff_eqOn_id_chartBall`: when the ball of radius `2 * r` about
  the chart point of `x` lies in the chart target, a `C^n` map of `M` into
  `chartBall I x (2 * r)` that is the identity on `chartBall I x r` and sends every point outside
  `chartBall I x (2 * r)` to `x`.
-/

public section

open Set Filter
open scoped Topology Manifold

namespace SymplecticGeometry

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M]
  [ChartedSpace H M]

/-- The points of the chart source at `x` whose chart point lies in the ball of radius `r`
around the chart point of `x`, as an open set of `M`. -/
def chartBall (x : M) (r : ℝ) : TopologicalSpace.Opens M :=
  ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r,
    isOpen_extChartAt_preimage' x Metric.isOpen_ball⟩

theorem coe_chartBall (x : M) (r : ℝ) :
    (chartBall I x r : Set M) =
      (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r :=
  (rfl)

@[simp]
theorem mem_chartBall_iff {x y : M} {r : ℝ} :
    y ∈ chartBall I x r ↔
      y ∈ (extChartAt I x).source ∧ extChartAt I x y ∈ Metric.ball (extChartAt I x x) r :=
  (Iff.rfl)

theorem chartBall_subset_source (x : M) (r : ℝ) :
    (chartBall I x r : Set M) ⊆ (extChartAt I x).source :=
  inter_subset_left

/-- The chart ball about `x` grows with its radius. -/
theorem chartBall_mono (x : M) {r r' : ℝ} (h : r ≤ r') :
    (chartBall I x r : Set M) ⊆ chartBall I x r' := by
  rw [coe_chartBall, coe_chartBall]
  exact inter_subset_inter_right _ (preimage_mono (Metric.ball_subset_ball h))

theorem mem_chartBall_self (x : M) {r : ℝ} (hr : 0 < r) : x ∈ chartBall I x r :=
  (mem_chartBall_iff I).2 ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩

theorem chartBall_mem_nhds (x : M) {r : ℝ} (hr : 0 < r) : (chartBall I x r : Set M) ∈ 𝓝 x :=
  (chartBall I x r).isOpen.mem_nhds (mem_chartBall_self I x hr)

/-- If the points of `range I` in the ball of radius `r` about the chart point of `x` lie in the
chart target, the chart carries `chartBall I x r` onto them. -/
theorem extChartAt_image_chartBall {x : M} {r : ℝ}
    (hr : Metric.ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target) :
    extChartAt I x '' chartBall I x r = Metric.ball (extChartAt I x x) r ∩ range I := by
  rw [coe_chartBall, (PartialEquiv.IsImage.of_preimage_eq rfl).image_eq]
  exact Subset.antisymm (fun z hz ↦ ⟨hz.2, extChartAt_target_subset_range x hz.1⟩)
    fun z hz ↦ ⟨hr hz, hz.1⟩

/-- Every neighbourhood `V` of `x` contains the chart ball about `x` of some positive radius `r`
such that the points of `range I` in the ball of radius `r` about the chart point of `x` lie in
the chart target. -/
theorem exists_chartBall_subset {x : M} {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ r > 0, Metric.ball (extChartAt I x x) r ∩ range I ⊆ (extChartAt I x).target ∧
      (chartBall I x r : Set M) ⊆ V := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.inter_mem
    (extChartAt_target_mem_nhdsWithin (I := I) x)
    (mem_nhdsWithin_of_mem_nhds (extChartAt_preimage_mem_nhds (I := I) hV)))
  refine ⟨r, hr, fun z hz ↦ (hsub hz).1, fun y hy ↦ ?_⟩
  have h := (hsub ⟨hy.2, extChartAt_target_subset_range x ((extChartAt I x).map_source hy.1)⟩).2
  rwa [mem_preimage, (extChartAt I x).left_inv hy.1] at h

section Retraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] {n : ℕ∞} [IsManifold I n M]

/-- If the ball of radius `2 * r`, `r > 0`, about the chart point of `x` lies in the target of
`extChartAt I x`, there is a `C^n` map `ρ : M → M` that is the identity on `chartBall I x r`,
sends every point outside `chartBall I x (2 * r)` to `x`, and maps `M` into
`chartBall I x (2 * r)`.

The chart target lies in `range I`, so the hypothesis can hold only when the chart point of `x`
lies in the interior of `range I`. -/
theorem exists_contMDiff_eqOn_id_chartBall {x : M} {r : ℝ} (hr : 0 < r)
    (h2r : Metric.ball (extChartAt I x x) (2 * r) ⊆ (extChartAt I x).target) :
    ∃ ρ : M → M, ContMDiff I I n ρ ∧ EqOn ρ id (chartBall I x r) ∧
      (∀ y ∉ chartBall I x (2 * r), ρ y = x) ∧ ∀ y, ρ y ∈ chartBall I x (2 * r) := by
  set e := extChartAt I x
  set c := e x
  let β : ContDiffBump c := ⟨r, 3 * r / 2, hr, by linarith⟩
  -- In the chart, `h` moves `z` towards `c` by the factor `β z`.
  set h : E → E := fun z ↦ c + β z • (z - c)
  have hh : ContDiff ℝ n h :=
    contDiff_const.add (β.contDiff.smul (contDiff_id.sub contDiff_const))
  have hfar (z : E) (hz : 3 * r / 2 ≤ dist z c) : h z = c := by
    simp [h, β.zero_of_le_dist hz]
  have hball (z : E) : h z ∈ Metric.ball c (2 * r) := by
    rcases lt_or_ge (dist z c) (2 * r) with hz | hz
    · exact (convex_ball c (2 * r)).add_smul_sub_mem (Metric.mem_ball_self (by linarith)) hz
        ⟨β.nonneg, β.le_one⟩
    · rw [hfar z (by linarith)]
      exact Metric.mem_ball_self (by linarith)
  have hsymm : e.symm c = x := extChartAt_to_inv x
  -- `h` takes values in the chart target, where the inverse chart is smooth.
  have hg : ContMDiff 𝓘(ℝ, E) I n (fun z ↦ e.symm (h z)) := fun z ↦
    ((contMDiffOn_extChartAt_symm x).contMDiffAt (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds (hball z)) h2r)).comp z hh.contMDiff.contMDiffAt
  have hgc (z : E) : e.symm (h z) ∈ chartBall I x (2 * r) := by
    refine (mem_chartBall_iff I).2 ⟨e.map_target (h2r (hball z)), ?_⟩
    rw [e.right_inv (h2r (hball z))]
    exact hball z
  obtain ⟨ρ, hρ, hρs, hρn⟩ := TauCeti.Manifold.exists_contMDiff_eq_comp_extChartAt x
    (r := 3 * r / 2) ((Metric.closedBall_subset_ball (by linarith)).trans h2r) hg
    (fun z hz ↦ by rw [hfar z hz.le, hsymm])
  have hsrc : (chartAt H x).source = e.source := (extChartAt_source I x).symm
  refine ⟨ρ, hρ, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨hys, hyb⟩ := (mem_chartBall_iff I).1 hy
    rw [hρs y (hsrc ▸ hys), id]
    simp only [h]
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hyb),
      one_smul, add_sub_cancel, e.left_inv hys]
  · by_cases hys : y ∈ (chartAt H x).source
    · rw [hρs y hys, hfar _ ?_, hsymm]
      have : ¬ dist (e y) c < 2 * r := fun h' ↦ hy ((mem_chartBall_iff I).2 ⟨hsrc ▸ hys, h'⟩)
      linarith
    · exact hρn y hys
  · by_cases hys : y ∈ (chartAt H x).source
    · rw [hρs y hys]
      exact hgc _
    · rw [hρn y hys]
      exact mem_chartBall_self I x (by linarith)

end Retraction

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
public import SymplecticGeometry.Geometry.Manifold.IsManifold.ChartBall
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Ball
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Cutoff

/-!
# The extended chart at a point, centred at that point

For a manifold `M` modelled on a boundaryless `I : ModelWithCorners 𝕜 E H` and a point `x : M`,
`SymplecticGeometry.centeredExtChartAt I x : OpenPartialHomeomorph M E` is the extended chart
of `M` at `x` followed by the translation of `E` that sends the coordinate of `x` to the origin,
built with Tau Ceti's `OpenPartialHomeomorph.extendTrans`. Its source is that of the chart at
`x` (`centeredExtChartAt_source`), that is, that of the extended chart at `x`
(`centeredExtChartAt_source_eq_extChartAt_source`), it sends `y` to
`extChartAt I x y - extChartAt I x x` (`centeredExtChartAt_apply`), its inverse and target are
given by `centeredExtChartAt_symm_apply`, `centeredExtChartAt_target` and
`mem_centeredExtChartAt_target_iff`, so that the inverse of the extended chart at `x` sends the
coordinate of `x` plus `v` to `y` exactly when the centred chart sends `y` to `v`
(`extChartAt_symm_add_eq_iff_centeredExtChartAt_eq`), it is smooth on its
source (`contMDiffOn_centeredExtChartAt`, a case of Tau Ceti's
`OpenPartialHomeomorph.contMDiffOn_extendTrans`) and so at each of its points
(`contMDiffAt_centeredExtChartAt'`, a case of Tau Ceti's
`OpenPartialHomeomorph.contMDiffAt_extendTrans`, and `mdifferentiableAt_centeredExtChartAt`),
on a manifold modelled on `E` itself it is a chart of the maximal atlas
(`centeredExtChartAt_mem_maximalAtlas`),
its derivative is
that of the extended chart (`mvfderiv_centeredExtChartAt`, from `TauCeti.mvfderiv_sub_const`), the
chart balls `chartBall I x r` are the points of its source that it sends into the ball of radius
`r` about the origin (`mem_chartBall_iff_norm_centeredExtChartAt_lt`), and, restricted to
its source, it vanishes at `x` only (`sourceRestrict_centeredExtChartAt_preimage_zero`, from
`OpenPartialHomeomorph.sourceRestrict_preimage_singleton`). Its inverse carries some ball about
the origin into any given neighbourhood of `x`
(`exists_ball_mapsTo_centeredExtChartAt_symm`, a case of
`OpenPartialHomeomorph.exists_ball_subset_target_mapsTo_symm`). When `E` is a finite-dimensional
real space, there is a smooth cut-off `χ` on `E`, equal to `1` near the origin, whose closed
support pulls back through the centred chart to a compact subset of any given neighbourhood of `x`
(`exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset`, a case of
`OpenPartialHomeomorph.exists_contDiff_isCompact_source_inter_preimage_tsupport_subset`).
On a Hausdorff manifold, finitely many distinct points get such cut-offs at once, with pairwise
disjoint compact pull-backs inside a given neighbourhood of all of them
(`exists_contDiff_pairwiseDisjoint_centeredExtChartAt_source_inter_preimage_tsupport`): the
points are first separated by pairwise disjoint neighbourhoods
(`Set.PairwiseDisjoint.exists_mem_filter`).

## Main definitions

* `SymplecticGeometry.centeredExtChartAt`: the extended chart of a manifold at a point,
  translated in the model space so that the point goes to the origin.
-/

public section

noncomputable section

open Set
open scoped Manifold Topology ContDiff

namespace SymplecticGeometry


variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] (x : M)

/-- The extended chart of `M` at `x`, translated in the model space so that `x` goes to the
origin: `y ↦ extChartAt I x y - extChartAt I x x` on the source of the chart at `x`
(`centeredExtChartAt_apply`). -/
def centeredExtChartAt : OpenPartialHomeomorph M E :=
  (chartAt H x).extendTrans I (Homeomorph.subRight (extChartAt I x x))

/-- The centred chart at `x` is the chart at `x`, read in the model space through `I` and
translated by the coordinate of `x`. -/
theorem centeredExtChartAt_def :
    centeredExtChartAt I x =
      (chartAt H x).extendTrans I (Homeomorph.subRight (extChartAt I x x)) :=
  (rfl)

/-- The source of the centred chart at `x` is that of the chart at `x`. -/
@[simp]
theorem centeredExtChartAt_source : (centeredExtChartAt I x).source = (chartAt H x).source := by
  simp [centeredExtChartAt_def]

/-- The source of the centred chart at `x` is that of the extended chart at `x`. -/
theorem centeredExtChartAt_source_eq_extChartAt_source :
    (centeredExtChartAt I x).source = (extChartAt I x).source := by
  simp

/-- The point `x` lies in the source of its centred chart. -/
theorem mem_centeredExtChartAt_source : x ∈ (centeredExtChartAt I x).source := by
  simp

/-- The centred chart at `x` sends `y` to the coordinate of `y` minus that of `x`. -/
@[simp]
theorem centeredExtChartAt_apply (y : M) :
    centeredExtChartAt I x y = extChartAt I x y - extChartAt I x x := by
  simp [centeredExtChartAt_def]

/-- The centred chart at `x` differs from the extended chart at `x` by a constant, so their
derivatives, read in the model space, agree at every point. -/
@[simp]
theorem mvfderiv_centeredExtChartAt (y : M) :
    mvfderiv I (centeredExtChartAt I x) y = mvfderiv I (extChartAt I x) y := by
  rw [show ⇑(centeredExtChartAt I x) = fun z ↦ extChartAt I x z - extChartAt I x x from
    funext (centeredExtChartAt_apply I x), TauCeti.mvfderiv_sub_const]

/-- A point `y` lies in the chart ball of radius `r` at `x` if and only if it lies in the source
of the centred chart at `x`, which sends it into the open ball of radius `r` about the origin. -/
theorem mem_chartBall_iff_norm_centeredExtChartAt_lt {y : M} {r : ℝ} :
    y ∈ chartBall I x r ↔
      y ∈ (centeredExtChartAt I x).source ∧ ‖centeredExtChartAt I x y‖ < r := by
  rw [mem_chartBall_iff, centeredExtChartAt_source_eq_extChartAt_source, centeredExtChartAt_apply,
    Metric.mem_ball, dist_eq_norm]

/-- The centred chart at `x` sends `x` to the origin. -/
theorem centeredExtChartAt_self : centeredExtChartAt I x x = 0 := by
  simp

/-- The inverse of the centred chart at `x` translates back by the coordinate of `x` and applies
the inverse of the extended chart at `x`. -/
@[simp]
theorem centeredExtChartAt_symm_apply (v : E) :
    (centeredExtChartAt I x).symm v = (extChartAt I x).symm (v + extChartAt I x x) := by
  simp [centeredExtChartAt_def]

/-- The target of the centred chart at `x` is that of the extended chart at `x`, translated by
minus the coordinate of `x`. -/
theorem centeredExtChartAt_target :
    (centeredExtChartAt I x).target = (· + extChartAt I x x) ⁻¹' (extChartAt I x).target := by
  ext v
  simp [centeredExtChartAt_def, I.range_eq_univ]

/-- A vector `w` lies in the target of the centred chart at `x` if and only if `w` plus the
coordinate of `x` lies in the target of the extended chart at `x`. -/
theorem mem_centeredExtChartAt_target_iff {w : E} :
    w ∈ (centeredExtChartAt I x).target ↔ w + extChartAt I x x ∈ (extChartAt I x).target := by
  rw [centeredExtChartAt_target, mem_preimage]

/-- For a point `y` of the source of the centred chart at `x`, and `v` such that the coordinate
of `x` plus `v` lies in the target of the extended chart at `x`, the inverse of the extended chart
sends that sum to `y` if and only if the centred chart sends `y` to `v`. -/
theorem extChartAt_symm_add_eq_iff_centeredExtChartAt_eq {y : M}
    (hy : y ∈ (centeredExtChartAt I x).source) {v : E}
    (hv : extChartAt I x x + v ∈ (extChartAt I x).target) :
    (extChartAt I x).symm (extChartAt I x x + v) = y ↔ centeredExtChartAt I x y = v := by
  rw [add_comm, ← centeredExtChartAt_symm_apply, eq_comm]
  exact (centeredExtChartAt I x).eq_symm_apply hy
    ((mem_centeredExtChartAt_target_iff I x).2 (by rwa [add_comm]))

/-- On its source, the centred chart at `x` vanishes at `x` only. -/
theorem sourceRestrict_centeredExtChartAt_preimage_zero :
    (centeredExtChartAt I x).sourceRestrict ⁻¹' {0} = {⟨x, mem_centeredExtChartAt_source I x⟩} := by
  rw [← centeredExtChartAt_self I x]
  exact (centeredExtChartAt I x).sourceRestrict_preimage_singleton _

/-- The centred chart at `x` is `C^n` on its source, on a `C^n` manifold. -/
theorem contMDiffOn_centeredExtChartAt {n : WithTop ℕ∞} [IsManifold I n M] :
    ContMDiffOn I 𝓘(𝕜, E) n (centeredExtChartAt I x) (centeredExtChartAt I x).source := by
  rw [centeredExtChartAt_def]
  exact (chartAt H x).contMDiffOn_extendTrans (IsManifold.chart_mem_maximalAtlas x)
    (contDiff_id.sub contDiff_const).contDiffOn

/-- On a `C^n` manifold modelled on the vector space `E` itself, the centred chart at a point is a
chart of the maximal `C^n` atlas. -/
theorem centeredExtChartAt_mem_maximalAtlas {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M'] (y : M') :
    centeredExtChartAt 𝓘(𝕜, E) y ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M' := by
  refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2
    ⟨contMDiffOn_centeredExtChartAt _ y, ?_⟩
  rw [centeredExtChartAt_def]
  exact (chartAt E y).contMDiffOn_extendTrans_symm (IsManifold.chart_mem_maximalAtlas y)
    ((contDiff_id.add (contDiff_const (c := extChartAt 𝓘(𝕜, E) y y))).contDiffOn.congr
      fun v _ ↦ by simp)

variable {I x} in
/-- The centred chart at `x` is `C^n` at each point of its source, on a `C^n` manifold: a case
of Tau Ceti's `OpenPartialHomeomorph.contMDiffAt_extendTrans`. -/
theorem contMDiffAt_centeredExtChartAt' {n : WithTop ℕ∞} [IsManifold I n M] {y : M}
    (hy : y ∈ (centeredExtChartAt I x).source) :
    ContMDiffAt I 𝓘(𝕜, E) n (centeredExtChartAt I x) y :=
  (chartAt H x).contMDiffAt_extendTrans (IsManifold.chart_mem_maximalAtlas x)
    (contDiff_id.sub contDiff_const).contDiffAt (by simpa using hy)

variable {I x} in
/-- The centred chart at `x` is differentiable at each point of its source, on a `C^1`
manifold. -/
theorem mdifferentiableAt_centeredExtChartAt [IsManifold I 1 M] {y : M}
    (hy : y ∈ (centeredExtChartAt I x).source) :
    MDifferentiableAt I 𝓘(𝕜, E) (centeredExtChartAt I x) y :=
  (contMDiffAt_centeredExtChartAt' hy).mdifferentiableAt one_ne_zero

/-- Near a point `x` of a manifold, the centred chart at `x` has a ball about `0` in its
target that its inverse carries into any given neighbourhood `T` of `x`. -/
theorem exists_ball_mapsTo_centeredExtChartAt_symm {T : Set M} (hT : T ∈ 𝓝 x) :
    ∃ ε > 0, Metric.ball (0 : E) ε ⊆ (centeredExtChartAt I x).target ∧
      MapsTo (centeredExtChartAt I x).symm (Metric.ball 0 ε) T := by
  simpa only [centeredExtChartAt_self] using
    (centeredExtChartAt I x).exists_ball_subset_target_mapsTo_symm
      (mem_centeredExtChartAt_source I x) hT

/-- **A cut-off in the centred chart.** On a manifold modelled on a finite-dimensional real space
through a boundaryless `I`, for every neighbourhood `U` of `x` there is a smooth `χ : E → ℝ` with
values in `[0, 1]`, equal to `1` near `0` and with compact support, such that the set of points of
the source of the centred chart at `x` that it sends into `tsupport χ` is compact and lies in
`U`. -/
theorem exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ w, 0 ≤ χ w ∧ χ w ≤ 1) ∧ χ =ᶠ[𝓝 0] 1 ∧
      HasCompactSupport χ ∧
      IsCompact ((centeredExtChartAt I x).source ∩ centeredExtChartAt I x ⁻¹' tsupport χ) ∧
      (centeredExtChartAt I x).source ∩ centeredExtChartAt I x ⁻¹' tsupport χ ⊆ U := by
  simpa only [centeredExtChartAt_self] using
    (centeredExtChartAt I x).exists_contDiff_isCompact_source_inter_preimage_tsupport_subset
      (mem_centeredExtChartAt_source I x) hU

/-- **Cut-offs at finitely many distinct points.** On a Hausdorff manifold modelled on a
finite-dimensional real space through a boundaryless `I`, let the points `p i`, `i ∈ s`, be
distinct and let `V` be a neighbourhood of each of them. Then there are smooth `χ i : E → ℝ`,
`i ∈ s`, with values in `[0, 1]`, equal to `1` near `0` and with compact support, such that the
sets `Lᵢ` of points of the source of the centred chart at `p i` that it sends into
`tsupport (χ i)` are compact, closed, contained in `V` and pairwise disjoint. -/
theorem exists_contDiff_pairwiseDisjoint_centeredExtChartAt_source_inter_preimage_tsupport
    {κ E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] {s : Finset κ} {p : κ → M}
    (hp : Set.InjOn p s) {V : Set M} (hV : ∀ i ∈ s, V ∈ 𝓝 (p i)) :
    ∃ χ : κ → E → ℝ, (∀ i ∈ s, ContDiff ℝ ∞ (χ i) ∧ (∀ w, 0 ≤ χ i w ∧ χ i w ≤ 1) ∧
        χ i =ᶠ[𝓝 0] 1 ∧ HasCompactSupport (χ i) ∧
        IsCompact ((centeredExtChartAt I (p i)).source ∩
          centeredExtChartAt I (p i) ⁻¹' tsupport (χ i)) ∧
        IsClosed ((centeredExtChartAt I (p i)).source ∩
          centeredExtChartAt I (p i) ⁻¹' tsupport (χ i)) ∧
        (centeredExtChartAt I (p i)).source ∩
          centeredExtChartAt I (p i) ⁻¹' tsupport (χ i) ⊆ V) ∧
      (s : Set κ).PairwiseDisjoint fun i ↦ (centeredExtChartAt I (p i)).source ∩
        centeredExtChartAt I (p i) ⁻¹' tsupport (χ i) := by
  -- Separate the distinct points `p i` by pairwise disjoint neighbourhoods `U i`.
  obtain ⟨U, hU, hUd⟩ := Set.PairwiseDisjoint.exists_mem_filter (l := fun i ↦ 𝓝 (p i))
    (fun i hi j hj hij ↦ disjoint_nhds_nhds.2 (hp.ne hi hj hij)) s.finite_toSet
  -- Take at each `p i` a cut-off whose set `Lᵢ` is compact and lies in `U i ∩ V`.
  choose! χ hχ using fun i (hi : i ∈ s) ↦
    exists_contDiff_isCompact_centeredExtChartAt_source_inter_preimage_tsupport_subset
      I (p i) (Filter.inter_mem (hU i) (hV i hi))
  refine ⟨χ, fun i hi ↦ ?_, hUd.mono_on fun i hi ↦ (hχ i hi).2.2.2.2.2.trans inter_subset_left⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hχ i hi
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₅.isClosed, h₆.trans inter_subset_right⟩

end SymplecticGeometry

end

end

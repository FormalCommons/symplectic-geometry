/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.LevelSet
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict

/-!
# Tangent cones of sets read in a chart

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/TangentCone/Basic.lean`.

On a manifold without boundary, `TauCeti.mtangentConeAt I s y` is the tangent cone of the preimage
of `s` under the inverse extended chart at `y`, with no intersection with the range of the model
(`TauCeti.mtangentConeAt_eq_tangentConeAt_preimage`).

If a map `g` between manifolds, the source without boundary, sends a neighbourhood of `u` into a
set `S`, then the range of its derivative at `u` lies in the span of the tangent cone
`TauCeti.mtangentConeAt` of `S` at `g u`
(`TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`). Tau Ceti's
`HasMFDerivAt.range_le_span_mtangentConeAt_range` is the case `S = range g`; the proof follows it,
through `HasMFDerivWithinAt.mapsTo_mtangentConeAt` on the preimage of `S`. No differentiability
is assumed: where `g` is not differentiable its derivative is `0`.

If a chart `q` of the maximal atlas maps a set `U` onto a closed subspace `L` near a point `z`
of its target (for `w` near `z`, `q.symm w ∈ U` exactly when `w ∈ L`), and `z ∈ L`, then the
restriction of `q` to the preimage of a small open set around `z` is a slice chart for `U`
(`TauCeti.isSliceChart_restr_inter_preimage`, for any open set on which `q` reads `U` so), and
Tau Ceti's `TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap` gives the tangent space of `U` at
`q.symm z`: the preimage of `L` under the differential of `q`
(`TauCeti.span_mtangentConeAt_eq_comap_of_eventually_iff`).

If a map `u` on the model space has a surjective strict derivative `u'` at the point of `z` in the
extended chart at `z`, with closed complemented kernel, and near that point its level set through
it is a set `S` read in the chart, then the tangent cone of `S` at `z` is the kernel of `u'`
(`TauCeti.mtangentConeAt_eq_ker_of_eventuallyEq`), and hence so is its span
(`TauCeti.span_mtangentConeAt_eq_ker_of_eventuallyEq`). This is Tau Ceti's
`HasStrictFDerivAt.tangentConeAt_preimage_singleton`, carried to the manifold through the
definition of `TauCeti.mtangentConeAt`.

If a chart `e` of the maximal `C^n` atlas, `n ≠ 0`, flattens `S` onto a closed subspace `L`, its
differential at a point `y ∈ S` of its source induces a linear equivalence `[v] ↦ [de_y v]` from
the normal space of `S` at `y`, the quotient of the tangent space by the span of the tangent cone,
onto `E ⧸ L` (`TauCeti.IsSliceChart.mfderivQuotientEquiv`). It is Tau Ceti's
`IsLocalDiffeomorphAt.mfderivQuotientEquiv` for the chart, a local diffeomorphism by
`OpenPartialHomeomorph.isLocalDiffeomorphAt_of_mem_maximalAtlas`, with the tangent space of `S`
given by `TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`.

## Main results

* `TauCeti.mtangentConeAt_eq_tangentConeAt_preimage`: without boundary, the tangent cone is that
  of the chart preimage.
* `TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`: a map that sends a
  neighbourhood of `u` into `S` has its derivative at `u` in the tangent space of `S`.
* `TauCeti.span_mtangentConeAt_eq_comap_of_eventually_iff`: the tangent space of a set that a
  chart flattens onto `L` near a point.
* `TauCeti.mtangentConeAt_eq_ker_of_eventuallyEq`: the tangent cone of a set that a submersion
  cuts out near a point, read in the extended chart there, is the kernel of its derivative.
* `TauCeti.span_mtangentConeAt_eq_ker_of_eventuallyEq`: the same for the tangent space.
* `TauCeti.IsSliceChart.mfderivQuotientEquiv`: the normal space of a flattened set read in the
  slice chart, with its values on classes (`TauCeti.IsSliceChart.mfderivQuotientEquiv_mk`,
  `TauCeti.IsSliceChart.mfderivQuotientEquiv_symm_mk`).
* `TauCeti.IsSliceChart.mkQ_mfderiv_comp_inverse_mfderiv_apply`: the same reading, through a
  change of charts from any chart of the maximal atlas into the slice chart.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E H M E' H' M' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
  [ChartedSpace H' M']

/-- On a manifold without boundary, the tangent cone of `s` at `y` is the tangent cone, at the
point of `y` in the extended chart at `y`, of the preimage of `s` under the inverse of that
chart. -/
theorem mtangentConeAt_eq_tangentConeAt_preimage (s : Set M) (y : M) :
    mtangentConeAt I s y = tangentConeAt 𝕜 ((extChartAt I y).symm ⁻¹' s) (extChartAt I y y) := by
  rw [mtangentConeAt_def, I.range_eq_univ, inter_univ]

/-- **The derivative of a map into a set is tangent to the set.** On a manifold without boundary,
if `g` sends a neighbourhood of `u` into `S`, then the range of the derivative of `g` at `u` lies
in the span of the tangent cone of `S` at `g u`. -/
theorem range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds {g : M → M'} {S : Set M'}
    {u : M} (hS : g ⁻¹' S ∈ 𝓝 u) :
    LinearMap.range ((mfderiv I I' g u).toLinearMap : E →ₗ[𝕜] E') ≤
      Submodule.span 𝕜 (mtangentConeAt I' S (g u)) := by
  by_cases hd : MDifferentiableAt I I' g u
  · rintro _ ⟨v, rfl⟩
    -- Every vector is tangent to the neighbourhood `g ⁻¹' S`, since `M` has no boundary.
    have hv : v ∈ mtangentConeAt I (g ⁻¹' S) u := by
      rw [mtangentConeAt_eq_univ_of_mem_nhds hS]
      exact mem_univ v
    exact Submodule.subset_span (R := 𝕜) (M := E') (mtangentConeAt_mono (image_preimage_subset g S)
      _ (hd.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    rintro _ ⟨v, rfl⟩
    exact zero_mem _

section Slice

variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω} [IsManifold 𝓘(𝕜, E) n M]

/-- **A chart restricted to where it flattens a set.** Let `q` be an open partial homeomorphism
from `X` to `Y`, `V` an open set of `Y` and `L ⊆ Y` such that a point `w` of `V` in the target of
`q` has `q.symm w ∈ U` exactly when `w ∈ L`. Then `q`, restricted to the points of its source that
it sends into `V`, is a slice chart for `U` with slice `L`. -/
theorem isSliceChart_restr_inter_preimage {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {q : OpenPartialHomeomorph X Y} {U : Set X} {L V : Set Y}
    (hV : IsOpen V) (hVU : ∀ w ∈ q.target ∩ V, (q.symm w ∈ U ↔ w ∈ L)) :
    IsSliceChart (q.restr (q.source ∩ q ⁻¹' V)) L U := by
  refine isSliceChart_iff.2 fun y hy ↦ ?_
  rw [q.mem_restr_inter_preimage_source hV] at hy
  rw [OpenPartialHomeomorph.restr_apply, ← hVU _ ⟨q.map_source hy.1, hy.2⟩, q.left_inv hy.1]

/-- An open partial homeomorphism `q` that reads `U` as the range of a continuous linear map `P`
on the open ball of radius `ρ` (a point `w` of that ball has `q.symm w ∈ U` exactly when
`w ∈ range P`) is a slice chart for `U` with slice `range P`, once restricted to the points of
its source that it sends into that ball. -/
theorem isSliceChart_restr_ball_range {X : Type*} [TopologicalSpace X]
    {q : OpenPartialHomeomorph X E} {U : Set X} {P : E →L[𝕜] E} {ρ : ℝ}
    (hU : ∀ w ∈ Metric.ball (0 : E) ρ, (q.symm w ∈ U ↔ w ∈ range P)) :
    IsSliceChart (q.restr (q.source ∩ q ⁻¹' Metric.ball 0 ρ))
      (LinearMap.range (P : E →ₗ[𝕜] E) : Set E) U :=
  isSliceChart_restr_inter_preimage Metric.isOpen_ball fun w hw ↦ (hU w hw.2).trans (by simp)

/-- **The tangent space of a set flattened near a point.** Let `q` be a chart of the maximal `C^n`
atlas, `n ≠ 0`, `L` a closed subspace, and `z ∈ L` a point of the target of `q` such that, for `w`
near `z`, `q.symm w ∈ U` if and only if `w ∈ L`. Then the span of the tangent cone of `U` at
`q.symm z` is the preimage of `L` under the differential of `q` at `q.symm z`. -/
theorem span_mtangentConeAt_eq_comap_of_eventually_iff (hn : n ≠ 0)
    {q : OpenPartialHomeomorph M E} (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) {U : Set M}
    {L : Submodule 𝕜 E} (hL : IsClosed (L : Set E)) {z : E} (hzt : z ∈ q.target)
    (hUL : ∀ᶠ w in 𝓝 z, (q.symm w ∈ U ↔ w ∈ L)) (hzL : z ∈ L) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) U (q.symm z)) =
      L.comap (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q (q.symm z)).toLinearMap := by
  obtain ⟨V, hVU, hV, hzV⟩ := _root_.eventually_nhds_iff.1 hUL
  have hopen : IsOpen (q.source ∩ q ⁻¹' V) := q.isOpen_inter_preimage hV
  have hslice : IsSliceChart (q.restr (q.source ∩ q ⁻¹' V)) (L : Set E) U :=
    isSliceChart_restr_inter_preimage hV fun w hw ↦ hVU w hw.2
  have hy : q.symm z ∈ (q.restr (q.source ∩ q ⁻¹' V)).source :=
    (q.mem_restr_inter_preimage_source hV).2 ⟨q.map_target hzt, by rwa [q.right_inv hzt]⟩
  have h := hslice.span_mtangentConeAt_eq_comap hn
    (restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E)) hq hopen) hL hy ((hVU z hzV).2 hzL)
  rwa [OpenPartialHomeomorph.restr_apply] at h

/-- **The tangent cone of a set cut out by a submersion.** Let `u` be a map from the model space
`E` to a Banach space `F` with a surjective strict derivative `u'` at the point of `z` in the
extended chart at `z`, and with closed complemented kernel. If near that point the level set of
`u` through it is the set of points that the chart reads in `S`, then the tangent cone of `S` at
`z` is the kernel of `u'`. -/
theorem mtangentConeAt_eq_ker_of_eventuallyEq [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E → F} {u' : E →L[𝕜] F}
    {z : M} {S : Set M} (hu : HasStrictFDerivAt u u' (extChartAt 𝓘(𝕜, E) z z))
    (hu' : Function.Surjective u') (hker : u'.ker.ClosedComplemented)
    (hS : u ⁻¹' {u (extChartAt 𝓘(𝕜, E) z z)} =ᶠ[𝓝 (extChartAt 𝓘(𝕜, E) z z)]
      (extChartAt 𝓘(𝕜, E) z).symm ⁻¹' S) :
    mtangentConeAt 𝓘(𝕜, E) S z = (u'.ker : Set E) := by
  rw [mtangentConeAt_eq_tangentConeAt_preimage,
    ← tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 hS),
    hu.tangentConeAt_preimage_singleton (LinearMap.range_eq_top.2 hu') hker]

/-- **The tangent space of a set cut out by a submersion.** Under the hypotheses of
`TauCeti.mtangentConeAt_eq_ker_of_eventuallyEq`, the span of the tangent cone of `S` at `z` is
the kernel of `u'`. -/
theorem span_mtangentConeAt_eq_ker_of_eventuallyEq [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {u : E → F} {u' : E →L[𝕜] F}
    {z : M} {S : Set M} (hu : HasStrictFDerivAt u u' (extChartAt 𝓘(𝕜, E) z z))
    (hu' : Function.Surjective u') (hker : u'.ker.ClosedComplemented)
    (hS : u ⁻¹' {u (extChartAt 𝓘(𝕜, E) z z)} =ᶠ[𝓝 (extChartAt 𝓘(𝕜, E) z z)]
      (extChartAt 𝓘(𝕜, E) z).symm ⁻¹' S) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) S z) = u'.ker := by
  rw [mtangentConeAt_eq_ker_of_eventuallyEq hu hu' hker hS, Submodule.span_eq]

/-- **The normal space of a set read in a slice chart.** If a chart `e` of the maximal `C^n` atlas,
`n ≠ 0`, flattens `S` onto a closed subspace `L` and `y ∈ S` lies in its source, the differential
of `e` at `y` induces a linear equivalence, `[v] ↦ [de_y v]`, from the quotient of the tangent
space at `y` by the span of the tangent cone of `S` at `y` onto `E ⧸ L`. -/
noncomputable def IsSliceChart.mfderivQuotientEquiv {e : OpenPartialHomeomorph M E}
    {L : Submodule 𝕜 E} {S : Set M} (hslice : IsSliceChart e (L : Set E) S) (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hL : IsClosed (L : Set E)) {y : M}
    (hye : y ∈ e.source) (hy : y ∈ S) :
    (TangentSpace 𝓘(𝕜, E) y ⧸ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) S y)) ≃ₗ[𝕜] E ⧸ L :=
  (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).mfderivQuotientEquiv
    (D := fun x ↦ (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) S x) : Submodule 𝕜 E))
    (D' := fun _ ↦ L) hn (hslice.span_mtangentConeAt_eq_comap hn he hL hye hy)

/-- The equivalence `IsSliceChart.mfderivQuotientEquiv` sends the class of `v` to the class of
`de_y v`. -/
@[simp]
theorem IsSliceChart.mfderivQuotientEquiv_mk {e : OpenPartialHomeomorph M E}
    {L : Submodule 𝕜 E} {S : Set M} (hslice : IsSliceChart e (L : Set E) S) (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hL : IsClosed (L : Set E)) {y : M}
    (hye : y ∈ e.source) (hy : y ∈ S) (v : TangentSpace 𝓘(𝕜, E) y) :
    hslice.mfderivQuotientEquiv hn he hL hye hy (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y v) := by
  rw [IsSliceChart.mfderivQuotientEquiv]
  -- Tau Ceti's lemma states the target as a quotient of `TangentSpace 𝓘(𝕜, E) (e y)`, this goal
  -- as one of `E`; the two are the same type by definition, so `rw` fails where `exact` succeeds.
  exact (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).mfderivQuotientEquiv_mk hn _ v

/-- The inverse of `IsSliceChart.mfderivQuotientEquiv` sends the class of `v` to the class of
the image of `v` under the inverse of `de_y`. -/
theorem IsSliceChart.mfderivQuotientEquiv_symm_mk {e : OpenPartialHomeomorph M E}
    {L : Submodule 𝕜 E} {S : Set M} (hslice : IsSliceChart e (L : Set E) S) (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hL : IsClosed (L : Set E)) {y : M}
    (hye : y ∈ e.source) (hy : y ∈ S) (v : E) :
    (hslice.mfderivQuotientEquiv hn he hL hye hy).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (M := TangentSpace 𝓘(𝕜, E) y)
        ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse v) := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [IsSliceChart.mfderivQuotientEquiv_mk]
  exact congrArg _ (((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).isInvertible_mfderiv
    hn).self_apply_inverse v).symm

/-- **A normal vector read through a change of chart into a slice chart.** Let `e'` be a chart of
the maximal `C^n` atlas, `n ≠ 0`, that flattens `S` onto a closed subspace `L`, and `e` any chart
of that atlas, with `y ∈ S` in both sources. The vector `de_y v` of `E`, carried by the change of
charts `de'_y ∘ (de_y)⁻¹` and projected to `E ⧸ L`, is the class of `v` in the normal space of `S`
at `y`, read in `e'` by `IsSliceChart.mfderivQuotientEquiv`. -/
theorem IsSliceChart.mkQ_mfderiv_comp_inverse_mfderiv_apply {e e' : OpenPartialHomeomorph M E}
    {L : Submodule 𝕜 E} {S : Set M} (hslice : IsSliceChart e' (L : Set E) S) (hn : n ≠ 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hL : IsClosed (L : Set E)) {y : M}
    (hye : y ∈ e.source) (hye' : y ∈ e'.source) (hy : y ∈ S) (v : TangentSpace 𝓘(𝕜, E) y) :
    L.mkQ ((mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e' y ∘L (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y).inverse)
        (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) e y v)) =
      hslice.mfderivQuotientEquiv hn he' hL hye' hy (Submodule.Quotient.mk v) := by
  rw [IsSliceChart.mfderivQuotientEquiv_mk, ContinuousLinearMap.comp_apply,
    ((e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hye).isInvertible_mfderiv
      hn).inverse_apply_self]
  -- `Submodule.mkQ_apply` is stated on `E`, the value here on `TangentSpace 𝓘(𝕜, E) (e' y)`, the
  -- same type by definition, so `rw` fails where `exact` succeeds.
  exact L.mkQ_apply _

end Slice

end TauCeti

end

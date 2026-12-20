/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# Tangent cones of sets read in a chart

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/TangentCone/Basic.lean`.

If a map `g` between manifolds, the source without boundary, sends a neighbourhood of `u` into a
set `S`, then the range of its derivative at `u` lies in the span of the tangent cone
`TauCeti.mtangentConeAt` of `S` at `g u`
(`TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`). Tau Ceti's
`HasMFDerivAt.range_le_span_mtangentConeAt_range` is the case `S = range g`; the proof follows it,
through `HasMFDerivWithinAt.mapsTo_mtangentConeAt` on the preimage of `S`. No differentiability
is assumed: where `g` is not differentiable its derivative is `0`.

If a chart `q` of the maximal atlas maps a set `U` onto a closed subspace `L` near a point `z`
of its target (for `w` near `z`, `q.symm w ∈ U` exactly when `w ∈ L`), and `z ∈ L`, then the
restriction of `q` to the preimage of a small open set around `z` is a slice chart for `U`, and
Tau Ceti's `TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap` gives the tangent space of `U` at
`q.symm z`: the preimage of `L` under the differential of `q`
(`TauCeti.span_mtangentConeAt_eq_comap_of_eventually_iff`).

## Main results

* `TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`: a map that sends a
  neighbourhood of `u` into `S` has its derivative at `u` in the tangent space of `S`.
* `TauCeti.span_mtangentConeAt_eq_comap_of_eventually_iff`: the tangent space of a set that a
  chart flattens onto `L` near a point.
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
  have hslice : IsSliceChart (q.restr (q.source ∩ q ⁻¹' V)) (L : Set E) U := by
    refine isSliceChart_iff.2 fun y hy ↦ ?_
    rw [q.restr_source' _ hopen] at hy
    rw [OpenPartialHomeomorph.restr_apply, SetLike.mem_coe, ← hVU _ hy.2.2, q.left_inv hy.1]
  have hy : q.symm z ∈ (q.restr (q.source ∩ q ⁻¹' V)).source := by
    rw [q.restr_source' _ hopen]
    refine ⟨q.map_target hzt, q.map_target hzt, ?_⟩
    rwa [mem_preimage, q.right_inv hzt]
  have h := hslice.span_mtangentConeAt_eq_comap hn
    (restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E)) hq hopen) hL hy ((hVU z hzV).2 hzL)
  rwa [OpenPartialHomeomorph.restr_apply] at h

end Slice

end TauCeti

end

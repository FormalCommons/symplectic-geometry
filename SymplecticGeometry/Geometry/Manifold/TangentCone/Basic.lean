/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic

/-!
# Derivatives of maps that send a neighbourhood into a set

A complement to Tau Ceti's `TauCeti/Geometry/Manifold/TangentCone/Basic.lean`. If a map `g`
between manifolds, the source without boundary, sends a neighbourhood of `u` into a set `S`, then
the range of its derivative at `u` lies in the span of the tangent cone
`TauCeti.mtangentConeAt` of `S` at `g u`
(`TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`). Tau Ceti's
`HasMFDerivAt.range_le_span_mtangentConeAt_range` is the case `S = range g`; the proof follows it,
through `HasMFDerivWithinAt.mapsTo_mtangentConeAt` on the preimage of `S`. No differentiability
is assumed: where `g` is not differentiable its derivative is `0`.

## Main results

* `TauCeti.range_mfderiv_le_span_mtangentConeAt_of_preimage_mem_nhds`: a map that sends a
  neighbourhood of `u` into `S` has its derivative at `u` in the tangent space of `S`.
-/

public section

open Filter Set
open scoped Manifold Topology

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

end TauCeti

end

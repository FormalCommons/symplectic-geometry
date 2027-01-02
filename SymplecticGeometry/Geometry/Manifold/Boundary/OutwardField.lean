/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# Pulling back outward-pointing fields

For manifolds `W` and `W'` modelled on the half-space `𝓡∂ (n + 1)`, a local diffeomorphism
`f : W' → W` pulls an outward-pointing vector field `Y` on `W` back to the outward-pointing field
`x ↦ (df_x)⁻¹ (Y (f x))` on `W'`.

## Main results

* `TauCeti.IsOutwardPointingField.mpullback`: the pull-back of an outward field along a local
  diffeomorphism is an outward field.

## Implementation notes

The pull-back is smooth by `IsLocalDiffeomorph.contMDiff_mpullback`. At a boundary point `x`,
`f x` is a boundary point (`IsLocalDiffeomorphAt.isBoundaryPoint_iff`), `df_x` sends the
pulled-back vector to `Y (f x)` (`IsLocalDiffeomorphAt.mfderiv_mpullback_apply`), and a local
diffeomorphism sends outward vectors exactly to outward vectors
(`IsLocalDiffeomorphAt.isOutwardPointing_mfderiv_iff`).
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.IsOutwardPointingField

variable {n : ℕ} {W W' : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [TopologicalSpace W']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W'] [IsManifold (𝓡∂ (n + 1)) ∞ W']

/-- **Pulling back an outward field.** Along a local diffeomorphism `f : W' → W` of manifolds
with boundary, the pull-back `x ↦ (df_x)⁻¹ (Y (f x))` of an outward-pointing field `Y` on `W` is
an outward-pointing field on `W'`. -/
theorem mpullback {Y : (x : W) → TangentSpace (𝓡∂ (n + 1)) x} (hY : IsOutwardPointingField Y)
    {f : W' → W} (hf : IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) :
    IsOutwardPointingField (VectorField.mpullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f Y) := by
  refine .intro (hf.contMDiff_mpullback hY.contMDiff (by simp)) fun x hx ↦ ?_
  rw [← (hf x).isOutwardPointing_mfderiv_iff (by simp), (hf x).mfderiv_mpullback_apply (by simp)]
  exact hY.isOutwardPointing (((hf x).isBoundaryPoint_iff (by simp)).1 hx)

end TauCeti.IsOutwardPointingField

end

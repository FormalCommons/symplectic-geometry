/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph

/-!
# The restriction of a diffeomorphism to the boundary, as a homeomorphism

Tau Ceti restricts a `C^k` diffeomorphism `Φ : M ≃ M'` of manifolds modelled on the half-space
`𝓡∂ (n + 1)` to a diffeomorphism of the boundaries (`Diffeomorph.restrictBoundary`). The library
restricts any homeomorphism between spaces charted with corners, on finite-dimensional spaces of
the same dimension, to a homeomorphism of the boundaries
(`Homeomorph.restrictModelWithCornersBoundary`). This file shows that the two agree: the
homeomorphism underlying `Φ.restrictBoundary` is the restriction of the homeomorphism underlying
`Φ`. The statement and its proof follow `Homeomorph.restrictModelWithCornersInterior_self`, which
does the same for Tau Ceti's `Homeomorph.restrictInterior`.

## Main results

* `Diffeomorph.toHomeomorph_restrictBoundary`: the homeomorphism underlying the restriction of a
  diffeomorphism to the boundary is `Homeomorph.restrictModelWithCornersBoundary`.
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {n : ℕ} {k : ℕ∞ω} {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']

/-- The homeomorphism underlying Tau Ceti's restriction `∂M ≃ ∂M'` of a diffeomorphism
`Φ : M ≃ M'` of manifolds modelled on the half-space is the restriction to the boundaries of the
homeomorphism underlying `Φ`. -/
theorem toHomeomorph_restrictBoundary (Φ : M ≃ₘ^k⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M') :
    Φ.restrictBoundary.toHomeomorph =
      Φ.toHomeomorph.restrictModelWithCornersBoundary (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) rfl := by
  ext x
  simp

end Diffeomorph

end

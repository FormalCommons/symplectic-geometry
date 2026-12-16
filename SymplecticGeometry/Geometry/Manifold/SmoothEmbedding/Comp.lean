/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Smooth embeddings precomposed with a scaling

A smooth embedding of a vector space precomposed with a scaling `x ↦ a • x`, `a ≠ 0`, is again a
smooth embedding: the scaling is the continuous linear equivalence
`ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)`, and Tau Ceti's
`TauCeti.isSmoothEmbedding_comp_continuousLinearEquiv` applies. Composites of two smooth
embeddings are Tau Ceti's `Manifold.IsSmoothEmbedding.comp`.

## Main results

* `Manifold.IsSmoothEmbedding.comp_smul`: precomposing a smooth embedding of a vector space with
  a nonzero scaling gives a smooth embedding.
-/

public section

open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 E E' G N : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace G] {J : ModelWithCorners 𝕜 E' G} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω}

/-- Precomposing a `C^n` smooth embedding `g` of a vector space with the scaling `x ↦ a • x` by a
nonzero scalar `a` gives a smooth embedding `x ↦ g (a • x)`. -/
theorem IsSmoothEmbedding.comp_smul {g : E → N} (hg : IsSmoothEmbedding 𝓘(𝕜, E) J n g) {a : 𝕜}
    (ha : a ≠ 0) : IsSmoothEmbedding 𝓘(𝕜, E) J n (g ∘ (a • ·)) := by
  have hs : ⇑(ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[𝕜] E) = (a • ·) :=
    funext fun x ↦ by rw [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0]
  exact hs ▸ TauCeti.isSmoothEmbedding_comp_continuousLinearEquiv _ hg

end Manifold

end

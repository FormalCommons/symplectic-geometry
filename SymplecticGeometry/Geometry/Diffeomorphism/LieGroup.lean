/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.LieGroup

/-!
# The value of a smooth action as a continuous homomorphism

Tau Ceti's `Diffeomorph.smulContinuousMonoidHom I I' n G M` bundles a jointly `Cⁿ` action of a
group `G` on a compact manifold `M` as a continuous homomorphism from `G` to the diffeomorphisms
of `M`, and Tau Ceti's `Diffeomorph.smulContinuousMonoidHom_apply_apply` evaluates its value at
`g` at a point. This file states that value itself: it is the diffeomorphism
`Diffeomorph.smul I I' n g` (`Diffeomorph.smulContinuousMonoidHom_apply`).
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {n : ℕ∞ω}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [CompactSpace M]
  [IsManifold I n G] [IsManifold I' n M] [MulAction G M] [ContMDiffSMul I I' n G M]

/-- The value at `g` of the continuous homomorphism given by a `Cⁿ` action is the diffeomorphism
`x ↦ g • x`. -/
theorem smulContinuousMonoidHom_apply (g : G) :
    smulContinuousMonoidHom I I' n G M g = Diffeomorph.smul I I' n g :=
  Diffeomorph.ext fun x ↦ by rw [smulContinuousMonoidHom_apply_apply, smul_apply]

end Diffeomorph

end

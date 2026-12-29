/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Character

/-!
# The real weight of a power of a character

For a continuous character `χ : G → U(1)` of a Lie group `G`, Tau Ceti's real weight
`ContinuousMonoidHom.groupLieAlgebraWeight` is the linear form `ξ ↦ Im (ι_* (dχ ξ))` on the Lie
algebra `T₁G`. This file shows that the weight of the character `χ ^ n` is `n` times the weight of
`χ` (`ContinuousMonoidHom.groupLieAlgebraWeight_zpow`). It is the statement of Tau Ceti's
`ContinuousMonoidHom.lieWeight_zpow` for the weight on left-invariant derivations, carried to `T₁G`
by Tau Ceti's `ContinuousMonoidHom.groupLieAlgebraWeight_apply_eq_lieWeight`. The file sits beside
Tau Ceti's `TauCeti/Geometry/Lie/FundamentalVectorField/Character.lean`, where that weight's API
is, so that the lemma can move there unchanged.

## Main results

* `ContinuousMonoidHom.groupLieAlgebraWeight_zpow`: the real weight of `χ ^ n` at `ξ` is `n` times
  that of `χ`.
-/

public section

open scoped Manifold ContDiff

namespace ContinuousMonoidHom

open TauCeti

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G] [BoundarylessManifold IG G]

/-- **The real weight of a power of a character**: the real weight of `χ ^ n` at `ξ` is `n` times
the real weight of `χ` at `ξ`. -/
@[simp]
theorem groupLieAlgebraWeight_zpow (χ : G →ₜ* Circle) (n : ℤ) (ξ : GroupLieAlgebra IG G) :
    (χ ^ n).groupLieAlgebraWeight IG ξ = n * χ.groupLieAlgebraWeight IG ξ := by
  rw [groupLieAlgebraWeight_apply_eq_lieWeight, lieWeight_zpow, LinearMap.smul_apply,
    ← groupLieAlgebraWeight_apply_eq_lieWeight, zsmul_eq_mul]

end ContinuousMonoidHom

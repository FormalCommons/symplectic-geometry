/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Separation.Basic

/-!
# Normalizing a family of vectors near a point

For a dependent family `t : Π z, V z` of vectors in real normed spaces over a topological
space, such as a section of a normed vector bundle, the normalized vector
`NormedSpace.normalize (t z)` has norm one at every `z` near a point `y` where `t y ≠ 0`,
provided `z ↦ ‖t z‖` is continuous at `y` (`ContinuousAt.eventually_norm_normalize_eq_one`).
Mathlib's `NormedSpace.norm_normalize` is the pointwise statement. Rescaled to a length `ρ ≥ 0`,
a nonzero vector `x` gives the point `ρ • normalize x` of the sphere of radius `ρ`
(`NormedSpace.smul_normalize_mem_sphere`).
-/

public section

/-- Let `t` be a family of vectors `t z` in real normed spaces `V z`. If `z ↦ ‖t z‖` is
continuous at `y` and `t y ≠ 0`, then `‖normalize (t z)‖ = 1` for `z` near `y`. -/
theorem ContinuousAt.eventually_norm_normalize_eq_one {X : Type*} [TopologicalSpace X]
    {V : X → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, NormedSpace ℝ (V z)]
    {t : Π z, V z} {y : X} (ht : ContinuousAt (fun z ↦ ‖t z‖) y) (hy : t y ≠ 0) :
    ∀ᶠ z in nhds y, ‖NormedSpace.normalize (t z)‖ = 1 :=
  (ht.eventually_ne (norm_ne_zero_iff.2 hy)).mono
    fun _ hz ↦ NormedSpace.norm_normalize (norm_ne_zero_iff.1 hz)

namespace NormedSpace

/-- For `0 ≤ ρ` and `x ≠ 0` in a real normed space, the vector `ρ • normalize x` lies on the
sphere of radius `ρ` about `0`. -/
theorem smul_normalize_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} (hx : x ≠ 0) : ρ • normalize x ∈ Metric.sphere (0 : E) ρ := by
  simp [norm_smul, norm_normalize hx, hρ]

end NormedSpace

end

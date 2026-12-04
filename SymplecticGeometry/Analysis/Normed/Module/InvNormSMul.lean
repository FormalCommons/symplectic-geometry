/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Separation.Basic

/-!
# Normalizing a family of vectors near a point

For a dependent family `t : Π z, V z` of vectors in real normed spaces over a topological
space, such as a section of a normed vector bundle, the rescaled vector `‖t z‖⁻¹ • t z` has
norm one at every `z` near a point `y` where `t y ≠ 0`, provided `z ↦ ‖t z‖` is continuous at
`y` (`ContinuousAt.eventually_norm_inv_norm_smul_eq_one`). Mathlib's `norm_smul_inv_norm` is the
pointwise statement. Rescaled to a length `ρ ≥ 0`, a nonzero vector `x` gives the point
`ρ • ‖x‖⁻¹ • x` of the sphere of radius `ρ` (`smul_inv_norm_smul_mem_sphere`).
-/

public section

/-- Let `t` be a family of vectors `t z` in real normed spaces `V z`. If `z ↦ ‖t z‖` is
continuous at `y` and `t y ≠ 0`, then `‖‖t z‖⁻¹ • t z‖ = 1` for `z` near `y`. -/
theorem ContinuousAt.eventually_norm_inv_norm_smul_eq_one {X : Type*} [TopologicalSpace X]
    {V : X → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, NormedSpace ℝ (V z)]
    {t : Π z, V z} {y : X} (ht : ContinuousAt (fun z ↦ ‖t z‖) y) (hy : t y ≠ 0) :
    ∀ᶠ z in nhds y, ‖‖t z‖⁻¹ • t z‖ = 1 :=
  (ht.eventually_ne (norm_ne_zero_iff.2 hy)).mono
    fun _ hz ↦ norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.1 hz)

/-- For `0 ≤ ρ` and `x ≠ 0` in a real normed space, the vector `ρ • ‖x‖⁻¹ • x` lies on the sphere
of radius `ρ` about `0`. -/
theorem smul_inv_norm_smul_mem_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {x : E} (hx : x ≠ 0) : ρ • ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) ρ := by
  simp [norm_smul, hx, hρ]

end

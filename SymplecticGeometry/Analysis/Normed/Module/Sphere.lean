/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Uniformity over the nonzero vectors of a property invariant under scaling

Let `E` be a proper normed space over `ℝ` or `ℂ` (for instance a finite-dimensional one), `X` a
topological space and `P x w` a property of `x : X` and `w : E` that holds at `w` whenever it
holds at a nonzero multiple `c • w`. If, for every `w₀ ≠ 0`, `P` holds for `(x, w)` near
`(x₀, w₀)`, then one neighbourhood of `x₀` serves for all `w ≠ 0` at once
(`eventually_forall_ne_zero_of_forall_eventually`).

The unit sphere of `E` is compact, so Mathlib's `IsCompact.eventually_forall_of_forall_eventually`
gives a neighbourhood of `x₀` on which `P` holds at every unit vector, and every `w ≠ 0` is a
nonzero multiple of the unit vector `‖w‖⁻¹ • w` (`norm_smul_inv_norm`).
-/

public section

open Filter Topology

/-- **A property invariant under nonzero scaling holds uniformly in the nonzero vectors.** Let
`E` be a proper normed space over `𝕜 = ℝ` or `ℂ`, and let `P x w` hold at `w` whenever it holds at
`c • w` for some `c ≠ 0`. If, for every `w₀ ≠ 0`, `P` holds for `(x, w)` near `(x₀, w₀)`, then for
`x` near `x₀`, `P x w` holds for every `w ≠ 0`. -/
theorem eventually_forall_ne_zero_of_forall_eventually {𝕜 E X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ProperSpace E] [TopologicalSpace X] {x₀ : X}
    {P : X → E → Prop} (hP : ∀ x w (c : 𝕜), c ≠ 0 → P x (c • w) → P x w)
    (h : ∀ w₀ : E, w₀ ≠ 0 → ∀ᶠ p in 𝓝 (x₀, w₀), P p.1 p.2) :
    ∀ᶠ x in 𝓝 x₀, ∀ w : E, w ≠ 0 → P x w := by
  filter_upwards [(isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    fun w₀ hw₀ ↦ h w₀ (ne_zero_of_mem_sphere one_ne_zero ⟨w₀, hw₀⟩)] with x hx w hw
  exact hP x w ((‖w‖ : 𝕜)⁻¹) (by simpa using hw)
    (hx _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := 𝕜) hw)))

end

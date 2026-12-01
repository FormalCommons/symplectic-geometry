/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform lower bounds for families of injective linear maps

An injective linear map out of a finite-dimensional normed space over a complete field is
antilipschitz (`LinearMap.injective_iff_antilipschitz`). This file makes the constant uniform
along a family: if `L : X → E →L[𝕜] F` is continuous on a compact set `K` and each `L x`,
`x ∈ K`, is injective, then one constant works for every `x ∈ K`.

## Main results

* `IsCompact.exists_norm_le_mul_norm_apply_of_continuousOn`: there is `C > 0` with
  `‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E`.
* `IsCompact.exists_antilipschitzWith_of_continuousOn`: there is `C > 0` such that every `L x`,
  `x ∈ K`, is `AntilipschitzWith C`.

## Implementation notes

Near each point `x₀ ∈ K` the bound holds with twice the constant of `L x₀`, by the triangle
inequality, as in the proof of Mathlib's `ContinuousLinearMap.isOpen_injective`; compactness
(`IsCompact.induction_on`) then glues these local constants into one.
-/

public section

open Filter Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]
  {K : Set X} {L : X → E →L[𝕜] F}

namespace IsCompact

/-- A family of injective continuous linear maps out of a finite-dimensional space, continuous on
a compact set `K`, is uniformly bounded below on `K`: there is `C > 0` with `‖v‖ ≤ C * ‖L x v‖`
for every `x ∈ K` and every `v`. -/
theorem exists_norm_le_mul_norm_apply_of_continuousOn (hK : IsCompact K)
    (hL : ContinuousOn L K) (hinj : ∀ x ∈ K, Function.Injective (L x)) :
    ∃ C > 0, ∀ x ∈ K, ∀ v, ‖v‖ ≤ C * ‖L x v‖ := by
  suffices ∃ C : ℝ, ∀ x ∈ K, ∀ v, ‖v‖ ≤ C * ‖L x v‖ by
    obtain ⟨C, hC⟩ := this
    exact ⟨max C 1, by positivity, fun x hx v ↦
      (hC x hx v).trans (by gcongr; exact le_max_left _ _)⟩
  refine hK.induction_on (p := fun s ↦ ∃ C : ℝ, ∀ x ∈ s, ∀ v, ‖v‖ ≤ C * ‖L x v‖)
    ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ ↦ ⟨C, fun x hx ↦ hC x (hst hx)⟩)
    (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ ↦ ⟨max C C', fun x hx v ↦ ?_⟩) fun x₀ hx₀ ↦ ?_
  · rcases hx with hx | hx
    · exact (hC x hx v).trans (by gcongr; exact le_max_left _ _)
    · exact (hC' x hx v).trans (by gcongr; exact le_max_right _ _)
  obtain ⟨C, hCpos, hC⟩ := (L x₀).injective_iff_antilipschitz.mp (hinj x₀ hx₀)
  have hCpos' : (0 : ℝ) < C := hCpos
  refine ⟨{x | ‖L x - L x₀‖ < (2 * (C : ℝ))⁻¹},
    (hL x₀ hx₀).eventually (eventually_norm_sub_lt _ (by positivity)), 2 * C, fun x hx v ↦ ?_⟩
  have h₀ : ‖v‖ ≤ C * ‖L x₀ v‖ := (L x₀).bound_of_antilipschitz hC v
  have h₁ : ‖L x₀ v‖ ≤ ‖L x v‖ + ‖(L x - L x₀) v‖ := by
    have := norm_sub_le (L x v) ((L x - L x₀) v)
    rwa [sub_apply, sub_sub_cancel] at this
  have h₂ : C * ‖(L x - L x₀) v‖ ≤ ‖v‖ / 2 := by
    calc (C : ℝ) * ‖(L x - L x₀) v‖ ≤ C * ((2 * (C : ℝ))⁻¹ * ‖v‖) := by
          gcongr; exact (L x - L x₀).le_of_opNorm_le hx.le v
      _ = ‖v‖ / 2 := by field_simp
  nlinarith

/-- A family of injective continuous linear maps out of a finite-dimensional space, continuous on
a compact set `K`, is uniformly antilipschitz on `K`: one `C > 0` makes every `L x`, `x ∈ K`,
`AntilipschitzWith C`. -/
theorem exists_antilipschitzWith_of_continuousOn (hK : IsCompact K)
    (hL : ContinuousOn L K) (hinj : ∀ x ∈ K, Function.Injective (L x)) :
    ∃ C > 0, ∀ x ∈ K, AntilipschitzWith C (L x) := by
  obtain ⟨C, hCpos, hC⟩ := hK.exists_norm_le_mul_norm_apply_of_continuousOn hL hinj
  exact ⟨C.toNNReal, Real.toNNReal_pos.2 hCpos, fun x hx ↦ (L x).antilipschitz_of_bound
    fun v ↦ by simpa [Real.coe_toNNReal _ hCpos.le] using hC x hx v⟩

end IsCompact

end

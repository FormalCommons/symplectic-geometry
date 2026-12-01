/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Uniform bounds for families of injective and of surjective linear maps

An injective linear map out of a finite-dimensional normed space over a complete field is
antilipschitz (`LinearMap.injective_iff_antilipschitz`). This file makes the constant uniform
along a family: if `L : X → E →L[𝕜] F` is continuous on a compact set `K` and each `L x`,
`x ∈ K`, is injective, then one constant works for every `x ∈ K`.

Dually, a surjective map between Banach spaces bounds the norm of a linear form `ℓ` by that of
`ℓ.comp (L x)`, and the constant is locally uniform along a continuous family.

## Main results

* `IsCompact.exists_norm_le_mul_norm_apply_of_continuousOn`: there is `C > 0` with
  `‖v‖ ≤ C * ‖L x v‖` for every `x ∈ K` and every `v : E`.
* `IsCompact.exists_antilipschitzWith_of_continuousOn`: there is `C > 0` such that every `L x`,
  `x ∈ K`, is `AntilipschitzWith C`.
* `ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp`: the dual statement for onto maps
  between Banach spaces, near a point. If `L` is continuous at `x₀` and `L x₀` is onto, then
  `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every linear form `ℓ` and every `x` near `x₀`.

## Implementation notes

The step from bounds at each point of `K` to one uniform bound is Tau Ceti's
`IsCompact.exists_forall_norm_le_mul_norm_apply`. This file only supplies the bound at each point,
from injectivity by `LinearMap.injective_iff_antilipschitz`, and makes the constant positive.

The dual bound at `x₀` comes from the open mapping theorem
(`ContinuousLinearMap.exists_preimage_norm_le`); it passes to nearby `x` by the perturbation step
of `IsCompact.exists_forall_norm_le_mul_norm_apply`, adapted from `L x` to `ℓ.comp (L x)`.
-/

public section

open scoped Topology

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
  obtain ⟨C, hC⟩ := hK.exists_forall_norm_le_mul_norm_apply hL fun x hx ↦
    let ⟨_, _, h⟩ := (L x).injective_iff_antilipschitz.mp (hinj x hx)
    ⟨_, (L x).bound_of_antilipschitz h⟩
  exact ⟨max C 1, by positivity, fun x hx v ↦
    (hC x hx v).trans (by gcongr; exact le_max_left _ _)⟩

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

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- **Surjective maps near a point have uniformly bounded duals.** Let `L : X → E →L[𝕜] F` be a
family of continuous linear maps between Banach spaces, continuous within `s` at `x₀` in operator
norm, with `L x₀` onto. Then there is `C` such that `‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖` for every
continuous linear form `ℓ` on `F` and every `x ∈ s` near `x₀`. -/
theorem ContinuousWithinAt.exists_eventually_norm_le_mul_norm_comp [CompleteSpace E]
    [CompleteSpace F] {s : Set X} {x₀ : X} (hL : ContinuousWithinAt L s x₀)
    (hsurj : Function.Surjective (L x₀)) :
    ∃ C, ∀ᶠ x in 𝓝[s] x₀, ∀ ℓ : StrongDual 𝕜 F, ‖ℓ‖ ≤ C * ‖ℓ.comp (L x)‖ := by
  -- At `x₀`, the open mapping theorem gives preimages of controlled norm.
  obtain ⟨C, hC0, hC⟩ := (L x₀).exists_preimage_norm_le hsurj
  have h₀ (ℓ : StrongDual 𝕜 F) : ‖ℓ‖ ≤ C * ‖ℓ.comp (L x₀)‖ := by
    refine ℓ.opNorm_le_bound (by positivity) fun y ↦ ?_
    obtain ⟨v, rfl, hv⟩ := hC y
    calc ‖ℓ (L x₀ v)‖ = ‖ℓ.comp (L x₀) v‖ := rfl
      _ ≤ ‖ℓ.comp (L x₀)‖ * ‖v‖ := (ℓ.comp (L x₀)).le_opNorm v
      _ ≤ ‖ℓ.comp (L x₀)‖ * (C * ‖L x₀ v‖) := by gcongr
      _ = C * ‖ℓ.comp (L x₀)‖ * ‖L x₀ v‖ := by ring
  -- Near `x₀`, `L x - L x₀` is small compared with `1 / C`, which costs a factor `2`.
  have hlim : Filter.Tendsto (fun x ↦ ‖L x - L x₀‖) (𝓝[s] x₀) (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.1 hL.tendsto
  refine ⟨2 * C, (hlim.eventually (gt_mem_nhds (inv_pos.2 (by positivity : (0 : ℝ) < 2 * C)))).mono
    fun x hx ℓ ↦ ?_⟩
  have h₁ : ‖ℓ.comp (L x₀)‖ ≤ ‖ℓ.comp (L x)‖ + ‖ℓ‖ * ‖L x - L x₀‖ :=
    calc ‖ℓ.comp (L x₀)‖ = ‖ℓ.comp (L x) - ℓ.comp (L x - L x₀)‖ := by
          rw [ContinuousLinearMap.comp_sub, sub_sub_cancel]
      _ ≤ ‖ℓ.comp (L x)‖ + ‖ℓ.comp (L x - L x₀)‖ := norm_sub_le _ _
      _ ≤ ‖ℓ.comp (L x)‖ + ‖ℓ‖ * ‖L x - L x₀‖ := by
          gcongr; exact ℓ.opNorm_comp_le _
  have h₂ : C * ‖L x - L x₀‖ ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hx.le (by positivity : (0 : ℝ) ≤ 2 * C)
    rw [mul_inv_cancel₀ (by positivity)] at h
    linarith
  nlinarith [h₀ ℓ, mul_le_mul_of_nonneg_left h₁ hC0.le, norm_nonneg ℓ,
    mul_le_mul_of_nonneg_left h₂ (norm_nonneg ℓ)]

end

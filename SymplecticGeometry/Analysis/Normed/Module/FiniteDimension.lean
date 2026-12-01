/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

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

The step from bounds at each point of `K` to one uniform bound is Tau Ceti's
`IsCompact.exists_forall_norm_le_mul_norm_apply`. This file only supplies the bound at each point,
from injectivity by `LinearMap.injective_iff_antilipschitz`, and makes the constant positive.
-/

public section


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

end

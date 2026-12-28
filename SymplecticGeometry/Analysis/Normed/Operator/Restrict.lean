/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-!
# Continuity of restrictions of continuous linear maps

A continuous family of continuous linear maps `L x : E →L[𝕜] F` that sends a submodule `p` of `E`
into a submodule `q` of `F` restricts to a continuous family `p →L[𝕜] q`, for the operator norm
topologies. A family whose values lie in `q` likewise corestricts to a continuous family
`E →L[𝕜] q`.

## Main results

* `ContinuousLinearMap.continuous_restrict`: if `L` is continuous and each `L x` maps `p` into
  `q`, then `fun x ↦ (L x).restrict (h x)` is continuous;
* `ContinuousLinearMap.continuous_codRestrict`: if `L` is continuous and each `L x` takes its
  values in `q`, then `fun x ↦ (L x).codRestrict q (h x)` is continuous.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [TopologicalSpace X]

/-- A continuous family of continuous linear maps that sends a submodule `p` into a submodule
`q` restricts to a continuous family of continuous linear maps from `p` to `q`. -/
theorem continuous_restrict {L : X → E →L[𝕜] F} (hL : Continuous L) {p : Submodule 𝕜 E}
    {q : Submodule 𝕜 F} (h : ∀ x, ∀ k ∈ p, L x k ∈ q) :
    Continuous fun x ↦ (L x).restrict (h x) := by
  refine (q.subtypeₗᵢ.postcomp (E := p) (σ₁₂ := RingHom.id 𝕜)).isometry.isUniformInducing
    |>.isInducing.continuous_iff.2 ?_
  exact hL.clm_comp continuous_const

/-- A continuous family of continuous linear maps whose values lie in a submodule `q` corestricts
to a continuous family of continuous linear maps into `q`. -/
theorem continuous_codRestrict {L : X → E →L[𝕜] F} (hL : Continuous L) {q : Submodule 𝕜 F}
    (h : ∀ x k, L x k ∈ q) : Continuous fun x ↦ (L x).codRestrict q (h x) :=
  (q.subtypeₗᵢ.postcomp (E := E) (σ₁₂ := RingHom.id 𝕜)).isometry.isUniformInducing
    |>.isInducing.continuous_iff.2 hL

end ContinuousLinearMap

end

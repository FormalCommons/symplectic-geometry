/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
import TauCeti.Dynamics.Flow.Stable

/-!
# Invariant sets of a flow

Facts about Mathlib's `IsInvariant`, the sets that every time map `ϕ t` maps into themselves.

## Main results

* `IsInvariant.inter`: the intersection of two invariant sets is invariant.
* `IsInvariant.preimage_flow_eq`: a set invariant under a flow is its own preimage under each time
  map. Tau Ceti proves this inside `Flow.span_tangentConeAt_apply`
  (`TauCeti/Dynamics/Flow/TangentCone.lean`); here it is stated on its own.
-/

public section

/-- **The intersection of two invariant sets is invariant.** -/
theorem IsInvariant.inter {τ α : Type*} {ϕ : τ → α → α} {s t : Set α} (hs : IsInvariant ϕ s)
    (ht : IsInvariant ϕ t) : IsInvariant ϕ (s ∩ t) := fun τ ↦
  (hs τ).inter_inter (ht τ)

/-- **An invariant set is its own preimage under each time map of a flow.** -/
theorem IsInvariant.preimage_flow_eq {τ α : Type*} [TopologicalSpace τ] [AddGroup τ]
    [TopologicalSpace α] {ϕ : Flow τ α} {s : Set α} (h : IsInvariant ϕ s) (t : τ) :
    ϕ t ⁻¹' s = s :=
  Set.ext fun _ ↦ h.flow_apply_mem_iff t

end

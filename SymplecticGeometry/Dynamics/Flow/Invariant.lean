/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow

/-!
# Invariant sets of a flow

Facts about Mathlib's `IsInvariant`, the sets that every time map `ϕ t` maps into themselves.

## Main results

* `IsInvariant.inter`: the intersection of two invariant sets is invariant.
-/

public section

/-- **The intersection of two invariant sets is invariant.** -/
theorem IsInvariant.inter {τ α : Type*} {ϕ : τ → α → α} {s t : Set α} (hs : IsInvariant ϕ s)
    (ht : IsInvariant ϕ t) : IsInvariant ϕ (s ∩ t) := fun τ ↦
  (hs τ).inter_inter (ht τ)

end

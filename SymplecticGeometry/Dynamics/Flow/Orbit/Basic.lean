/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow

/-!
# Orbits of a flow by a group of times

When the times of a flow form an additive group, lying on a common orbit is a symmetric relation:
`y` lies on the orbit of `x` exactly when `x` lies on the orbit of `y` (`Flow.mem_orbit_symm`).
This is Mathlib's `AddAction.mem_orbit_symm` for the action `Flow.toAddAction` of the flow, stated
for `Flow.orbit` in the way that Tau Ceti's `Flow.orbit_eq_iff` restates `AddAction.orbit_eq_iff`.

## Main results

* `Flow.mem_orbit_symm`: `y ∈ φ.orbit x ↔ x ∈ φ.orbit y`.
-/

public section

namespace Flow

variable {τ α : Type*} [TopologicalSpace τ] [AddGroup τ] [TopologicalSpace α]

/-- For a flow by an additive group of times, `y` lies on the orbit of `x` exactly when `x` lies
on the orbit of `y`. This is `AddAction.mem_orbit_symm` for the action of the flow. -/
theorem mem_orbit_symm (φ : Flow τ α) {x y : α} : y ∈ φ.orbit x ↔ x ∈ φ.orbit y :=
  @AddAction.mem_orbit_symm τ α _ φ.toAddAction y x

end Flow

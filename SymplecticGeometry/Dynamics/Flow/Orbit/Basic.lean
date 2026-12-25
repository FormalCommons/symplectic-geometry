/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow

/-!
# Orbits of a flow: symmetry and fixed points

When the times of a flow form an additive group, lying on a common orbit is a symmetric relation:
`y` lies on the orbit of `x` exactly when `x` lies on the orbit of `y` (`Flow.mem_orbit_symm`).
This is Mathlib's `AddAction.mem_orbit_symm` for the action `Flow.toAddAction` of the flow, stated
for `Flow.orbit` in the way that Tau Ceti's `Flow.orbit_eq_iff` restates `AddAction.orbit_eq_iff`.

The orbit of a fixed point `x` of a flow, one with `φ t x = x` for every time `t`, is `{x}`. So a
point on the orbit of `x` is `x`, and, when the times form a group, so is a point whose orbit
contains `x`.

## Main results

* `Flow.mem_orbit_symm`: `y ∈ φ.orbit x ↔ x ∈ φ.orbit y`.
* `Flow.orbit_eq_singleton`: the orbit of a fixed point `x` is `{x}`.
* `Flow.eq_of_mem_orbit_of_fixed`: a point on the orbit of a fixed point `x` is `x`.
* `Flow.eq_of_fixed_of_mem_orbit`: a point whose orbit contains a fixed point `x` is `x`.
-/

public section

namespace Flow

section AddMonoid

variable {τ α : Type*} [TopologicalSpace τ] [AddMonoid τ] [TopologicalSpace α]

/-- The orbit of a fixed point `x` of a flow is `{x}`. -/
theorem orbit_eq_singleton {φ : Flow τ α} {x : α} (hx : ∀ t, φ t x = x) : φ.orbit x = {x} := by
  simp [orbit_eq_range, hx]

/-- A point on the orbit of a fixed point `x` of a flow is `x`. -/
theorem eq_of_mem_orbit_of_fixed {φ : Flow τ α} {x y : α} (hx : ∀ t, φ t x = x)
    (hy : y ∈ φ.orbit x) : y = x := by
  rwa [orbit_eq_singleton hx] at hy

end AddMonoid

variable {τ α : Type*} [TopologicalSpace τ] [AddGroup τ] [TopologicalSpace α]

/-- For a flow by an additive group of times, `y` lies on the orbit of `x` exactly when `x` lies
on the orbit of `y`. This is `AddAction.mem_orbit_symm` for the action of the flow. -/
theorem mem_orbit_symm (φ : Flow τ α) {x y : α} : y ∈ φ.orbit x ↔ x ∈ φ.orbit y :=
  @AddAction.mem_orbit_symm τ α _ φ.toAddAction y x

/-- For a flow by an additive group of times, a point whose orbit contains a fixed point `x` is
`x`. -/
theorem eq_of_fixed_of_mem_orbit {φ : Flow τ α} {x y : α} (hx : ∀ t, φ t x = x)
    (hy : x ∈ φ.orbit y) : y = x :=
  eq_of_mem_orbit_of_fixed hx ((mem_orbit_symm φ).1 hy)

end Flow

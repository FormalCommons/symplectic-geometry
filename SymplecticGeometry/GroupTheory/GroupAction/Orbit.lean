/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Stabilizers in an orbit

A group `G` acting on `α` acts on each orbit `MulAction.orbit G x` by restriction. The stabilizer
of a point of the orbit for this action is its stabilizer in `α`
(`MulAction.stabilizer_coe_orbit`). Mathlib has this for a `SubMulAction`
(`SubMulAction.stabilizer_of_subMul`), which `orbit G x` is not given as.
-/

public section

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α] {x : α}

/-- The stabilizer of a point `y` of the orbit of `x`, for the action of `G` on that orbit, is
the stabilizer of `y` in `α`. -/
@[to_additive (attr := simp) /-- The stabilizer of a point `y` of the orbit of `x`, for the
action of `G` on that orbit, is the stabilizer of `y` in `α`. -/]
theorem stabilizer_coe_orbit (y : orbit G x) : stabilizer G y = stabilizer G (y : α) :=
  Subgroup.ext fun _ ↦ by rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff,
    orbit.coe_smul]

end MulAction

end

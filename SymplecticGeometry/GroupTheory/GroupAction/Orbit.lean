/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# The complement of an orbit

For an action of a group `G` on `α`, the complement of an orbit `MulAction.orbit G x` is invariant
(`MulAction.mapsTo_smul_compl_orbit`), as Mathlib's `MulAction.mapsTo_smul_orbit` says of the
orbit itself.
-/

public section

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α] {x : α}

variable (x) in
/-- The action of each element of `G` maps the complement of an orbit into itself. -/
@[to_additive /-- The action of each element of `G` maps the complement of an orbit into
itself. -/]
theorem mapsTo_smul_compl_orbit (g : G) : Set.MapsTo (g • ·) (orbit G x)ᶜ (orbit G x)ᶜ :=
  fun _ hy hgy ↦ hy (by simpa using mapsTo_smul_orbit g⁻¹ x hgy)

end MulAction

end

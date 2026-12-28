/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The homeomorphism of a space with its `ULift`

Mathlib's `Homeomorph.ulift : ULift X ≃ₜ X` comes without evaluation lemmas. Tau Ceti states the
one for its inverse, `Homeomorph.ulift_symm_apply` (in `TauCeti.Topology.Homeomorph.ULift`). This
file states the one for the homeomorphism itself, as a `simp` lemma: it is `ULift.down`
(`Homeomorph.ulift_apply`), as for Mathlib's `Equiv.ulift`.
-/

public section

namespace Homeomorph

universe u v

variable {X : Type v} [TopologicalSpace X]

/-- The homeomorphism `Homeomorph.ulift` sends a point of `ULift X` to its underlying point. -/
@[simp]
theorem ulift_apply (x : ULift.{u} X) : Homeomorph.ulift x = x.down :=
  (rfl)

end Homeomorph

end

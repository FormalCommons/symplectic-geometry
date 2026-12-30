/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# Isomorphism closures of a single object

A supplement to Mathlib's `Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms`.

## Main results

* `CategoryTheory.ObjectProperty.isoClosure_singleton_le_iff`: for a property `P` closed under
  isomorphisms, the objects isomorphic to `X` all satisfy `P` exactly when `X` does. It is the
  companion of Mathlib's `CategoryTheory.ObjectProperty.singleton_le_iff` for the isomorphism
  closure.
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C]

/-- For a property `P` closed under isomorphisms, every object isomorphic to `X` satisfies `P` if
and only if `X` does. -/
theorem isoClosure_singleton_le_iff {X : C} {P : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] : (singleton X).isoClosure ≤ P ↔ P X := by
  rw [isoClosure_le_iff, singleton_le_iff]

end CategoryTheory.ObjectProperty

end

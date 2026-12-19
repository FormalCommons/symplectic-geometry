/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Extension.Linear

/-!
# The embedding of a partial order in its linear extension

Mathlib's `toLinearExtension` is a monotone map from a partial order `α` to its linear extension
`LinearExtension α`. Since it is injective, it is strictly monotone
(`strictMono_toLinearExtension`).
-/

public section

variable {α : Type*} [PartialOrder α]

/-- The embedding of a partial order in its linear extension is strictly monotone. -/
theorem strictMono_toLinearExtension : StrictMono (toLinearExtension (α := α)) :=
  toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h

end

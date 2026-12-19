/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Order.Extension.Linear

/-!
# The embedding of a partial order in its linear extension

Mathlib's `toLinearExtension` is a monotone map from a partial order `α` to its linear extension
`LinearExtension α`. Since it is injective, it is strictly monotone
(`strictMono_toLinearExtension`). The identity map back, Tau Ceti's `TauCeti.ofLinearExtension`,
is injective as well (`TauCeti.ofLinearExtension_injective`).
-/

public section

variable {α : Type*} [PartialOrder α]

/-- The embedding of a partial order in its linear extension is strictly monotone. -/
theorem strictMono_toLinearExtension : StrictMono (toLinearExtension (α := α)) :=
  toLinearExtension.monotone.strictMono_of_injective fun _ _ h ↦ h

/-- The identity map from the linear extension of a partial order back to the order is
injective. -/
theorem TauCeti.ofLinearExtension_injective :
    Function.Injective (TauCeti.ofLinearExtension (S := α)) :=
  Function.LeftInverse.injective TauCeti.toLinearExtension_ofLinearExtension

end

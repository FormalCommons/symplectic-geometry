/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Restrict

/-!
# Nonempty preimages under a map restricted to a preimage

Supplements to `Mathlib/Data/Set/Restrict.lean`: for `u ⊆ t`, the preimage of `u` under
`Set.restrictPreimage t f` is nonempty exactly when the preimage of `u` under `f` is
(`Set.nonempty_preimage_restrictPreimage_iff`), and in particular the fibre of
`t.restrictPreimage f` over a point `b` of `t` is nonempty exactly when the fibre of `f` over `b`
is (`Set.nonempty_preimage_restrictPreimage_singleton_iff`).
-/

public section

namespace Set

variable {α β : Type*} (t : Set β) {f : α → β}

/-- Restricting a map to the preimage of `t` does not change whether the preimage of a subset of
`t` is nonempty. -/
@[simp]
theorem nonempty_preimage_restrictPreimage_iff {u : Set t} :
    (t.restrictPreimage f ⁻¹' u).Nonempty ↔ (f ⁻¹' (Subtype.val '' u)).Nonempty := by
  rw [← image_val_preimage_restrictPreimage, image_nonempty]

/-- Restricting a map to the preimage of `t` does not change whether its fibre over a point of
`t` is nonempty. -/
theorem nonempty_preimage_restrictPreimage_singleton_iff {b : t} :
    (t.restrictPreimage f ⁻¹' {b}).Nonempty ↔ (f ⁻¹' {(b : β)}).Nonempty := by
  rw [nonempty_preimage_restrictPreimage_iff, image_singleton]

end Set

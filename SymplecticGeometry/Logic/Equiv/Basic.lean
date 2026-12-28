/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Supplements to `Mathlib/Logic/Equiv/Basic.lean`

Mathlib's `Equiv.sigmaSubtypeFiberEquivSubtype f h` identifies the pairs of a point `y` with
`q y` and an element of the fibre of `f` over `y` with the elements `x` with `p x`, given
`h : ∀ x, p x ↔ q (f x)`. Mathlib states no lemma for its values; this file adds them.

## Main results

* `Equiv.coe_sigmaSubtypeFiberEquivSubtype_apply`: the image of a pair is its element of the fibre.
* `Equiv.sigmaSubtypeFiberEquivSubtype_symm_apply`: the inverse sends `x` to `f x` and to `x` in
  the fibre over `f x`.
-/

public section

namespace Equiv

variable {α β : Type*} (f : α → β) {p : α → Prop} {q : β → Prop} (h : ∀ x, p x ↔ q (f x))

/-- `Equiv.sigmaSubtypeFiberEquivSubtype` sends a pair to its element of the fibre. -/
@[simp]
theorem coe_sigmaSubtypeFiberEquivSubtype_apply (y : Σ y : Subtype q, {x : α // f x = y}) :
    (sigmaSubtypeFiberEquivSubtype f h y : α) = y.snd :=
  rfl

/-- The inverse of `Equiv.sigmaSubtypeFiberEquivSubtype` sends `x` to the point `f x` and to `x`
in the fibre over `f x`. -/
@[simp]
theorem sigmaSubtypeFiberEquivSubtype_symm_apply (x : Subtype p) :
    (sigmaSubtypeFiberEquivSubtype f h).symm x = ⟨⟨f x, (h x).1 x.property⟩, ⟨x, rfl⟩⟩ :=
  rfl

end Equiv

end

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
`h : ∀ x, p x ↔ q (f x)`. Mathlib states no lemma for its values; this file adds them. It also
shows that the inverses of two equivalences commute with maps `i` and `j` when the equivalences
do.

## Main results

* `Equiv.coe_sigmaSubtypeFiberEquivSubtype_apply`: the image of a pair is its element of the fibre.
* `Equiv.sigmaSubtypeFiberEquivSubtype_symm_apply`: the inverse sends `x` to `f x` and to `x` in
  the fibre over `f x`.
* `Equiv.symm_apply_comm_of_apply_comm`: if `j ∘ e = f ∘ i` for equivalences `e` and `f`, then
  `i ∘ e.symm = f.symm ∘ j`.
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

/-- If equivalences `e : α' ≃ β'` and `f : α ≃ β` commute with maps `i : α' → α` and
`j : β' → β`, that is `j (e x) = f (i x)` for all `x`, then so do their inverses:
`i (e.symm y) = f.symm (j y)` for all `y`. -/
theorem symm_apply_comm_of_apply_comm {α' β' : Type*} {i : α' → α} {j : β' → β} (e : α' ≃ β')
    (f : α ≃ β) (h : ∀ x, j (e x) = f (i x)) (y : β') : i (e.symm y) = f.symm (j y) := by
  rw [f.eq_symm_apply, ← h, e.apply_symm_apply]

end Equiv

end

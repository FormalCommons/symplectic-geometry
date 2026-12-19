/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.ULift

/-!
# Equalities with `0` or `1` in `ULift α`

Mathlib has no `simp` lemma that rewrites `ULift.up 0` or `ULift.up 1`, and the literals `0` and
`1` of `ULift α` are not of the form `ULift.up b`, so `ULift.eq_up_iff` does not apply to an
equality with one of them on the right. This file gives `ULift.eq_zero_iff` and
`ULift.eq_one_iff`, which carry such an equality into `α`, as `ULift.eq_up_iff` does for
`ULift.up b` and `SymplecticGeometry.Algebra.Ring.ULift` does for numerals from `2` on and for
casts.

## Main results

* `ULift.eq_one_iff`, `ULift.eq_zero_iff`: an element of `ULift α` equals `1`, or `0`, if and
  only if the element under it equals `1`, or `0`, in `α`.
-/

public section

namespace ULift

universe u v

variable {α : Type u}

/-- An element of `ULift α` equals `1` if and only if the element under it is `1`. -/
@[to_additive (attr := simp)
  /-- An element of `ULift α` equals `0` if and only if the element under it is `0`. -/]
theorem eq_one_iff [One α] {a : ULift.{v} α} : a = 1 ↔ a.down = 1 := by
  rw [ULift.ext_iff, one_down]

end ULift

end

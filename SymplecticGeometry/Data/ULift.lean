/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.ULift

/-!
# Equalities with a lifted element

An equality `a = ULift.up b` in `ULift α` holds exactly when `a.down = b`. `ULift.eq_up_iff`
states this as a `simp` lemma, so that `simp` carries such an equality into `α`. There, `simp`
may be able to finish, for instance by evaluating arithmetic in `ℤ`, which it does not do in
`ULift ℤ`.

The lemma needs the right side to be `ULift.up b`, and does not apply to an equality `a = b` of
any two elements of `ULift α`. That broader rewrite would undo core's `simp` lemma
`ULift.down_inj`, and `simp` would loop. `SymplecticGeometry.Algebra.Group.ULift` has the same
lemma with `0` or `1` on the right, and `SymplecticGeometry.Algebra.Ring.ULift` with a numeral
from `2` on or a cast.

## Main results

* `ULift.eq_up_iff`: `a = ULift.up b` if and only if `a.down = b`.
-/

public section

namespace ULift

universe u v

variable {α : Type u}

/-- An element of `ULift α` equals the lift of `b` if and only if the element under it is `b`. -/
@[simp]
theorem eq_up_iff {a : ULift.{v} α} {b : α} : a = up b ↔ a.down = b :=
  ULift.ext_iff

end ULift

end

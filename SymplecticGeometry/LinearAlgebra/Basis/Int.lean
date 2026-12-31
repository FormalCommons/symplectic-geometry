/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Generators of a free `ℤ`-module of rank one

A basis of a `ℤ`-module indexed by `Unit` is a generator of a free module of rank one. Two such
generators differ by a unit of `ℤ`, so they are equal or opposite
(`Module.Basis.apply_unit_eq_or_eq_neg`).
-/

public section

namespace Module.Basis

/-- **The generators of a free `ℤ`-module of rank one are `± g`.** For two bases `b` and `b'`
indexed by `Unit` of a `ℤ`-module, `b' ()` is `b ()` or `-b ()`. -/
theorem apply_unit_eq_or_eq_neg {L : Type*} [AddCommGroup L] [Module ℤ L]
    (b b' : Basis Unit ℤ L) : b' () = b () ∨ b' () = -b () := by
  obtain rfl : ‹Module ℤ L› = AddCommGroup.toIntModule L := Subsingleton.elim _ _
  have hu : IsUnit (b.repr (b' ()) ()) := by
    simpa [det_apply, Matrix.det_unique, toMatrix_apply] using b.isUnit_det b'
  rw [← b.sum_repr (b' ())]
  rcases Int.isUnit_iff.1 hu with h | h <;> simp [h]

end Module.Basis

end

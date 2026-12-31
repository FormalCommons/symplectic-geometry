/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Data.Fintype.EquivFin

/-!
# The antisymmetrization of a preorder

Supplements to `Mathlib/Order/Antisymmetrization.lean`.

* `preimage_toAntisymmetrization_Iic`, `preimage_toAntisymmetrization_Iio`: the preimages of the
  intervals `Iic a` and `Iio a` of the antisymmetrization under `toAntisymmetrization` are the
  intervals `Iic` and `Iio` of a representative of `a`.
* The antisymmetrization of a finite preorder is finite.
-/

public section

open Set

variable {α : Type*} [Preorder α]

/-- The preimage of `Iic a` in the antisymmetrization is `Iic` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iic (a : Antisymmetrization α (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iic a = Iic (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_le_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

/-- The preimage of `Iio a` in the antisymmetrization is `Iio` of any representative of `a`. -/
theorem preimage_toAntisymmetrization_Iio (a : Antisymmetrization α (· ≤ ·)) :
    toAntisymmetrization (· ≤ ·) ⁻¹' Iio a = Iio (ofAntisymmetrization (· ≤ ·) a) := by
  ext r
  simpa using toAntisymmetrization_lt_toAntisymmetrization_iff (a := r)
    (b := ofAntisymmetrization (· ≤ ·) a)

/-- The antisymmetrization of a finite preorder is finite. -/
instance [Finite α] : Finite (Antisymmetrization α (· ≤ ·)) :=
  Quotient.finite _

end

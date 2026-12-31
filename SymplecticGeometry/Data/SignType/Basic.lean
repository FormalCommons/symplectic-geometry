/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.Sign.Basic
import TauCeti.Algebra.Ring.Parity

/-!
# The sign of an element known up to a power of `-1`

In a linearly ordered ring, if `(-1) ^ n * d` is positive then the sign of `d` is `(-1) ^ n`: the
sign is multiplicative, and `(-1) ^ n` is its own sign and its own inverse. This is how a sign
is read off from a positivity statement that carries a parity factor, such as one about the
Jacobian determinant of a map whose orientation behaviour depends on a dimension.

## Main results

* `SymplecticGeometry.sign_eq_neg_one_pow_of_pos`: `0 < (-1) ^ n * d` gives `sign d = (-1) ^ n`.
* `SymplecticGeometry.coe_sign_eq_neg_one_pow_of_pos`: the same, cast into any monoid with zero
  and a distributive negation, such as `ℤ`.
-/

public section

namespace SymplecticGeometry

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {d : R} {n : ℕ}

/-- In a linearly ordered ring, if `(-1) ^ n * d` is positive, then the sign of `d` is
`(-1) ^ n`. -/
theorem sign_eq_neg_one_pow_of_pos (h : 0 < (-1) ^ n * d) : SignType.sign d = (-1) ^ n := by
  have h1 : (-1 : SignType) ^ n * SignType.sign d = 1 := by
    simpa [sign_mul, sign_pow] using sign_pos h
  calc SignType.sign d = ((-1 : SignType) ^ n * (-1) ^ n) * SignType.sign d := by
        rw [TauCeti.neg_one_pow_mul_neg_one_pow, one_mul]
    _ = (-1) ^ n := by rw [mul_assoc, h1, mul_one]

/-- In a linearly ordered ring, if `(-1) ^ n * d` is positive, then the sign of `d`, cast into a
monoid with zero and a distributive negation, is `(-1) ^ n`. -/
theorem coe_sign_eq_neg_one_pow_of_pos {α : Type*} [MonoidWithZero α] [HasDistribNeg α]
    (h : 0 < (-1) ^ n * d) : (SignType.sign d : α) = (-1) ^ n := by
  rw [sign_eq_neg_one_pow_of_pos h, SignType.coe_pow, SignType.coe_neg_one]

end SymplecticGeometry

end

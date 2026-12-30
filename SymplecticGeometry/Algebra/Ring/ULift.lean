/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Data.Int.Cast.Lemmas
public import SymplecticGeometry.Algebra.Group.ULift
public import SymplecticGeometry.Data.ULift

/-!
# Equalities with a numeral from `2` on or a cast in `ULift R`

`simp` does arithmetic on numerals and integer casts in `ℤ` itself, with its simprocs, but not in
`ULift ℤ`. So it cannot prove goals such as `(ULift.up 1 : ULift ℤ) + ULift.up 1 = ULift.up 2`
or `(k : ULift ℤ) * ULift.up 1 = ULift.up k` by itself. The lemma `ULift.eq_up_iff` turns an
equality with `ULift.up b` on the right into one in the underlying type, where Mathlib's `simp`
lemmas `ULift.add_down`, `ULift.mul_down`, `ULift.one_down` and their neighbours finish the
computation. Mathlib's `simp` lemmas `ULift.up_ofNat`, `ULift.up_natCast` and `ULift.up_intCast`
rewrite `ULift.up` of a numeral or of a cast to a numeral or a cast in `ULift R` before that
lemma is tried. This file gives the matching lemmas for an equality with such a right side:
`ULift.eq_ofNat_iff`, `ULift.eq_natCast_iff` and `ULift.eq_intCast_iff`. The numerals `0` and
`1` are not of this kind; `SymplecticGeometry.Algebra.Group.ULift` has `ULift.eq_zero_iff` and
`ULift.eq_one_iff` for them. This file imports it, as Mathlib's `Mathlib.Algebra.Ring.ULift` sits
above `Mathlib.Algebra.Group.ULift`, so that importing this file gives the whole family.

The file also gives the cast `ULift.intCastRingHom R : ULift ℤ →+* R` of lifted integers into a
ring `R`, with the simp lemma `ULift.intCastRingHom_apply` that evaluates it; `simp` cannot do
so otherwise, as Mathlib has no simp lemma for `ULift.ringEquiv`, through which it is defined.

## Main results

* `ULift.eq_ofNat_iff`, `ULift.eq_natCast_iff`, `ULift.eq_intCast_iff`: an element of `ULift R`
  equals a numeral from `2` on, or the cast of a natural number or of an integer, if and only if the
  element under it equals that numeral or cast in `R`.
* `ULift.intCastRingHom R`: the cast `x ↦ (x.down : R)` from `ULift ℤ` to a ring `R`, as a ring
  homomorphism.
-/

public section

namespace ULift

universe u v

variable {R : Type u}

/-- An element of `ULift R` equals the numeral `n` if and only if the element under it is `n`. -/
@[simp]
theorem eq_ofNat_iff [NatCast R] (n : ℕ) [n.AtLeastTwo] {a : ULift.{v} R} :
    a = ofNat(n) ↔ a.down = ofNat(n) := by
  rw [ULift.ext_iff, down_ofNat]

/-- An element of `ULift R` equals the cast of a natural number `n` if and only if the element
under it is the cast of `n` in `R`. -/
@[simp]
theorem eq_natCast_iff [NatCast R] (n : ℕ) {a : ULift.{v} R} : a = n ↔ a.down = n := by
  rw [ULift.ext_iff, down_natCast]

/-- An element of `ULift R` equals the cast of an integer `n` if and only if the element under it
is the cast of `n` in `R`. -/
@[simp]
theorem eq_intCast_iff [IntCast R] (n : ℤ) {a : ULift.{v} R} : a = n ↔ a.down = n := by
  rw [ULift.ext_iff, down_intCast]

/-- The cast `ULift ℤ →+* R` of integers into a ring `R`, through `ULift.down`. -/
abbrev intCastRingHom (R : Type*) [Ring R] : ULift.{v} ℤ →+* R :=
  (Int.castRingHom R).comp ULift.ringEquiv.toRingHom

/-- `ULift.intCastRingHom R` sends `x` to `(x.down : R)`. -/
@[simp]
lemma intCastRingHom_apply (R : Type*) [Ring R] (x : ULift.{v} ℤ) :
    intCastRingHom R x = (x.down : R) :=
  (rfl)

end ULift

end

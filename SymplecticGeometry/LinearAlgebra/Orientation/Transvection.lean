/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Transvections preserve orientations

For a linear form `f` and a vector `v` with `f v = 0`, Mathlib's `LinearEquiv.transvection` is the
linear equivalence `x ↦ x + f x • v`, whose determinant is one
(`LinearEquiv.transvection.det_eq_one`). This file states the consequence for orientations: on a
finite-dimensional space over an ordered field, a transvection carries every orientation, indexed
by a type with as many elements as the dimension, to itself (`Orientation.map_transvection`).
-/

public section

namespace Orientation

open Module

variable {R M : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [FiniteDimensional R M] {ι : Type*} [Fintype ι]

/-- A transvection `x ↦ x + f x • v`, with `f v = 0`, carries each orientation of a
finite-dimensional space to itself, for an index type with as many elements as the
dimension. -/
theorem map_transvection (h : Fintype.card ι = finrank R M) {f : Dual R M} {v : M}
    (hfv : f v = 0) (o : Orientation R M ι) :
    map ι (LinearEquiv.transvection hfv) o = o := by
  rw [map_eq_iff_det_pos _ _ h, LinearEquiv.transvection.coe_toLinearMap,
    LinearMap.transvection.det, hfv, add_zero]
  exact one_pos

end Orientation

end

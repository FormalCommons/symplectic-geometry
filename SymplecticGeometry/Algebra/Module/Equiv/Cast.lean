/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# `LinearEquiv.cast` and heterogeneous equality

For a family of modules `M : ι → Type*` and an equality of indices `h : i = j`, Mathlib's
`LinearEquiv.cast h : M i ≃ₗ[R] M j` is the cast along `congrArg M h`. So it and its inverse send
each vector to one heterogeneously equal to it. This lets a computation of the components of
isomorphisms of indexed families, such as the obstruction spaces of an implicit atlas, be carried
out up to `≍`.

## Main statements

* `LinearEquiv.cast_apply_heq`, `LinearEquiv.cast_symm_apply_heq`: `LinearEquiv.cast h x ≍ x`,
  and the same for its inverse.
-/

public section

namespace LinearEquiv

variable {R : Type*} [Semiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] {i j : ι}

/-- `LinearEquiv.cast h` sends `x` to a vector heterogeneously equal to `x`. -/
theorem cast_apply_heq (h : i = j) (x : M i) : LinearEquiv.cast (R := R) h x ≍ x :=
  heq_of_eq_of_heq (cast_apply h x) (cast_heq _ _)

/-- The inverse of `LinearEquiv.cast h` sends `x` to a vector heterogeneously equal to `x`. -/
theorem cast_symm_apply_heq (h : i = j) (x : M j) :
    (LinearEquiv.cast (R := R) h).symm x ≍ x :=
  heq_of_eq_of_heq (cast_symm_apply h x) (cast_heq _ _)

end LinearEquiv

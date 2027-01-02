/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# `MulEquiv.cast` and heterogeneous equality

For a family of magmas `M : ι → Type*` and an equality of indices `h : i = j`, Mathlib's
`MulEquiv.cast h : M i ≃* M j` is the cast along `congrArg M h`. So it and its inverse send each
element to one heterogeneously equal to it. This lets a computation of the components of
isomorphisms of indexed families, such as the isotropy groups of an implicit atlas, be carried
out up to `≍`.

## Main statements

* `MulEquiv.cast_apply_heq`, `MulEquiv.cast_symm_apply_heq`: `MulEquiv.cast h x ≍ x`, and the
  same for its inverse; with their additive versions for `AddEquiv.cast`.
-/

public section

namespace MulEquiv

variable {ι : Type*} {M : ι → Type*} [∀ i, Mul (M i)] {i j : ι}

/-- `MulEquiv.cast h` sends `x` to an element heterogeneously equal to `x`. -/
@[to_additive /-- `AddEquiv.cast h` sends `x` to an element heterogeneously equal to `x`. -/]
theorem cast_apply_heq (h : i = j) (x : M i) : MulEquiv.cast h x ≍ x :=
  heq_of_eq_of_heq (cast_apply h x) (cast_heq _ _)

/-- The inverse of `MulEquiv.cast h` sends `x` to an element heterogeneously equal to `x`. -/
@[to_additive /-- The inverse of `AddEquiv.cast h` sends `x` to an element heterogeneously equal
to `x`. -/]
theorem cast_symm_apply_heq (h : i = j) (x : M j) : (MulEquiv.cast h).symm x ≍ x :=
  heq_of_eq_of_heq (cast_symm_apply h x) (cast_heq _ _)

end MulEquiv

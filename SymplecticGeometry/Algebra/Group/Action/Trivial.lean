/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs

/-!
# The trivial action of a monoid on a type

Every monoid `M` acts on every type `X` by `m • x = x`. This file names that action,
`MulAction.trivial M X`. It is a definition and not an instance, since `X` may carry another
action of `M`. A file that needs it declares it as a local instance on the type it is meant for,
`local instance : MulAction M X := .trivial M X`, for instance to let `M` act on a product
`E × X` through its first factor only. Turning on `MulAction.trivial` itself with
`attribute [local instance]` would let it act trivially on every type, `E × X` included.

## Main definitions and results

* `MulAction.trivial`: the action of `M` on `X` by `m • x = x`.
* `MulAction.trivial_smul_def`: under it, every element of `M` fixes every point.

The continuity of this action is `MulAction.continuousSMul_trivial`, in
`SymplecticGeometry.Topology.Algebra.MulAction`.
-/

public section

namespace MulAction

variable (M X : Type*) [Monoid M]

/-- The trivial action of a monoid `M` on a type `X`: `m • x = x`. It is a definition and not an
instance, since `X` may carry another action of `M`. -/
abbrev trivial : MulAction M X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {M X}

/-- Under `MulAction.trivial`, every element of the monoid fixes every point. -/
theorem trivial_smul_def (m : M) (x : X) :
    letI := trivial M X
    m • x = x :=
  (rfl)

end MulAction

end

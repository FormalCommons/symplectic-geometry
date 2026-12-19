/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# The functor of fundamental groupoids on objects

`FundamentalGroupoid.map f` sends an object `x` to `FundamentalGroupoid.mk (f x.as)`. Mathlib's
`@[simps]` on `FundamentalGroupoid.map` only gives the projection
`FundamentalGroupoid.map_obj_as`, which does not apply to the object itself. This matters where
the object appears inside a type, such as a fibre `L.obj ((map f).obj x)` of a pulled-back local
system: `simp` rewrites it to `L.obj (mk (f x.as))`, the type of the values at `f x.as` of a family
over the target, and the two sides of an equation between such values then have the same type up
to reducible unfolding.
-/

public section

namespace FundamentalGroupoid

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The functor of fundamental groupoids induced by `f` sends `x` to the object of `f x.as`. -/
@[simp]
theorem map_obj (f : C(X, Y)) (x : FundamentalGroupoid X) : (map f).obj x = mk (f x.as) :=
  rfl

end FundamentalGroupoid

end

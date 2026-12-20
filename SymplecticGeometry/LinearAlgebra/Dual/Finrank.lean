/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dimension of the kernel of a linear form

A nonzero linear form `f` on a vector space of dimension `n + 1` has a kernel of dimension `n`
(`Module.Dual.finrank_ker_eq_of_ne_zero`). This is Mathlib's
`Module.Dual.finrank_ker_add_one_of_ne_zero` with the dimension of the space given as `n + 1`,
which is how its callers know it, and with the finite dimensionality of the space deduced from
that.
-/

public section

open Module

namespace Module.Dual

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The kernel of a nonzero linear form on a vector space of dimension `n + 1` has dimension
`n`. -/
theorem finrank_ker_eq_of_ne_zero {f : Dual K V} (hf : f ≠ 0) {n : ℕ}
    (hn : finrank K V = n + 1) : finrank K (LinearMap.ker f) = n := by
  have := Module.finite_of_finrank_eq_succ hn
  have := f.finrank_ker_add_one_of_ne_zero hf
  omega

end Module.Dual

end

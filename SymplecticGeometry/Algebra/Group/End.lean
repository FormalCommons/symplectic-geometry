/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.End

/-!
# The identity permutation under `Equiv.trans` and `Equiv.symm`

Mathlib writes the identity permutation of `α` as `1 : Equiv.Perm α`, and states that it is
`Equiv.refl α` (`Equiv.Perm.one_def`). Its `simp` lemmas for `Equiv.trans` and `Equiv.symm`,
such as `Equiv.trans_refl`, are stated for `Equiv.refl` and do not fire on `1`. This file states
them for `1`, so that `simp` cancels the identity permutation in a composite written with
`Equiv.trans`.

## Main results

* `Equiv.trans_one`, `Equiv.one_trans`: composing an equivalence with the identity permutation,
  on either side, gives the equivalence.
* `Equiv.Perm.one_symm`: the inverse of the identity permutation is the identity permutation.
-/

public section

namespace Equiv

variable {α β : Type*}

/-- An equivalence followed by the identity permutation of its target is the equivalence. -/
@[simp]
theorem trans_one (e : α ≃ β) : e.trans (1 : Perm β) = e := by
  rw [Perm.one_def, trans_refl]

/-- The identity permutation of its source followed by an equivalence is the equivalence. -/
@[simp]
theorem one_trans (e : α ≃ β) : (1 : Perm α).trans e = e := by
  rw [Perm.one_def, refl_trans]

/-- The inverse of the identity permutation is the identity permutation. -/
@[simp]
theorem Perm.one_symm : (1 : Perm α).symm = 1 := by
  rw [Perm.one_def, refl_symm]

end Equiv

end

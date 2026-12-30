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

## Relation to `pull_end` and `push_end`

Mathlib also has two simp sets that pass between the two ways of writing permutations:
`Equiv.Perm.one_def`, `Equiv.Perm.mul_def` and `Equiv.Perm.inv_def` are tagged
`@[pull_end, push_end ←]`. So `simp [pull_end]` rewrites `1`, `f * g` and `f⁻¹` to `Equiv.refl`,
`g.trans f` and `f.symm`, after which the `simp` lemmas for `Equiv.refl` apply; and
`simp [push_end]` rewrites in the other direction, which helps only when every term is a
permutation of one type, so that group lemmas such as `mul_one` can take over.

These simp sets have to be asked for. Use `pull_end` when a goal is better read in terms of
`Equiv.trans` and `Equiv.symm` throughout, and `push_end` when it is better read in the group
`Equiv.Perm α`. The lemmas of this file are default `simp` lemmas instead: they remove a `1`
from a composite such as `e.trans 1`, with `e : α ≃ β` an equivalence between different types,
without rewriting the rest of the goal. `push_end` cannot do this, since such a composite is
not a product in a group. This file does not make `Equiv.refl α = 1` a `simp` lemma: that
would work against Mathlib's `simp` lemmas for `Equiv.refl` wherever `Equiv.refl α` is used as
an equivalence rather than as a permutation.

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

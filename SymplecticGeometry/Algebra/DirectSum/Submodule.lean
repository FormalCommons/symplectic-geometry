/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.Submodule.Defs

/-!
# The additive group of a direct sum of submodules

Let `p i` be a submodule of an additive group `M i`, over a ring, for each index `i`. The direct sum
`⨁ i, p i` is an additive commutative group, by `DirectSum.instAddCommGroup` applied to the groups
`Submodule.addCommGroup (p i)`. Instance search can miss this structure in nested searches, such as
the one in `LinearMap.instSub`, where it fails to unify `AddCommGroup ↥(?p i)` with the summands.
This happens when the ambient type of each summand is an expression in `i` with a group instance of
its own, as for submodules of `α i →₀ ℤ` or of `Fin (d i) → ℤ`, and so for the orientation modules
behind `MFSet.Family.intChains`. The instance below lets linear maps into such direct sums be
subtracted.

## Main definitions

* `DirectSum.addCommGroupSubmodule`: the additive commutative group on `⨁ i, p i` built from
  `Submodule.addCommGroup` on each summand.
-/

public section

namespace DirectSum

/-- A direct sum of submodules of additive commutative groups over a ring is an additive
commutative group, summand by summand. -/
instance addCommGroupSubmodule {ι R : Type*} [Ring R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (p : ∀ i, Submodule R (M i)) :
    AddCommGroup (⨁ i, p i) :=
  @DirectSum.instAddCommGroup ι _ fun i => Submodule.addCommGroup (p i)

end DirectSum

end

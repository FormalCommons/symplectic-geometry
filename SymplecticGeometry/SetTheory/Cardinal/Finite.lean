/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The order of a finite product as a unit

For a product `∀ i, X i` over a finite index type, with any `Fintype` instance on the product,
`Fintype.card (∀ i, X i)` is a unit of a commutative semiring exactly when the cardinality
`Nat.card (X i)` of every factor is (`Fintype.isUnit_card_pi_iff`). This is the `Fintype.card`
form of Tau Ceti's `TauCeti.isUnit_natCard_pi_iff`, which it follows from.

The `Fintype.card` form is the one that Tau Ceti's retraction onto the invariants of a finite
group, `CategoryTheory.Limits.SingleObj.limRetract`, takes when it is applied to a product group
`∀ i, G i` whose `Fintype` instance comes from `Fintype.ofFinite`. To preserve the invariants
under a linear functor, the library instead uses
`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit_natCard`, which is stated with
`Nat.card` and needs no `Fintype` instance.
-/

public section

namespace Fintype

/-- The cardinality of a product `∀ i, X i` over a finite index type, for any `Fintype` instance
on it, is a unit of a commutative semiring `R` exactly when the cardinality of every factor is. -/
theorem isUnit_card_pi_iff {ι : Type*} [Finite ι] {X : ι → Type*} [Fintype (∀ i, X i)]
    {R : Type*} [CommSemiring R] :
    IsUnit (Fintype.card (∀ i, X i) : R) ↔ ∀ i, IsUnit (Nat.card (X i) : R) := by
  rw [← Nat.card_eq_fintype_card]
  exact TauCeti.isUnit_natCard_pi_iff

end Fintype

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.CategoryTheory.Limits.Preserves.Shapes.SingleObj

/-!
# Linear functors and invariants: the order as a `Nat.card`

Tau Ceti's `CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit` says that an
additive `k`-linear functor preserves limits of shape `SingleObj G`, that is, commutes with the
invariants of an action of `G`, for a group `G` with a `Fintype` instance whose order
`Fintype.card G` is a unit of `k`. This file states the same for a `Finite` group, with the order
written `Nat.card G` (`CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit_natCard`).

This form needs no `Fintype` instance, which suits a group such as a product `∀ i, G i` of finite
groups over a finite index type: Tau Ceti's `TauCeti.isUnit_natCard_pi_iff` says that its order
is a unit as soon as the order of every factor is.

## Main results

* `CategoryTheory.Limits.SingleObj.preservesLimitsOfShape_of_isUnit_natCard`: an additive
  `k`-linear functor preserves limits of shape `SingleObj G` for a finite group `G` with
  `Nat.card G` a unit of `k`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.G, Proposition 3G.1, for the averaging argument behind Tau Ceti's result.
-/

public section

namespace CategoryTheory.Limits.SingleObj

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  {k : Type*} [CommRing k] [Linear k C] [Linear k D]
  {G : Type*} [Group G] [Finite G]

/-- **Linear functors commute with invariants.** For a finite group `G` whose order `Nat.card G`
is a unit of `k`, every additive `k`-linear functor preserves limits of shape `SingleObj G`: it
sends the invariants of an action of `G` to the invariants of the induced action. -/
theorem preservesLimitsOfShape_of_isUnit_natCard (hG : IsUnit (Nat.card G : k)) (F : C ⥤ D)
    [F.Additive] [F.Linear k] : PreservesLimitsOfShape (SingleObj G) F :=
  let := Fintype.ofFinite G
  preservesLimitsOfShape_of_isUnit (Nat.card_eq_fintype_card (α := G) ▸ hG) F

end CategoryTheory.Limits.SingleObj

end

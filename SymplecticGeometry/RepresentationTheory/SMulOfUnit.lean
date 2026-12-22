/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Scalar units as self-equivalences of a representation

For a representation `ρ` of a monoid `G` over a commutative semiring `A`, multiplication by a unit
`u` of `A` commutes with every `ρ g`, so `LinearEquiv.smulOfUnit u` is an equivalence of `ρ` with
itself: `Representation.Equiv.smulOfUnit`.
-/

public section

namespace Representation.Equiv

variable {A G V : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid V] [Module A V]
  (ρ : Representation A G V) (u : Aˣ)

/-- Multiplication by a unit `u` of the scalar ring, `v ↦ u • v`, as an equivalence of the
representation `ρ` with itself. -/
def smulOfUnit : ρ.Equiv ρ :=
  .mk (LinearEquiv.smulOfUnit u) fun g ↦ by
    ext v
    simp [LinearEquiv.smulOfUnit_apply]

@[simp]
theorem toLinearEquiv_smulOfUnit : (smulOfUnit ρ u).toLinearEquiv = LinearEquiv.smulOfUnit u :=
  (rfl)

@[simp]
theorem smulOfUnit_apply (v : V) : smulOfUnit ρ u v = u • v :=
  (rfl)

end Representation.Equiv

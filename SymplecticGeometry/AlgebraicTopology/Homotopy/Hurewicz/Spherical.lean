/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Spherical

/-!
# The Hurewicz homomorphism into the spherical classes

Tau Ceti's integral Hurewicz homomorphism `HomotopyGroup.hurewiczIntHom X x n` takes its values
in the subgroup `TauCeti.sphericalClasses X n` of `Hₙ₊₁(X; ℤ)`
(`TauCeti.hurewiczIntHom_mem_sphericalClasses`). This file packages it as a homomorphism into
that subgroup.

## Main definitions

* `SymplecticGeometry.hurewiczSphericalHom x n`: the Hurewicz homomorphism
  `πₙ₊₁(X, x) → TauCeti.sphericalClasses X n`.
-/

public section

noncomputable section

open HomotopyGroup TauCeti

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-- The **Hurewicz homomorphism into the spherical classes**: the integral Hurewicz homomorphism
`πₙ₊₁(X, x) → Hₙ₊₁(X; ℤ)` at `x`, with values in the subgroup `TauCeti.sphericalClasses X n`. -/
def hurewiczSphericalHom (x : X) (n : ℕ) :
    Additive (HomotopyGroup (Fin (n + 1)) X x) →+ sphericalClasses X n :=
  (hurewiczIntHom X x n).codRestrict _ (hurewiczIntHom_mem_sphericalClasses x)

@[simp]
theorem coe_hurewiczSphericalHom (x : X) (n : ℕ)
    (a : Additive (HomotopyGroup (Fin (n + 1)) X x)) :
    (hurewiczSphericalHom x n a : _) = hurewiczIntHom X x n a :=
  (rfl)

end SymplecticGeometry

end

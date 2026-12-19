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

## Main results

* `SymplecticGeometry.hurewiczSphericalHom_homotopyGroupTransport`: the spherical class of a
  sphere does not change when its base point moves along a path, by Tau Ceti's
  `HomotopyGroup.hurewiczIntHom_homotopyGroupTransport`.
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

/-- **The Hurewicz class does not depend on the base point**: moving the base point of a sphere
along a path `γ` does not change its spherical class. -/
@[simp]
theorem hurewiczSphericalHom_homotopyGroupTransport {x y : X} (γ : Path x y) {n : ℕ}
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    hurewiczSphericalHom y n (Additive.ofMul (homotopyGroupTransport γ a)) =
      hurewiczSphericalHom x n (Additive.ofMul a) :=
  Subtype.ext (by rw [coe_hurewiczSphericalHom, coe_hurewiczSphericalHom,
    hurewiczIntHom_homotopyGroupTransport])

end SymplecticGeometry

end

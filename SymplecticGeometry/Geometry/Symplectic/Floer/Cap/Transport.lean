/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport

/-!
# Hurewicz classes of raw caps carried along a free homotopy of loops

Tau Ceti carries a raw cap `D` of a based loop `γ₀` along a free homotopy of loops `F` from `γ₀`
to `γ₁` (`TauCeti.Floer.RawCap.transportAlong`). Two raw caps of the same loop differ by an
element of `π₂`, and this file studies the image of such differences under the Hurewicz
homomorphism `hurewiczIntHom` to `H₂(X; ℤ)`.

## Main results

* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_transportAlong`: carrying two raw caps
  along `F` does not change the Hurewicz class of their difference.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_vsub_eq`: for a free homotopy `F` from a
  based loop to itself, the Hurewicz class of `transportAlong F D -ᵥ D` is the same for every raw
  cap `D`.
* `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_trans_vsub`: that class for `F.trans G` is
  the sum of the classes for `F` and for `G`.

## Proof

Tau Ceti's `TauCeti.Floer.RawCap.transportAlong_vsub_transportAlong` writes the difference of two
carried caps as the difference of the caps moved along the seam of `F`, a change of base point
that the Hurewicz homomorphism does not see (`HomotopyGroup.hurewiczIntHom_homotopyGroupTransport`).
For a self-homotopy, independence of the cap follows by splitting differences of caps, and
additivity follows from `TauCeti.Floer.RawCap.transportAlong_trans`, splitting the difference at
`transportAlong F D`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1
-/

public section

open ContinuousMap HomotopyGroup
open scoped Topology.Homotopy

namespace TauCeti.Floer.RawCap

variable {X : Type} [TopologicalSpace X]

/-- **Carrying two raw caps does not change the Hurewicz class of their difference.** Let `F` be
a free homotopy of loops from a based loop `γ₀` at `x` to a based loop `γ₁` at `y`, and `D'`, `D`
two raw caps of `γ₀`. Then the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong F D' -ᵥ transportAlong F D` is that of `D' -ᵥ D`. -/
theorem hurewiczIntHom_transportAlong_vsub_transportAlong {x y : X} {γ₀ : Ω X x} {γ₁ : Ω X y}
    (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (D' D : RawCap γ₀) :
    hurewiczIntHom X y 1 (transportAlong F D' -ᵥ transportAlong F D) =
      hurewiczIntHom X x 1 (D' -ᵥ D) := by
  rw [transportAlong_vsub_transportAlong, hurewiczIntHom_homotopyGroupTransport, ofMul_toMul]

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy does not depend on the
cap.** Let `F` be a free homotopy of loops from a based loop `γ` at `m` to itself, and `D`, `D'`
two raw caps of `γ`. Then the Hurewicz classes in `H₂(X; ℤ)` of `transportAlong F D -ᵥ D` and of
`transportAlong F D' -ᵥ D'` agree. -/
theorem hurewiczIntHom_transportAlong_vsub_eq {m : X} {γ : Ω X m}
    (F : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D D' : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D' -ᵥ D') := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  have hc := vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) (P := RawCap γ)
  rw [← hc (transportAlong F D') (transportAlong F D) D', ← hc (transportAlong F D) D D',
    map_add, map_add, hurewiczIntHom_transportAlong_vsub_transportAlong, add_left_comm,
    ← map_add, hc, vsub_self, map_zero, add_zero]

/-- **The Hurewicz class of carrying a raw cap along a self-homotopy is additive under
concatenation.** Let `F` and `G` be free homotopies of loops from a based loop `γ` at `m` to
itself, and `D` a raw cap of `γ`. Then the Hurewicz class in `H₂(X; ℤ)` of
`transportAlong (F.trans G) D -ᵥ D` is the sum of those of `transportAlong F D -ᵥ D` and of
`transportAlong G D -ᵥ D`. -/
theorem hurewiczIntHom_transportAlong_trans_vsub {m : X} {γ : Ω X m}
    (F G : HomotopyWith γ.toContinuousMap γ.toContinuousMap fun g ↦ g 0 = g 1)
    (D : RawCap γ) :
    hurewiczIntHom X m 1 (transportAlong (F.trans G) D -ᵥ D) =
      hurewiczIntHom X m 1 (transportAlong F D -ᵥ D) +
        hurewiczIntHom X m 1 (transportAlong G D -ᵥ D) := by
  have : Nonempty (RawCap γ) := ⟨D⟩
  rw [transportAlong_trans, ← vsub_add_vsub_cancel (G := Additive (HomotopyGroup (Fin 2) X m)) _
    (transportAlong F D) D, map_add, hurewiczIntHom_transportAlong_vsub_eq G (transportAlong F D) D]
  exact add_comm _ _

end TauCeti.Floer.RawCap

end

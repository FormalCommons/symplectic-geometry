/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.EulerClass
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Power

/-!
# Euler classes of the line bundles of weight `k` of a principal circle bundle

For a principal `Circle`-bundle `P → B` and an integer `k`, the complex line bundle
`SymplecticGeometry.PowerBundle P k` of weight `k`, defined in
`SymplecticGeometry/Topology/VectorBundle/Associated/Circle/Power.lean`, is Tau Ceti's associated
bundle of the line of the character `z ↦ zᵏ` of `Circle`. Its Euler class
(`TauCeti.complexEulerClass`) is therefore Tau Ceti's
`TauCeti.PrincipalBundle.characterFirstChernClass` of that character
(`TauCeti.PrincipalBundle.complexEulerClass_associatedBundle_characterLine`), and since the first
Chern class of a character is additive in the character
(`TauCeti.PrincipalBundle.characterFirstChernClass_zpow`), the Euler class of weight `k` is `k`
times that of weight one, over every base. Only the topology of `P` is used.

For the unitary frames of a Hermitian line bundle `V`, the bundle of weight one is identified with
`V`, and its Euler class with that of `V`, in
`SymplecticGeometry/Geometry/Symplectic/AsymptoticallyHolomorphic/Power/Basic.lean`.

## Main results

* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_zsmul`:
  `e(PowerBundle P k) = k • e(PowerBundle P 1)`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of the prequantum line bundle).
-/

public section

open Bundle TauCeti

namespace SymplecticGeometry

namespace PowerBundle

variable {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace Circle P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle Circle P] [∀ b, MulAction Circleᵐᵒᵖ (P b)] [PrincipalBundle Circle P]

/-- The Euler class of `PowerBundle P k` is `k` times that of `PowerBundle P 1`. -/
theorem complexEulerClass_eq_zsmul (k : ℤ) :
    complexEulerClass (r := 0) (𝕃 k) (PowerBundle P k) (CharacterLine.finrank_eq_one _) =
      k • complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
        (CharacterLine.finrank_eq_one _) := by
  rw [PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    PrincipalBundle.complexEulerClass_associatedBundle_characterLine,
    PrincipalBundle.characterFirstChernClass_zpow, zpow_one]

end PowerBundle

end SymplecticGeometry

end

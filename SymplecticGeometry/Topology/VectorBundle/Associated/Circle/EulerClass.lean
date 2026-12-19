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

Write `e = e(PowerBundle P 1)`, a class of degree two with values in `ULift ℤ`, and `e ⌣ e` for
its cup square (the cup product of `TauCeti.complexEulerClass_prod`). By that Whitney formula and
the first result, the cup product being bilinear, the Euler class of the rank-two complex bundle
`PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2 • (e ⌣ e)`, again over every base.

For the unitary frames of a Hermitian line bundle `V`, the bundle of weight one is identified with
`V`, and its Euler class with that of `V`, in
`SymplecticGeometry/Geometry/Symplectic/AsymptoticallyHolomorphic/Power/Basic.lean`.

## Main results

* `SymplecticGeometry.PowerBundle.complexEulerClass_eq_zsmul`:
  `e(PowerBundle P k) = k • e(PowerBundle P 1)`.
* `SymplecticGeometry.PowerBundle.complexEulerClass_prod_self`:
  `e(PowerBundle P k ×ᵇ PowerBundle P k) = k ^ 2 • (e(PowerBundle P 1) ⌣ e(PowerBundle P 1))`.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
  (the powers of the prequantum line bundle).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §9 and §14 (the Whitney formula).
-/

public section

open Bundle CategoryTheory Module TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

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

/-- **The Euler class of the bundle of pairs.** The Euler class of the
rank-two complex bundle `PowerBundle P k ×ᵇ PowerBundle P k` is `k ^ 2` times the cup square of
the Euler class of `PowerBundle P 1`. -/
theorem complexEulerClass_prod_self (k : ℤ) :
    complexEulerClass (r := 1) (𝕃 k × 𝕃 k)
        (PowerBundle P k ×ᵇ PowerBundle P k)
        (by rw [finrank_prod, CharacterLine.finrank_eq_one]) =
      k ^ 2 • (TopCat.of B).singularCup ℤ
        (ModuleCat.uliftTensorSelfIso ℤ).inv (ModuleCat.uliftTensorSelfIso ℤ).hom 2 2 4 rfl
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _))
        (complexEulerClass (r := 0) (𝕃 1) (PowerBundle P 1)
          (CharacterLine.finrank_eq_one _)) := by
  rw [complexEulerClass_prod (CharacterLine.finrank_eq_one _) (CharacterLine.finrank_eq_one _),
    complexEulerClass_eq_zsmul, map_zsmul, map_zsmul, ← LinearMap.evalAddMonoidHom_apply,
    map_zsmul, LinearMap.evalAddMonoidHom_apply, smul_smul, ← sq]

end PowerBundle

end SymplecticGeometry

end

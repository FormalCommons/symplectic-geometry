/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Basic
public import TauCeti.Topology.Algebra.MulAction.ULift

/-!
# The degree of the orbit cycle of the unit circle

The singular cycle `SymplecticGeometry.orbitCycle` of the orbit of the point `1` of the unit
circle `ULift Circle`, acting on itself, with coefficients in the ring `ULift ℤ`, has a class in
`H₁(ULift Circle; ULift ℤ)`, and `Circle.uliftSingularHomologyOneIso` reads that class as an
integer. This file packages that integer as an additive map of the orientation module of the model
circle, so that its value at `-w` is the negative of its value at `w` (`map_neg`).

## Main definitions

* `SymplecticGeometry.orbitCycleDegree`: the degree of the orbit cycle of `w`, additive in `w`,
  unfolded by `SymplecticGeometry.orbitCycleDegree_apply`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.A, `H₁` and loops.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti HomologicalComplex AlgebraicTopology

namespace SymplecticGeometry

open PLCell

/-- **The degree of the orbit cycle.** For `w` in the orientation module of the model circle, the
integer that `Circle.uliftSingularHomologyOneIso` assigns to the class in
`H₁(ULift Circle; ULift ℤ)` of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle
through the point `1`, with coefficients in the ring `ULift ℤ`. It is additive in `w`. -/
def orbitCycleDegree : circle.orientation ⊤ →+ ℤ :=
  (AddEquiv.ulift (α := ℤ)).toAddMonoidHom.comp <|
    (Circle.uliftSingularHomologyOneIso.{u}
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom.hom.toAddMonoidHom.comp <|
      (((singularChains (ULift.{u} ℤ)).obj
        (TopCat.of (ULift.{u} Circle))).homologyπ 1).hom.toAddMonoidHom.comp <|
        AddMonoidHom.mk' (fun w ↦
          moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w))
          fun _ _ ↦ moduleCat_iCycles_injective _ _
            (by simp only [map_add, iCycles_moduleCatCyclesMk])

/-- `orbitCycleDegree w` is the integer that `Circle.uliftSingularHomologyOneIso` assigns to the
class of the orbit cycle `orbitCycle _ (ULift ℤ) 1 w` of the unit circle. -/
theorem orbitCycleDegree_apply (w : circle.orientation ⊤) :
    orbitCycleDegree.{u} w =
      ((Circle.uliftSingularHomologyOneIso.{u} (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
          (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
            (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
            (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)))).down :=
  (rfl)

end SymplecticGeometry

end

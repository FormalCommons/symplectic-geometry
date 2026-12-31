/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.FundamentalChainClass

/-!
# The generator of the model circle with the class of the complex orientation

The orientation module `PLCell.circle.orientation ⊤` of the model circle is free of rank one,
with the standard generator `PLCell.circleOrientation`, the `1`-cycle `[0,1] + [1,2] - [0,2]`.
The cone model of equivariant chains fixes one of its two generators for the fibre circles of a
circle pair: `circleChains.complexCircleOrientation`, defined explicitly as
`-PLCell.circleOrientation`.

The sign is chosen so that the generator has the class of the complex orientation of the circle:
the class in `H₁(Circle; ULift ℤ)` of the singular cycle of the orbit of `1` under the action of
`Circle` on itself, taken with this generator, is the generator
`(Circle.singularHomologyOneIso _).inv` of Tau Ceti, which is the complex orientation
(`Circle.singularHomologyOneIso_inv_eq_complexOrientation`). This is the negative of
`liftCycles_orbitCycle_one_circleOrientation`, since `orbitCycle` is additive in the
orientation.

This is a statement about classes in homology, not about the direction of a path. As a path,
`complexCircleOrientation` runs clockwise, in the decreasing direction of `AddCircle 1`, and
`PLCell.circleOrientation` counterclockwise. Under Tau Ceti's sign convention the generator of
`H₁(Circle)` for `Complex.orientation` is minus the class of the counterclockwise loop
`Circle.expLoop` (`Circle.ιHomology₁_simplex₁_expLoop`), so the clockwise generator is the one
with its class.

## Main definitions

* `SymplecticGeometry.circleChains.complexCircleOrientation`: the generator
  `-PLCell.circleOrientation` of the orientation module of the model circle.

## Main results

* `SymplecticGeometry.circleChains.liftCycles_orbitCycle_one_complexCircleOrientation`: the class
  of the orbit cycle of `1` with this generator is `(Circle.singularHomologyOneIso _).inv`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §2.A, `H₁` and loops.
-/

public section

namespace SymplecticGeometry.circleChains

open CategoryTheory TauCeti HomologicalComplex PLCell

/-- The generator of the orientation module of the model circle whose orbit cycle has the class of
the complex orientation of the circle: the negative `[0,2] - [0,1] - [1,2]` of the standard
generator `PLCell.circleOrientation`. As a path it runs clockwise, in the decreasing direction of
`AddCircle 1`; its class is Tau Ceti's oriented generator, which is minus the class of the
counterclockwise loop `Circle.expLoop` (`Circle.ιHomology₁_simplex₁_expLoop`). -/
noncomputable def complexCircleOrientation : circle.orientation ⊤ :=
  -circleOrientation

theorem complexCircleOrientation_def : complexCircleOrientation = -circleOrientation :=
  (rfl)

@[simp]
theorem neg_complexCircleOrientation : -complexCircleOrientation = circleOrientation := by
  rw [complexCircleOrientation_def, neg_neg]

/-- **The generator has the class of the complex orientation.** The singular cycle
`orbitCycle (TopCat.of Circle) (ULift ℤ) 1 complexCircleOrientation` of the orbit of `1` under
the action of `Circle` on itself has class `(Circle.singularHomologyOneIso _).inv` in
`H₁(Circle; ULift ℤ)`, the complex orientation of the circle. Here the class is the composite of
the map `a ↦ a • x` from the coefficients to the cycles with the projection to homology. -/
theorem liftCycles_orbitCycle_one_complexCircleOrientation :
    ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).liftCycles
        (ConcreteCategory.ofHom (C := ModuleCat (ULift.{0} ℤ)) (X := ModuleCat.of _ (ULift.{0} ℤ))
          (Y := ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (LinearMap.toSpanSingleton (ULift.{0} ℤ)
          (((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
          (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 complexCircleOrientation)))
        0 (by simp) (by
          refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
          rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply]
          exact singularChains_d_orbitCycle 1 complexCircleOrientation) ≫
      ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).homologyπ 1 =
    (Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).inv := by
  refine Eq.trans ?_ ((Preadditive.neg_comp _ _).trans
    (neg_eq_iff_eq_neg.mpr liftCycles_orbitCycle_one_circleOrientation))
  have hk : ConcreteCategory.ofHom (C := ModuleCat (ULift.{0} ℤ))
      (X := ModuleCat.of _ (ULift.{0} ℤ))
      (Y := ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
      (LinearMap.toSpanSingleton (ULift.{0} ℤ)
        (((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
        (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 complexCircleOrientation)) =
      -ConcreteCategory.ofHom (C := ModuleCat (ULift.{0} ℤ))
      (X := ModuleCat.of _ (ULift.{0} ℤ))
      (Y := ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
      (LinearMap.toSpanSingleton (ULift.{0} ℤ)
        (((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).X 1)
        (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 circleOrientation)) := by
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    rw [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one, LinearMap.toSpanSingleton_apply_one,
      complexCircleOrientation_def, map_neg]
  congr 1
  rw [← cancel_mono (iCycles _ 1), Preadditive.neg_comp, liftCycles_i, liftCycles_i, hk]

end SymplecticGeometry.circleChains

end

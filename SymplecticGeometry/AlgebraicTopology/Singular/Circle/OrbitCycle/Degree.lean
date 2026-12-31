/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.OrbitCycle.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Basic
public import TauCeti.Topology.Algebra.MulAction.ULift
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.FundamentalChainClass
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.MapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.Circle.ULift.Comparison

/-!
# The degree of the orbit cycle of the unit circle

The singular cycle `SymplecticGeometry.orbitCycle` of the orbit of the point `1` of the unit
circle `ULift Circle`, acting on itself, with coefficients in the ring `ULift ℤ`, has a class in
`H₁(ULift Circle; ULift ℤ)`, and `Circle.uliftSingularHomologyOneIso` reads that class as an
integer. This file packages that integer as an additive map of the orientation module of the model
circle, so that its value at `-w` is the negative of its value at `w` (`map_neg`).

It also compares the orbit cycles of the unit circle in universes `u` and `0` at the level of
chains: the first is the image of the second under the change of universe and of coefficients
`TopCat.uliftIntCastChainsHom`, followed by the identification `TopCat.uliftFunctorObjULiftIso`
of the lift of `ULift.{0} Circle` with `ULift.{u} Circle`. This follows from
`SymplecticGeometry.orbitCycle_ulift_int_apply`, which removes the change of coefficients in
universe `0`, the naturality `TopCat.singularChains_map_f_uliftIntCastChainsHom` of the change of
universe, and a comparison of the two orbit maps at each point.

On homology, this shows that the degree of the orbit cycle is the same in every universe. The
class of the change of universe of a cycle is given by
`TopCat.homologyπ_moduleCatCyclesMk_uliftIntCastChainsHom`, through
`TopCat.uliftSingularHomologyIso` and a change of coefficients; the identifications of `H₁` of
the circle are compared across universes by
`Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom`, and the change of coefficients is
moved past them by `Circle.uliftSingularHomologyOneIso_hom_restrictScalars_naturality`.

## Main definitions

* `SymplecticGeometry.orbitCycleDegree`: the degree of the orbit cycle of `w`, additive in `w`,
  unfolded by `SymplecticGeometry.orbitCycleDegree_apply`.

## Main results

* `SymplecticGeometry.orbitCycle_uliftCircle_one_eq_map`: the orbit cycle of the unit circle in
  universe `u` as the change of universe of that in universe `0`.
* `SymplecticGeometry.orbitCycleDegree_ulift`: the degree of the orbit cycle is the same in every
  universe.
* `SymplecticGeometry.orbitCycleDegree_circleOrientation`: in every universe, the degree of the
  standard generator `SymplecticGeometry.PLCell.circleOrientation` is `-1`, and that of its
  negative is `1` (`SymplecticGeometry.orbitCycleDegree_neg_circleOrientation`).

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

/-- The orbit cycle of the point `1` of the unit circle `ULift.{u} Circle` acting on itself, with
coefficients in `ULift.{u} ℤ`, is the orbit cycle in universe `0`, with its universe and
coefficients changed by `TopCat.uliftIntCastChainsHom` and pushed forward along the
identification `TopCat.uliftFunctorObjULiftIso` of the lift of `ULift.{0} Circle` with
`ULift.{u} Circle`. -/
theorem orbitCycle_uliftCircle_one_eq_map (w : circle.orientation ⊤) :
    orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w =
      ((singularChains (ULift.{u} ℤ)).map (TopCat.uliftFunctorObjULiftIso.{0, 0, u} Circle).hom).f
        1 (TopCat.uliftIntCastChainsHom.{0, u} (ULift.{u} ℤ) (TopCat.of (ULift.{0} Circle)) 1
          (orbitCycle (TopCat.of (ULift.{0} Circle)) (ULift.{0} ℤ) ⟨1⟩ w)) := by
  rw [orbitCycle_ulift_int_apply, orbitCycle_apply,
    ← TopCat.singularChains_map_f_uliftIntCastChainsHom, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, ← Functor.map_comp]
  congr 4
  -- The orbit map of `⟨1⟩` in universe `u` is the lift of the one in universe `0`, followed by
  -- `TopCat.uliftFunctorObjULiftIso`; compare them at each point.
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [circleOrbitMap_apply, ConcreteCategory.comp_apply, TopCat.uliftFunctorObjULiftIso_hom_apply]
  -- Both sides are `AddCircle.toCircle x.down • 1`: on the right, `TopCat.uliftFunctor.map` acts by
  -- `ULift.map` and `TopCat.uliftFunctorObjHomeo` is `ULift.up`. Mathlib gives no lemma for either
  -- on a point not written through `TopCat.uliftFunctorObjHomeo`, and the library has no
  -- evaluation lemma for `circleOrbitMap` at such a point yet (#32754).
  rfl

/-- **The degree of the orbit cycle does not depend on the universe.** For `w` in the orientation
module of the model circle, the degree of the orbit cycle of `w` in `ULift.{u} Circle`, with
coefficients in `ULift.{u} ℤ`, is its degree in `ULift.{0} Circle`, with coefficients in
`ULift.{0} ℤ`. -/
theorem orbitCycleDegree_ulift (w : circle.orientation ⊤) :
    orbitCycleDegree.{u} w = orbitCycleDegree.{0} w := by
  set X := TopCat.of (ULift.{0} Circle)
  set φ := (TopCat.uliftFunctorObjULiftIso.{0, 0, u} Circle).hom
  set c := orbitCycle X (ULift.{0} ℤ) ⟨1⟩ w
  set z := ((singularChains (ULift.{0} ℤ)).obj X).homologyπ 1
    (moduleCatCyclesMk _ (n := 1) c 0 (ChainComplex.next_nat_succ 0)
      (singularChains_d_orbitCycle _ w))
  have hd : ((singularChains (ULift.{u} ℤ)).obj (TopCat.uliftFunctor.{u}.obj X)).d 1 0
      (TopCat.uliftIntCastChainsHom.{0, u} (ULift.{u} ℤ) X 1 c) = 0 := by
    rw [TopCat.singularChains_d_uliftIntCastChainsHom, singularChains_d_orbitCycle, map_zero]
  -- The class of the orbit cycle in universe `u` is the image under `φ` of the class of the
  -- change of universe and coefficients of the orbit cycle in universe `0`.
  have hc : ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle))).homologyπ 1
      (moduleCatCyclesMk ((singularChains (ULift.{u} ℤ)).obj (TopCat.of (ULift.{u} Circle)))
        (n := 1) (orbitCycle (TopCat.of (ULift.{u} Circle)) (ULift.{u} ℤ) ⟨1⟩ w) 0
        (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ w)) =
      homologyMap ((singularChains (ULift.{u} ℤ)).map φ) 1
        (((singularChains (ULift.{u} ℤ)).obj (TopCat.uliftFunctor.{u}.obj X)).homologyπ 1
          (moduleCatCyclesMk _ (TopCat.uliftIntCastChainsHom.{0, u} (ULift.{u} ℤ) X 1 c) 0
            (ChainComplex.next_nat_succ 0) hd)) := by
    rw [homologyMap_homologyπ_moduleCatCyclesMk]
    congr 2
    exact orbitCycle_uliftCircle_one_eq_map w
  -- On homology: the comparison of the identifications of `H₁` of the circle across universes,
  -- moved past the change of coefficients along `ULift.{0} ℤ →+* ULift.{u} ℤ`.
  have hmor : (X.uliftSingularHomologyIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)) 1).hom ≫
      SSet.restrictScalarsHomologyMap (ULift.intCastRingHom (ULift.{u} ℤ))
        (ModuleCat.uliftIntCastToRestrictScalars.{0, u} (ULift.{u} ℤ))
        (TopCat.toSSet.obj (TopCat.uliftFunctor.{u}.obj X)) 1 ≫
      (ModuleCat.restrictScalars (ULift.intCastRingHom (ULift.{u} ℤ))).map
        (SSet.homologyMap (TopCat.toSSet.map φ) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) 1) ≫
      (ModuleCat.restrictScalars (ULift.intCastRingHom (ULift.{u} ℤ))).map
          (Circle.uliftSingularHomologyOneIso.{u}
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).hom =
      (ModuleCat.uliftFunctor.{u} (ULift.{0} ℤ)).map
          (Circle.uliftSingularHomologyOneIso.{0}
            (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).hom ≫
        ModuleCat.uliftIntCastToRestrictScalars.{0, u} (ULift.{u} ℤ) := by
    rw [Circle.uliftFunctor_map_uliftSingularHomologyOneIso_hom,
      ← SSet.restrictScalarsHomologyMap_naturality_assoc,
      Circle.uliftSingularHomologyOneIso_hom_restrictScalars_naturality]
    -- The two sides differ only in which of the two definitionally equal forms of singular
    -- homology types the composite after `SSet.homologyMap`.
    rfl
  rw [orbitCycleDegree_apply, orbitCycleDegree_apply, hc,
    TopCat.homologyπ_moduleCatCyclesMk_uliftIntCastChainsHom]
  -- `hmor` applied to `ULift.up z`; its left side meets the goal's by unification, as
  -- `homologyMap` of `singularChains` and `SSet.homologyMap` agree by unfolding `Functor.obj`.
  refine (congrArg ULift.down (ConcreteCategory.congr_hom hmor (ULift.up z))).trans
    ((congrArg ULift.down
      (ModuleCat.uliftIntCastToRestrictScalars_apply.{0, u} (ULift.{u} ℤ) _)).trans ?_)
  rw [ULift.down_intCast]
  exact congrArg (fun x : ULift.{u} (ULift.{0} ℤ) ↦ x.down.down)
    (ModuleCat.uliftFunctor_map_up (Circle.uliftSingularHomologyOneIso.{0} _).hom z)

/-- **The degree of the orbit cycle of the standard generator.** In every universe, the orbit
cycle of the standard generator `PLCell.circleOrientation` of the model circle has degree `-1`:
its class in `H₁(ULift Circle; ULift ℤ)` is minus the generator that
`Circle.uliftSingularHomologyOneIso` fixes. -/
@[simp]
theorem orbitCycleDegree_circleOrientation : orbitCycleDegree.{u} circleOrientation = -1 := by
  -- By `orbitCycleDegree_ulift` it suffices to work in universe `0`, where this is
  -- `liftCycles_orbitCycle_one_circleOrientation`, carried from `Circle` to `ULift Circle` along
  -- `Homeomorph.ulift` (`Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso`).
  rw [orbitCycleDegree_ulift]
  set e : TopCat.of (ULift.{0} Circle) ≅ TopCat.of Circle := TopCat.isoOfHomeo Homeomorph.ulift
  have key : (Circle.uliftSingularHomologyOneIso.{0}
      (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).hom =
      ((singularHomologyFunctor (ModuleCat (ULift.{0} ℤ)) 1).obj
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).map e.hom ≫
        (Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).hom := by
    rw [Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  -- `ULift.down` is equivariant, so it carries the orbit cycle of `⟨1⟩` to that of `1`.
  have hmap := singularChains_map_orbitCycle (R := ULift.{0} ℤ) e.hom (fun _ _ ↦ rfl) ⟨1⟩
    circleOrientation
  have hc := ConcreteCategory.congr_hom liftCycles_orbitCycle_one_circleOrientation (1 : ULift ℤ)
  have h1 : ((singularHomologyFunctor (ModuleCat (ULift.{0} ℤ)) 1).obj
        (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).map e.hom
      (((singularChains (ULift.{0} ℤ)).obj (TopCat.of (ULift.{0} Circle))).homologyπ 1
        (moduleCatCyclesMk ((singularChains (ULift.{0} ℤ)).obj (TopCat.of (ULift.{0} Circle)))
          (n := 1) (orbitCycle (TopCat.of (ULift.{0} Circle)) (ULift.{0} ℤ) ⟨1⟩ circleOrientation)
          0 (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ _))) =
      ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).homologyπ 1
        (moduleCatCyclesMk ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle))
          (n := 1) (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 circleOrientation)
          0 (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ _)) := by
    rw [singularHomologyFunctor_obj_map_eq_homologyMap]
    refine (homologyMap_homologyπ_moduleCatCyclesMk _ _ _ _ _).trans ?_
    -- The two cycles agree by `hmap`, which `congr` uses.
    congr 2
  have h2 : ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle)).homologyπ 1
        (moduleCatCyclesMk ((singularChains (ULift.{0} ℤ)).obj (TopCat.of Circle))
          (n := 1) (orbitCycle (TopCat.of Circle) (ULift.{0} ℤ) 1 circleOrientation)
          0 (ChainComplex.next_nat_succ 0) (singularChains_d_orbitCycle _ _)) =
      (-(Circle.singularHomologyOneIso (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ))).inv) 1 := by
    refine Eq.trans ?_ hc
    rw [ConcreteCategory.comp_apply]
    congr 1
    apply moduleCat_iCycles_injective
    rw [iCycles_moduleCatCyclesMk, ← ConcreteCategory.comp_apply, liftCycles_i,
      ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
  rw [orbitCycleDegree_apply]
  refine (congrArg ULift.down ((ConcreteCategory.congr_hom key _).trans
    ((ConcreteCategory.comp_apply _ _ _).trans (congrArg _ (h1.trans h2))))).trans ?_
  simp

/-- In every universe, the orbit cycle of the negative of the standard generator
`PLCell.circleOrientation` of the model circle has degree `1`. -/
theorem orbitCycleDegree_neg_circleOrientation :
    orbitCycleDegree.{u} (-circleOrientation) = 1 := by
  rw [map_neg, orbitCycleDegree_circleOrientation, neg_neg]

end SymplecticGeometry

end

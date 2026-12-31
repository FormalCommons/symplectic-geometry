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

## Main results

* `SymplecticGeometry.orbitCycleDegree_circleOrientation`: in universe `0`, the degree of the
  standard generator `SymplecticGeometry.PLCell.circleOrientation` is `-1`.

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

/-- **The degree of the orbit cycle of the standard generator.** In universe `0`, the orbit
cycle of the standard generator `PLCell.circleOrientation` of the model circle has degree `-1`:
its class in `H₁(ULift Circle; ULift ℤ)` is minus the generator that
`Circle.uliftSingularHomologyOneIso` fixes. This is
`liftCycles_orbitCycle_one_circleOrientation`, carried from `Circle` to `ULift Circle` along
`Homeomorph.ulift` (`Circle.singularHomologyOneIso_eq_uliftSingularHomologyOneIso`). -/
theorem orbitCycleDegree_circleOrientation : orbitCycleDegree.{0} circleOrientation = -1 := by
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

end SymplecticGeometry

end

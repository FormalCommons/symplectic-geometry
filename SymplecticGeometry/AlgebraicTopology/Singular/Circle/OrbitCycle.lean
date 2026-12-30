/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.Singular.IntCastULift
public import SymplecticGeometry.AlgebraicTopology.Singular.PointChains

/-!
# The singular cycle of an orbit of the circle

Let `Y` be a space with a continuous action of `Circle`, `v` a point of `Y` and `R` a ring in the
universe of `Y`. The model circle `SymplecticGeometry.PLCell.circle`, which is `AddCircle 1`
triangulated by the boundary of the standard `2`-simplex, has a fundamental singular chain
`PLCell.circle.fundamentalSingularChain ⊤ w` for each `w` in the orientation module of its single
stratum; it has coefficients in `ULift ℤ` and lives in universe `0`. Moving its coefficients to
`R` and the space to the universe of `Y` (`TopCat.uliftIntCastChainsHom`), then pushing it forward
along the orbit map `u ↦ AddCircle.toCircle u • v`, gives a singular `1`-chain of `Y` with
coefficients in `R`, `SymplecticGeometry.orbitCycle Y R v w`, additive in `w`.

It is a cycle: the model circle has a single stratum and no stratum below it, so the boundary
formula `SymplecticGeometry.PLCell.d_fundamentalSingularChain` has no terms
(`SymplecticGeometry.PLCell.d_circle_fundamentalSingularChain`), and the change of coefficients
and the pushforward are chain maps. It is natural in continuous equivariant maps.

Its image in a one-point space `P` is a `1`-cycle of `P`; the differential of the singular chains
of `P` from degree `2` to degree `1` is bijective
(`SymplecticGeometry.bijective_pointSingularChains_d`), and
`SymplecticGeometry.orbitCyclePointChain R P w` is the `2`-chain of `P` whose differential it is,
given by a formula: the multiple of the constant `2`-simplex by the coefficient of that image on
the constant `1`-simplex. It does not depend on `Y` or `v`.

## Main declarations

* `SymplecticGeometry.circleOrbitMap v`: the orbit map of `v`, from the universe lift of the model
  circle to `Y`.
* `SymplecticGeometry.orbitCycle Y R v`: the singular `1`-cycle of the orbit of `v`, as an
  additive map of the orientation module of the model circle.
* `SymplecticGeometry.singularChains_d_orbitCycle`: it is a cycle.
* `SymplecticGeometry.singularChains_map_orbitCycle`: naturality in continuous equivariant maps.
* `SymplecticGeometry.orbitCyclePointChain R P`: the `2`-chain of a one-point space `P`, and
  `SymplecticGeometry.singularChains_d_orbitCyclePointChain`: its differential is the image of
  the orbit cycle under any map to `P`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti

namespace SymplecticGeometry

open PLCell

section OrbitMap

variable {Y : TopCat.{u}} [MulAction Circle Y] [ContinuousSMul Circle Y]

/-- The **orbit map** of a point `v` of a space with a continuous action of the circle: the map
`u ↦ AddCircle.toCircle u • v` from the universe lift of the model circle to `Y`. -/
def circleOrbitMap (v : Y) : TopCat.uliftFunctor.{u}.obj (TopCat.of circle) ⟶ Y :=
  TopCat.ofHom ⟨fun u ↦ AddCircle.toCircle u.down • v,
    ((AddCircle.continuous_toCircle.comp continuous_uliftDown).smul continuous_const)⟩

/-- The orbit map of `v` sends `u` to `AddCircle.toCircle u.down • v`. -/
@[simp]
theorem circleOrbitMap_apply (v : Y) (u : TopCat.uliftFunctor.{u}.obj (TopCat.of circle)) :
    circleOrbitMap v u = AddCircle.toCircle u.down • v :=
  (rfl)

/-- The orbit map of `f v`, for a continuous equivariant map `f`, is the orbit map of `v` followed
by `f`. -/
theorem circleOrbitMap_comp {Z : TopCat.{u}} [MulAction Circle Z] [ContinuousSMul Circle Z]
    (f : Y ⟶ Z) (hf : ∀ (g : Circle) (y : Y), f (g • y) = g • f y) (v : Y) :
    circleOrbitMap v ≫ f = circleOrbitMap (f v) := by
  ext u
  simp [hf]

end OrbitMap

variable (Y : TopCat.{u}) [MulAction Circle Y] [ContinuousSMul Circle Y]
  (R : Type u) [Ring R]

/-- The **singular cycle of the orbit** of a point `v` of a space with a continuous action of the
circle: the fundamental singular chain of the model circle with orientation `w`, with its
coefficients moved from `ULift ℤ` to `R` and the space lifted to the universe of `Y`
(`TopCat.uliftIntCastChainsHom`), pushed forward along the orbit map `circleOrbitMap v`.
It is additive in `w`, so `-w` gives its negative (`map_neg`). -/
def orbitCycle (v : Y) : circle.orientation ⊤ →+ ((singularChains R).obj Y).X 1 :=
  (((singularChains R).map (circleOrbitMap v)).f 1).hom.toAddMonoidHom.comp <|
    (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1).comp
      (circle.fundamentalSingularChain ⊤).toAddMonoidHom

variable {Y R}

theorem orbitCycle_apply (v : Y) (w : circle.orientation ⊤) :
    orbitCycle Y R v w = ((singularChains R).map (circleOrbitMap v)).f 1
      (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
        (circle.fundamentalSingularChain ⊤ w)) :=
  (rfl)

/-- The singular chain of the orbit of `v` is a cycle. -/
theorem singularChains_d_orbitCycle (v : Y) (w : circle.orientation ⊤) :
    ((singularChains R).obj Y).d 1 0 (orbitCycle Y R v w) = 0 := by
  rw [orbitCycle_apply, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm,
    ModuleCat.comp_apply, TopCat.singularChains_d_uliftIntCastChainsHom,
    d_circle_fundamentalSingularChain, map_zero, map_zero]

/-- The singular cycle of the orbit is natural in continuous equivariant maps `f : Y ⟶ Z`: the
cycle of the orbit of `f v` is the image under `f` of that of `v`. -/
theorem singularChains_map_orbitCycle {Z : TopCat.{u}} [MulAction Circle Z]
    [ContinuousSMul Circle Z] (f : Y ⟶ Z) (hf : ∀ (g : Circle) (y : Y), f (g • y) = g • f y)
    (v : Y) (w : circle.orientation ⊤) :
    ((singularChains R).map f).f 1 (orbitCycle Y R v w) = orbitCycle Z R (f v) w := by
  rw [orbitCycle_apply, orbitCycle_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    ← Functor.map_comp, circleOrbitMap_comp f hf]

section Point

variable (R) (P : TopCat.{u}) [Unique P]

/-- The singular `2`-chain of a one-point space `P` whose differential is the image of the
singular cycle of an orbit in `P` (`singularChains_d_orbitCyclePointChain`): the constant
`2`-simplex of `P` with coefficient the coefficient, on the constant `1`-simplex, of the image in
`P` of the fundamental singular chain of the model circle with orientation `w`, with its
coefficients moved to `R`. -/
def orbitCyclePointChain : circle.orientation ⊤ →+ ((singularChains R).obj P).X 2 :=
  (pointSingularChainsEquiv R P 2).symm.toAddMonoidHom.comp <|
    (pointSingularChainsEquiv R P 1).toAddMonoidHom.comp <|
      (((singularChains R).map
          (TopCat.ofHom (ContinuousMap.const _ default) :
            TopCat.uliftFunctor.{u}.obj (TopCat.of circle) ⟶ P)).f 1).hom.toAddMonoidHom.comp <|
        (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1).comp
          (circle.fundamentalSingularChain ⊤).toAddMonoidHom

variable {R P}

theorem orbitCyclePointChain_def (w : circle.orientation ⊤) :
    orbitCyclePointChain R P w =
      (pointSingularChainsEquiv R P 2).symm (pointSingularChainsEquiv R P 1
        (((singularChains R).map (TopCat.ofHom (ContinuousMap.const _ default))).f 1
          (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
            (circle.fundamentalSingularChain ⊤ w)))) :=
  (rfl)

/-- The chain `orbitCyclePointChain R P w` is `r` times the constant `2`-simplex of `P`, for `r`
the coefficient on the constant `1`-simplex of the image in `P` of the orbit cycle of any point of
any space with a circle action. -/
theorem orbitCyclePointChain_eq_smul (g : Y ⟶ P) (v : Y) (w : circle.orientation ⊤) :
    orbitCyclePointChain R P w =
      pointSingularChainsEquiv R P 1 (((singularChains R).map g).f 1 (orbitCycle Y R v w)) •
        pointSingularChain R P 2 := by
  have hg : circleOrbitMap v ≫ g = TopCat.ofHom (ContinuousMap.const _ default) := by
    ext; exact Subsingleton.elim _ _
  rw [orbitCyclePointChain_def, orbitCycle_apply, ← ModuleCat.comp_apply,
    ← HomologicalComplex.comp_f, ← Functor.map_comp, hg]
  exact pointSingularChainsEquiv_symm_apply 2 _

/-- The differential of `orbitCyclePointChain R P w` is the image of the singular cycle of the
orbit of `v` under any map `g` to the one-point space `P`. -/
theorem singularChains_d_orbitCyclePointChain (g : Y ⟶ P) (v : Y) (w : circle.orientation ⊤) :
    ((singularChains R).obj P).d 2 1 (orbitCyclePointChain R P w) =
      ((singularChains R).map g).f 1 (orbitCycle Y R v w) := by
  rw [orbitCyclePointChain_eq_smul g v w, pointSingularChains_d_two_one_smul,
    ← eq_smul_pointSingularChain]

end Point

end SymplecticGeometry

end

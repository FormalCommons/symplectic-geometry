/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.Singular.IntCastULift
public import SymplecticGeometry.AlgebraicTopology.Singular.PointChains
public import Mathlib.Topology.Homotopy.TopCat.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Path
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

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

Both chains commute with a change of coefficients along a ring homomorphism `f : R →+* S`
(`SSet.restrictScalarsChainMap` along `ModuleCat.unitToRestrictScalars f`): over `R` they are sent
to the same chains over `S`, since both come from the fundamental chain, which has integral
coefficients.

A path `γ` from `v` to `v'` moves the orbit of `v` to that of `v'`: the map
`(t, u) ↦ AddCircle.toCircle u • γ t` is a homotopy between the two orbit maps
(`SymplecticGeometry.circleOrbitHomotopy`). Mathlib's singular chain homotopy of it
(`TopCat.Homotopy.singularChainComplexFunctorObjMap`), applied to the fundamental chain, is a
`2`-chain `SymplecticGeometry.orbitHomotopyChain R γ w` whose differential is the orbit cycle of
`v` minus that of `v'`, as the fundamental chain is a cycle. If a map `p` from `Y` is constant on
orbits, the image under `p` of that `2`-chain is, up to a boundary, the difference of the images of
`orbitCyclePointChain` under the constant maps at `p v` and `p v'`: the `3`-chain comes from the
chain homotopy of the path `p ∘ γ`, seen as a homotopy between constant maps (Mathlib's
`Path.toHomotopyConst`), and the two chain homotopies are compared by Tau Ceti's
`TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm`.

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
* `SymplecticGeometry.restrictScalarsChainMap_f_orbitCycle` and
  `SymplecticGeometry.restrictScalarsChainMap_f_orbitCyclePointChain`: both commute with a change
  of coefficients along a ring homomorphism.
* `SymplecticGeometry.circleOrbitHomotopy γ` and `SymplecticGeometry.orbitHomotopyChain R γ`: the
  homotopy of orbit maps along a path `γ` and the `2`-chain it sweeps;
  `SymplecticGeometry.singularChains_d_orbitHomotopyChain`: its differential.
* `SymplecticGeometry.exists_singularChains_d_eq_sub_orbitHomotopyChain`: the comparison, up to a
  boundary, with the chains of the point at the two ends of the path.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti
open scoped Simplicial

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

/-- The singular cycle of the orbit commutes with a change of coefficients: the change of
coefficients along a ring homomorphism `f : R →+* S` (`SSet.restrictScalarsChainMap` along
`ModuleCat.unitToRestrictScalars f`) sends the orbit cycle over `R` to the orbit cycle over `S`. -/
theorem restrictScalarsChainMap_f_orbitCycle {S : Type u} [Ring S] (f : R →+* S) (v : Y)
    (w : circle.orientation ⊤) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (TopCat.toSSet.obj Y)).f 1
      (orbitCycle Y R v w) = orbitCycle Y S v w :=
  TopCat.restrictScalarsChainMap_f_singularChains_map_f_uliftIntCastChainsHom f _ 1 _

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


/-- The chain `orbitCyclePointChain` commutes with a change of coefficients: the change of
coefficients along a ring homomorphism `f : R →+* S` (`SSet.restrictScalarsChainMap` along
`ModuleCat.unitToRestrictScalars f`) sends `orbitCyclePointChain R P w` to
`orbitCyclePointChain S P w`. -/
theorem restrictScalarsChainMap_f_orbitCyclePointChain {S : Type u} [Ring S] (f : R →+* S)
    (w : circle.orientation ⊤) :
    (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f) (TopCat.toSSet.obj P)).f 2
      (orbitCyclePointChain R P w) = orbitCyclePointChain S P w := by
  -- The change of coefficients sends the chain of a simplex with coefficient `a` to the chain of
  -- the same simplex with coefficient `f a`.
  have hσ (n : ℕ) (σ : (TopCat.toSSet.obj P) _⦋n⦌) (a : R) :
      (SSet.restrictScalarsChainMap f (ModuleCat.unitToRestrictScalars f)
        (TopCat.toSSet.obj P)).f n (simplexChain σ a) = simplexChain σ (f a) :=
    (SSet.restrictScalarsChainMap_f_ιChainComplex f (ModuleCat.unitToRestrictScalars f)
      (TopCat.toSSet.obj P) σ a).trans
        (congrArg (simplexChain σ) (ModuleCat.unitToRestrictScalars_apply f a))
  let c : TopCat.uliftFunctor.{u}.obj (TopCat.of circle) ⟶ P :=
    TopCat.ofHom (ContinuousMap.const _ default)
  -- The coefficient over `S` of the image of the fundamental chain in `P` is the image under `f`
  -- of that over `R`.
  have he : pointSingularChainsEquiv S P 1 (((singularChains S).map c).f 1
        (TopCat.uliftIntCastChainsHom.{0, u} S (TopCat.of circle) 1
          (circle.fundamentalSingularChain ⊤ w))) =
      f (pointSingularChainsEquiv R P 1 (((singularChains R).map c).f 1
        (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
          (circle.fundamentalSingularChain ⊤ w)))) := by
    have hx := eq_smul_pointSingularChain (((singularChains R).map c).f 1
      (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
        (circle.fundamentalSingularChain ⊤ w)))
    rw [← simplexChain_eq_smul_pointSingularChain R P default] at hx
    rw [← TopCat.restrictScalarsChainMap_f_singularChains_map_f_uliftIntCastChainsHom f]
    conv_lhs => rw [hx]
    rw [hσ, pointSingularChainsEquiv_simplexChain]
  rw [orbitCyclePointChain_def, orbitCyclePointChain_def, pointSingularChainsEquiv_symm_apply,
    pointSingularChainsEquiv_symm_apply, ← simplexChain_eq_smul_pointSingularChain R P default,
    ← simplexChain_eq_smul_pointSingularChain S P default, hσ]
  exact congrArg (simplexChain default) he.symm
end Point

section Homotopy

open MonoidalCategory

variable {v v' : Y}

/-- The **homotopy of orbit maps along a path**: for a path `γ` from `v` to `v'`, the homotopy
`(t, u) ↦ AddCircle.toCircle u • γ t` from the orbit map of `v` to that of `v'`. -/
def circleOrbitHomotopy (γ : Path v v') :
    TopCat.Homotopy (circleOrbitMap v) (circleOrbitMap v') where
  toFun p := AddCircle.toCircle p.2.down • γ p.1
  continuous_toFun := (AddCircle.continuous_toCircle.comp
    (continuous_uliftDown.comp continuous_snd)).smul (γ.continuous.comp continuous_fst)
  map_zero_left u := by simp
  map_one_left u := by simp

/-- The homotopy of orbit maps along `γ` sends `(t, u)` to `AddCircle.toCircle u.down • γ t`. -/
@[simp]
theorem circleOrbitHomotopy_apply (γ : Path v v')
    (p : unitInterval × TopCat.uliftFunctor.{u}.obj (TopCat.of circle)) :
    circleOrbitHomotopy γ p = AddCircle.toCircle p.2.down • γ p.1 :=
  (rfl)

variable (R) in
/-- The **singular `2`-chain swept by the orbit along a path** `γ` from `v` to `v'`: the singular
chain homotopy of `circleOrbitHomotopy γ` applied to the fundamental singular chain of the model
circle with orientation `w`, with its coefficients moved to `R`. Its differential is the orbit
cycle of `v` minus that of `v'` (`singularChains_d_orbitHomotopyChain`). -/
def orbitHomotopyChain (γ : Path v v') :
    circle.orientation ⊤ →+ ((singularChains R).obj Y).X 2 :=
  (((circleOrbitHomotopy γ).singularChainComplexFunctorObjMap
      (ModuleCat.of R R)).hom 1 2).hom.toAddMonoidHom.comp <|
    (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1).comp
      (circle.fundamentalSingularChain ⊤).toAddMonoidHom

theorem orbitHomotopyChain_apply (γ : Path v v') (w : circle.orientation ⊤) :
    orbitHomotopyChain R γ w = ((circleOrbitHomotopy γ).singularChainComplexFunctorObjMap
      (ModuleCat.of R R)).hom 1 2 (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
        (circle.fundamentalSingularChain ⊤ w)) :=
  (rfl)

/-- The differential of the chain `orbitHomotopyChain R γ w` swept along a path `γ` from `v` to
`v'` is the orbit cycle of `v` minus that of `v'`. -/
theorem singularChains_d_orbitHomotopyChain (γ : Path v v') (w : circle.orientation ⊤) :
    ((singularChains R).obj Y).d 2 1 (orbitHomotopyChain R γ w) =
      orbitCycle Y R v w - orbitCycle Y R v' w := by
  have h := ConcreteCategory.congr_hom (((circleOrbitHomotopy γ).singularChainComplexFunctorObjMap
      (ModuleCat.of R R)).hom_comp_d (i' := 0) (i := 1) (k := 2) rfl rfl)
    (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
      (circle.fundamentalSingularChain ⊤ w))
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.comp_apply,
    TopCat.singularChains_d_uliftIntCastChainsHom] at h
  rw [d_circle_fundamentalSingularChain, map_zero, map_zero, sub_zero] at h
  rw [orbitCycle_apply, orbitCycle_apply, orbitHomotopyChain_apply]
  exact h

variable (P : TopCat.{u}) [Unique P]

/-- **The chain over a path of orbits**: let `p : Y ⟶ B` be constant on the orbits of the circle
and `γ` a path from `v` to `v'`. Then the pushforwards of `orbitCyclePointChain R P w` along the
constant maps at `p v` and at `p v'` differ by the image under `p` of the swept chain
`orbitHomotopyChain R γ w`, up to a boundary. The `3`-chain whose differential this is comes from
the chain homotopy of the path `p ∘ γ`, seen as a homotopy of constant maps of `P`. -/
theorem exists_singularChains_d_eq_sub_orbitHomotopyChain {B : TopCat.{u}} (p : Y ⟶ B)
    (hp : ∀ (g : Circle) (y : Y), p (g • y) = p y) (γ : Path v v') (w : circle.orientation ⊤) :
    ∃ β : ((singularChains R).obj B).X 3, ((singularChains R).obj B).d 3 2 β =
      ((singularChains R).map (TopCat.ofHom (ContinuousMap.const P (p v)))).f 2
          (orbitCyclePointChain R P w) -
        ((singularChains R).map (TopCat.ofHom (ContinuousMap.const P (p v')))).f 2
          (orbitCyclePointChain R P w) -
        ((singularChains R).map p).f 2 (orbitHomotopyChain R γ w) := by
  let H' : TopCat.Homotopy (TopCat.ofHom (ContinuousMap.const P (p v)))
      (TopCat.ofHom (ContinuousMap.const P (p v'))) := (γ.map p.hom.continuous).toHomotopyConst
  let c : Y ⟶ P := TopCat.ofHom (ContinuousMap.const _ default)
  refine ⟨(H'.singularChainComplexFunctorObjMap (ModuleCat.of R R)).hom 2 3
    (orbitCyclePointChain R P w), ?_⟩
  have h := ConcreteCategory.congr_hom ((H'.singularChainComplexFunctorObjMap
      (ModuleCat.of R R)).hom_comp_d (i' := 1) (i := 2) (k := 3) rfl rfl)
    (orbitCyclePointChain R P w)
  simp only [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.comp_apply] at h
  -- The homotopy of the path `p ∘ γ`, precomposed with the map of the model circle to `P`, is
  -- `p` composed with the homotopy of orbit maps.
  have sq : (circleOrbitMap v ≫ c) ▷ TopCat.I ≫ H'.h = (circleOrbitHomotopy γ).h ≫ p := by
    ext x
    simp [TopCat.Homotopy.h_hom_apply, hp, H']
    -- Both sides are `p (γ t)` by the definitions of `Path.toHomotopyConst`, `Path.map` and of
    -- whiskering in `TopCat`, which `simp` does not unfold under the coercion `TopCat.Hom.hom`.
    rfl
  have hc := ConcreteCategory.congr_hom
    (TopCat.Homotopy.singularChainComplexFunctorObjMap_hom_comm (circleOrbitHomotopy γ) H' sq
      (ModuleCat.of R R) 1 2) (TopCat.uliftIntCastChainsHom.{0, u} R (TopCat.of circle) 1
        (circle.fundamentalSingularChain ⊤ w))
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Functor.map_comp, HomologicalComplex.comp_f,
    ModuleCat.comp_apply, ← orbitCycle_apply, ← singularChains_d_orbitCyclePointChain c v w,
    ← orbitHomotopyChain_apply] at hc
  rwa [hc] at h

end Homotopy

end SymplecticGeometry

end

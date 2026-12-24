/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Torsor.Induced
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.Spherical
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Const
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass
public import TauCeti.Geometry.Symplectic.Floer.Cap.ConstantOrbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Disc
public import TauCeti.Geometry.Symplectic.Floer.Cap.Orbit
public import TauCeti.Geometry.Symplectic.Floer.Cap.Transport
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import SymplecticGeometry.Algebra.Torsor.Sigma
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.CylinderIndex
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.Transport
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# Disc classes and capped orbits, their action and their grading

The generators of the Floer complex of a closed symplectic manifold `M` are the contractible
one-periodic orbits `x` of the Hamiltonian vector field, each with a class of discs bounding it,
on which the group `π` of spherical classes of `H₂(M; ℤ)` acts freely and transitively. Tau
Ceti's `TauCeti.Floer.CappedOrbit` divides the discs by the spheres of zero area and zero first
Chern number, a quotient of these classes; this file builds the classes with the whole group `π`.

* **Disc classes.** For a contractible orbit `x`, `SymplecticGeometry.Floer.DiscClass x` is the
  torsor induced from the raw caps `TauCeti.Floer.RawCap (orbitLoop x)`, a torsor under
  `π₂(M, x 0)`, along the Hurewicz map into the spherical classes `TauCeti.sphericalClasses M 1`
  (`SymplecticGeometry.hurewiczSphericalHom`): pairs `(D, h)` of a raw cap and a spherical
  class, modulo `(a +ᵥ D, h - [a]) ∼ (D, h)` for `a ∈ π₂(M, x 0)`. The pair stands for the disc
  class `D - h`: gluing a sphere `a` at the centre of a raw cap subtracts its class, as Tau Ceti's
  `TauCeti.Floer.SphericalCapClass.action_vadd` shows for the action. A spherical class `h` acts
  by `h +ᵥ ⟦(D, h')⟧ = ⟦(D, h' + h)⟧` (`SymplecticGeometry.InducedAddTorsor.vadd_mk`), the
  recapping `x̄ ↦ x̄ - h`. No connectedness of `M` is needed.
* **Transport along a cylinder.** For a free homotopy of loops `F` from the loop of `x` to that
  of `y`, `SymplecticGeometry.Floer.DiscClass.transportAlong F` sends `⟦(D, h)⟧` to `⟦(D', h)⟧`,
  where `D'` is `D` carried along `F` by Tau Ceti's `TauCeti.Floer.RawCap.transportAlong`: the
  spherical class is kept. It descends through `SymplecticGeometry.InducedAddTorsor.lift`, since
  carrying a cap along `F` moves a glued sphere by base-point change along the seam of `F`
  (`TauCeti.Floer.RawCap.transportAlong_vadd`), which keeps its Hurewicz class
  (`SymplecticGeometry.hurewiczSphericalHom_homotopyGroupTransport`). For a cylinder
  `w : ℝ × ℝ → M` whose loops converge to those of `x` and `y` at the two ends,
  `SymplecticGeometry.Floer.DiscClass.transportCylinder` is the transport along the free homotopy
  that `w` traces, Tau Ceti's `TauCeti.asymptoticLoopHomotopy`; a stationary cylinder gives the
  identity.
* **Classes of cylinders from a constant loop.** For a point `m`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass` sends the class of a cylinder `w` from the
  constant map at `m` to the loop `TauCeti.periodicSolutionLoop` of `x`, in the sense of
  `SymplecticGeometry.CylinderClass`, to the disc class of the trivial raw cap of the constant
  loop carried along `w`, read as a free homotopy of loops
  (`ContinuousMap.Homotopy.toLoopHomotopy`). Two classes of cylinders go to disc classes that
  differ by the difference of the classes, with the sign `+1`
  (`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_vsub_ofCylinderClass`): this is
  `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_toLoopHomotopy_vsub`, which compares the
  geometry of the caps with that of the cylinders. So the map is well defined, sends the
  translation by a torus class `k` of the constant loop to the translation by `k`, read as a
  spherical class (`SymplecticGeometry.torusClasses_const_le_sphericalClasses`), and is
  injective. It is bijective when the torus classes of the constant loop are all the spherical
  classes and a cylinder exists, as on a path-connected `M`.
  Two computations make it concrete. A cylinder from the constant loop at `x 0` that is a smooth
  based cap `u` of the loop of `x` run backwards goes to the disc class of the raw cap of `u`
  (`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_mk_of_isSmoothBasedCap`): read as a free
  homotopy of loops, the cylinder is Tau Ceti's `TauCeti.Floer.IsSmoothBasedCap.freeHomotopy`, and
  `TauCeti.Floer.IsSmoothBasedCap.transportAlong_freeHomotopy` computes the transport along it.
  Prefixing a class with the cylinder of the constant maps along a path `ℓ` from `m` to `m'`
  (`Path.toHomotopyConst`) does not change its disc class
  (`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_mk_toHomotopyConst_trans`), since the trivial
  cap is carried to the trivial cap along constant loops
  (`TauCeti.Floer.RawCap.transportAlong_id_of_forall_apply_eq`).
* **Comparison with Tau Ceti's cap classes.** On a path-connected `M`,
  `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass` sends `⟦(D, h)⟧` to the translate of the
  cap class of `D` by minus the class of `h` in the period group, for Tau Ceti's recapping of
  `TauCeti.Floer.OrbitCapClass`, which carries the opposite sign to that of
  `TauCeti.Floer.SphericalCapClass` (`TauCeti.Floer.OrbitCapClass.toSphericalCapClass_vadd`).
* **Capped orbits.** `SymplecticGeometry.Floer.DiscCappedOrbit ω H` is the type of pairs of a
  contractible one-periodic orbit of `X_{H_t} = ω.hamiltonianVectorField (-H_t)`
  (so that `ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`), and a disc class of it. The spherical
  classes act on the second component, freely (`Sigma.vadd_eq_self_iff`), and two capped orbits
  lie in one orbit of them exactly when their orbits agree (`Sigma.addOrbitRel_iff`).
* **The action.** `SymplecticGeometry.Floer.DiscCappedOrbit.action` sends `⟨x, ⟦(D, h)⟧⟩` to
  minus Tau Ceti's action `TauCeti.Floer.RawCap.action` of `D` for the Hamiltonian `-H`, plus
  the area of `h`. Tau Ceti's recapping law `TauCeti.Floer.RawCap.action_vadd`, which needs no
  connectedness, makes this well defined, and the area term gives the recapping law
  `a(h +ᵥ p) = a(p) + area(h)`. On the class of a smooth cap the action is
  `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ` for the closed two-form `σ`, minus Tau Ceti's capped action for
  `-H`.
* **The grading.** `SymplecticGeometry.Floer.DiscCappedOrbit.grading` sends `⟨x, ⟦(D, h)⟧⟩` to
  `n - round (CZ(D)) + 2 c₁(h)`, for Tau Ceti's Conley–Zehnder index of the raw cap `D`
  (`TauCeti.Floer.RawCap.conleyZehnderIndex`) along the orbit of the Hamiltonian `-H`
  (`SymplecticGeometry.Floer.DiscCappedOrbit.rawCapConleyZehnderIndex`), the first
  Chern number `c₁` on spherical classes and `2 n = dim M`: the grading `n - μ` for Tau Ceti's
  grading `μ = round (CZ)` of `TauCeti.Floer.CappedOrbit.grading`. Gluing a sphere `a` to `D`
  lowers `CZ(D)` by the integer `2 c₁(a)`, so it is well defined. The construction rounds the
  index of each raw cap first and then lifts that integer-valued function along the torsor, with
  `round_intCast_add` for the well-definedness of the lift. It adapts Tau Ceti's
  `TauCeti.Floer.SphericalCapClass.conleyZehnderIndex`, `TauCeti.Floer.SphericalCapClass.grading`
  and `TauCeti.Floer.SphericalCapClass.grading_vadd`, which instead lift the real index and round
  it afterwards. On the class of a raw cap the grading is `n` minus Tau Ceti's grading of the
  same cap class for `-H` (`SymplecticGeometry.Floer.DiscCappedOrbit.grading_discClass_mk`).
* **The normalization.** For a Morse function `f` on a compact `M` and small `ε > 0`, every
  contractible orbit of `H = ε f` is constant at a critical point `p` of `f`, and capped by the
  constant disc it has grading `ind_p(f)`. This is Tau Ceti's
  `TauCeti.Floer.CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub` for the
  Morse function `-f`, which gives `ind_p(-f) - n` for Tau Ceti's grading, together with
  `ind_p(-f) + ind_p(f) = 2 n` at a nondegenerate critical point
  (`manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank` in the namespace
  `TauCeti.IsManifoldNondegenerateCriticalPoint`).
* **Comparison with Tau Ceti's capped orbits.** On a path-connected `M`,
  `SymplecticGeometry.Floer.DiscCappedOrbit.toCappedOrbit` sends `⟨x, q⟩` to Tau Ceti's capped
  orbit `⟨x, toOrbitCapClass q⟩` in `TauCeti.Floer.CappedOrbit`. It turns the translation by `h`
  into Tau Ceti's translation by minus the class of `h`, the action into minus Tau Ceti's capped
  action for `-H`, and the grading into `n - μ` for Tau Ceti's grading `μ`.

## Main definitions

* `SymplecticGeometry.Floer.DiscClass`: the disc classes of a contractible orbit, a torsor under
  the spherical classes.
* `SymplecticGeometry.Floer.DiscClass.mk`: the disc class of a raw cap.
* `SymplecticGeometry.Floer.DiscClass.const`: the disc class of the constant disc of a constant
  orbit.
* `SymplecticGeometry.Floer.DiscClass.transportAlong`: transport of disc classes along a free
  homotopy of loops.
* `SymplecticGeometry.Floer.DiscClass.transportCylinder`: transport of disc classes along a
  cylinder with asymptotic loops.
* `SymplecticGeometry.Floer.DiscClass.ofCylinderClass`: the disc class of a class of cylinders
  from a constant loop.
* `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass`: the map to Tau Ceti's cap classes.
* `SymplecticGeometry.Floer.DiscCappedOrbit`: the capped orbits with the action of the spherical
  classes.
* `SymplecticGeometry.Floer.DiscCappedOrbit.action`: the action of a capped orbit.
* `SymplecticGeometry.Floer.DiscCappedOrbit.rawCapConleyZehnderIndex`: the Conley–Zehnder index of
  a raw cap of an orbit.
* `SymplecticGeometry.Floer.DiscCappedOrbit.grading`: the grading of a capped orbit.
* `SymplecticGeometry.Floer.DiscCappedOrbit.toCappedOrbit`: the map to Tau Ceti's capped orbits.

## Main results

* `SymplecticGeometry.Floer.sphericalCapClass_mk_vadd`: gluing a sphere to a raw cap translates its
  cap class by the class of its Hurewicz image in the period group.
* `SymplecticGeometry.Floer.DiscClass.mk_vadd`: gluing a sphere to a raw cap translates its disc
  class by the Hurewicz class of the sphere.
* `SymplecticGeometry.Floer.DiscClass.exists_vadd_mk`: every disc class is a translate of the class
  of a raw cap.
* `SymplecticGeometry.Floer.DiscClass.transportAlong_vadd`,
  `SymplecticGeometry.Floer.DiscClass.transportCylinder_vadd`: transport commutes with the action
  of the spherical classes.
* `SymplecticGeometry.Floer.DiscClass.transportCylinder_of_forall_eq`: a stationary cylinder
  carries every disc class to itself.
* `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_vadd`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_injective`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_bijective`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_bijective_of_pathConnectedSpace`: the disc
  class of a class of cylinders from a constant loop is equivariant and injective, and bijective
  when the torus classes of the constant loop are all the spherical classes, such as on a
  path-connected space.
* `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_mk_of_isSmoothBasedCap`: a cylinder that is
  a smooth based cap run backwards has the disc class of the cap.
* `TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_mk_orbitHomotopy`,
  `SymplecticGeometry.CylinderClass.area_mk_orbitHomotopy`: the cylinder `(s, t) ↦ u (1 - s, t)`
  of a smooth based cap `u` of the loop of `x`, from the constant loop at `x 0` to the loop of `x`;
  its class has the disc class of the cap, and its area is the integral over the cap run
  backwards. A smooth based cap starts at `x` on the whole line `s = 0`
  (`TauCeti.Floer.IsSmoothBasedCap.apply_zero_eq_orbit`), so it is a smooth cylinder from the
  loop of `x` to the constant loop at `x 0`
  (`TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder_periodicSolutionLoop`).
* `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_mk_toHomotopyConst_trans`: moving the
  constant loop of a class of cylinders along a path keeps its disc class.
* `TauCeti.Floer.IsSmoothBasedCap.orbitCylinderClass`,
  `SymplecticGeometry.Floer.DiscClass.ofCylinderClass_orbitCylinderClass`,
  `SymplecticGeometry.CylinderClass.area_orbitCylinderClass`: the class of cylinders from the
  constant loop at a point `m` to the loop of `x` that runs along a path from `m` to `x 0` and
  then along a smooth based cap run backwards; it has the disc class of the cap, and its area is
  the integral over the cap run backwards.
* `SymplecticGeometry.Floer.DiscClass.toOrbitCapClass_vadd`: the comparison turns the translation
  by `h` into Tau Ceti's translation by minus the class of `h`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.finite_quotient`: on a compact manifold, a
  nondegenerate Hamiltonian has finitely many capped orbits up to the action of the spherical
  classes, by Tau Ceti's
  `SmoothTwoForm.IsNondegenerate.finite_contractiblePeriodicSolutions_hamiltonianVectorField`
  applied to `-H`, since the orbits of a sigma type of torsors are its fibres
  (`Sigma.instFiniteAddOrbitRelQuotient`).
* `SymplecticGeometry.Floer.DiscCappedOrbit.action_vadd`: translating the disc class of a capped
  orbit by `h` raises its action by the area of `h`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc`: the action on the class of a smooth
  cap.
* `SymplecticGeometry.Floer.DiscCappedOrbit.grading_vadd`: translating the disc class of a capped
  orbit by a spherical class `h` raises its grading by `2 c₁(h)`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.toCappedOrbit_vadd`,
  `SymplecticGeometry.Floer.DiscCappedOrbit.action_eq_neg_action_toCappedOrbit`,
  `SymplecticGeometry.Floer.DiscCappedOrbit.grading_eq_sub_grading_toCappedOrbit`: the comparison
  with Tau Ceti's capped orbits negates the translations and the action, and turns the grading
  `μ` into `n - μ`.
* `SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`:
  for a small multiple `ε f` of a Morse function, the orbits are the critical points of `f`, and
  with the constant disc each has its Morse index as grading.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1 (the abelian cover of the space of contractible
  loops, the capped orbits `𝒫_H` and their action), §10.5 (the Hamiltonian `ε H₀` for a Morse
  function `H₀`, whose generators are graded by the Morse index)
* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 (cappings by cylinders from a reference
  loop, here a constant loop)
-/

public section

noncomputable section

open AlgebraicTopology HomotopyGroup TauCeti TauCeti.Floer
open scoped Manifold Topology Topology.Homotopy

namespace SymplecticGeometry.Floer

variable {M : Type} [TopologicalSpace M]

/-- The class in the period group of the Hurewicz class of a sphere is the class of the sphere. -/
@[simp]
theorem coe_hurewiczSphericalHom_eq_ofHomotopyGroup
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ)
    (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ) (y : M) (a : Additive (π_ 2 M y)) :
    (hurewiczSphericalHom y 1 a : SphericalPeriodGroup area chern) =
      SphericalPeriodGroup.ofHomotopyGroup area chern y a :=
  PeriodGroup.ext (by simp) (by simp)

/-- Gluing a sphere `a` to a raw cap translates its cap class by the class in the period group of
the Hurewicz class of `a`. -/
theorem sphericalCapClass_mk_vadd
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ)
    (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ) [PathConnectedSpace M] {y : M} {γ : Ω M y}
    (a : Additive (π_ 2 M y)) (D : RawCap γ) :
    SphericalCapClass.mk area chern (a +ᵥ D) =
      ((hurewiczSphericalHom y 1 a : sphericalClasses M 1) : SphericalPeriodGroup area chern) +ᵥ
        SphericalCapClass.mk area chern D := by
  rw [coe_hurewiczSphericalHom_eq_ofHomotopyGroup, SphericalCapClass.ofHomotopyGroup_vadd_mk]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {X : ℝ → (x : M) → TangentSpace I x}

/-- The **disc classes** of a contractible `1`-periodic orbit `x`: the pairs `(D, h)` of a raw cap
`D` of the loop of `x` and a spherical class `h`, modulo `(a +ᵥ D, h - [a]) ∼ (D, h)` for
`a ∈ π₂(M, x 0)` with Hurewicz class `[a]`. The pair stands for the class `D - h` of discs bounding
`x`. It is a torsor under the spherical classes, which act on the second component
(`SymplecticGeometry.InducedAddTorsor.instAddTorsor`). -/
abbrev DiscClass (x : contractiblePeriodicSolutions X 1) : Type :=
  -- The group `A` is given as `π_ 2`: the domain of `hurewiczSphericalHom _ 1` is written with
  -- `Fin (1 + 1)`, which instance search does not identify with the `Fin 2` of the action of
  -- `π_ 2` on raw caps. The same holds in `mk` and `toOrbitCapClass`.
  InducedAddTorsor (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom (x.val 0) 1)
    (RawCap (orbitLoop x))

namespace DiscClass

variable {x : contractiblePeriodicSolutions X 1}

/-- The disc class of a raw cap `D`: the class of the pair `(D, 0)`. -/
def mk (D : RawCap (orbitLoop x)) : DiscClass x :=
  InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1) D 0

theorem mk_def (D : RawCap (orbitLoop x)) :
    mk D = InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
      D 0 :=
  (rfl)

/-- **Gluing a sphere to a raw cap** translates its disc class by the Hurewicz class of the
sphere. -/
theorem mk_vadd (a : Additive (π_ 2 M (x.val 0))) (D : RawCap (orbitLoop x)) :
    mk (a +ᵥ D) = hurewiczSphericalHom (x.val 0) 1 a +ᵥ mk D :=
  InducedAddTorsor.mk_vadd _ a D 0

/-- The **constant disc class** of a contractible `1`-periodic orbit `x` that stays at `x 0`: the
disc class of the constant disc at `x 0` (`TauCeti.Floer.isSmoothBasedCap_orbitLoop_const`). -/
def const (hx : ∀ t, x.val t = x.val 0) : DiscClass x :=
  mk (isSmoothBasedCap_orbitLoop_const hx).homotopyClass

theorem const_def (hx : ∀ t, x.val t = x.val 0) :
    const hx = mk (isSmoothBasedCap_orbitLoop_const hx).homotopyClass :=
  (rfl)

/-- **Every disc class is the translate of the class of a raw cap** by a spherical class. -/
theorem exists_vadd_mk (q : DiscClass x) : ∃ (h : sphericalClasses M 1) (D : RawCap (orbitLoop x)),
    q = h +ᵥ mk D := by
  induction q using InducedAddTorsor.induction_on with
  | h D h => exact ⟨h, D, (InducedAddTorsor.vadd_mk_zero _ D h).symm⟩

section transportAlong

variable {Y : ℝ → (x : M) → TangentSpace I x} {y : contractiblePeriodicSolutions Y 1}
  {Z : ℝ → (x : M) → TangentSpace I x} {z : contractiblePeriodicSolutions Z 1}

/-- **Transport of disc classes along a free homotopy of loops** `F` from the loop of `x` to the
loop of `y`, orbits of possibly different fields. The pair `(D, h)`, which stands for the disc
class `D - h`, goes to the pair `(D', h)`, where `D'` is the raw cap `D` carried along `F`
(`TauCeti.Floer.RawCap.transportAlong`): the spherical class `h` is kept. This is well defined
since carrying a raw cap along `F` moves a glued sphere by base-point change along the seam of
`F`, which does not change its Hurewicz class. -/
def transportAlong (F : ContinuousMap.HomotopyWith (orbitLoop x).toContinuousMap
    (orbitLoop y).toContinuousMap fun g ↦ g 0 = g 1) (q : DiscClass x) : DiscClass y :=
  InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
    (AddMonoidHom.id _) (fun D ↦ mk (RawCap.transportAlong F D))
    (fun a D ↦ by
      rw [RawCap.transportAlong_vadd, mk_vadd, hurewiczSphericalHom_homotopyGroupTransport,
        AddMonoidHom.id_apply, ofMul_toMul]) q

theorem transportAlong_def (F : ContinuousMap.HomotopyWith (orbitLoop x).toContinuousMap
    (orbitLoop y).toContinuousMap fun g ↦ g 0 = g 1) (q : DiscClass x) :
    transportAlong F q =
      InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
        (AddMonoidHom.id _) (fun D ↦ mk (RawCap.transportAlong F D))
        (fun a D ↦ by
          rw [RawCap.transportAlong_vadd, mk_vadd, hurewiczSphericalHom_homotopyGroupTransport,
            AddMonoidHom.id_apply, ofMul_toMul]) q :=
  (rfl)

/-- Transport along a free homotopy sends the disc class of a raw cap to the disc class of the
transported raw cap. -/
@[simp]
theorem transportAlong_mk (F : ContinuousMap.HomotopyWith (orbitLoop x).toContinuousMap
    (orbitLoop y).toContinuousMap fun g ↦ g 0 = g 1) (D : RawCap (orbitLoop x)) :
    transportAlong F (mk D) = mk (RawCap.transportAlong F D) := by
  rw [transportAlong_def, mk_def, InducedAddTorsor.lift_mk, map_zero, zero_vadd]

/-- **Transport along a free homotopy commutes with the action of the spherical classes.** -/
@[simp]
theorem transportAlong_vadd (F : ContinuousMap.HomotopyWith (orbitLoop x).toContinuousMap
    (orbitLoop y).toContinuousMap fun g ↦ g 0 = g 1) (h : sphericalClasses M 1)
    (q : DiscClass x) : transportAlong F (h +ᵥ q) = h +ᵥ transportAlong F q := by
  rw [transportAlong_def, transportAlong_def, InducedAddTorsor.lift_vadd, AddMonoidHom.id_apply]

/-- Transport along the constant homotopy of the loop of an orbit is the identity. -/
@[simp]
theorem transportAlong_refl (q : DiscClass x) :
    transportAlong (ContinuousMap.HomotopyWith.refl (P := fun g : C(unitInterval, M) ↦ g 0 = g 1)
      (orbitLoop x).toContinuousMap ((orbitLoop x).source.trans (orbitLoop x).target.symm)) q =
      q := by
  obtain ⟨h, D, rfl⟩ := exists_vadd_mk q
  rw [transportAlong_vadd, transportAlong_mk, RawCap.transportAlong_refl]

/-- Transport along a concatenation of free homotopies is transport along the first and then
along the second. -/
@[simp]
theorem transportAlong_trans (F : ContinuousMap.HomotopyWith (orbitLoop x).toContinuousMap
    (orbitLoop y).toContinuousMap fun g ↦ g 0 = g 1)
    (G : ContinuousMap.HomotopyWith (orbitLoop y).toContinuousMap
      (orbitLoop z).toContinuousMap fun g ↦ g 0 = g 1) (q : DiscClass x) :
    transportAlong (F.trans G) q = transportAlong G (transportAlong F q) := by
  obtain ⟨h, D, rfl⟩ := exists_vadd_mk q
  rw [transportAlong_vadd, transportAlong_vadd, transportAlong_vadd, transportAlong_mk,
    transportAlong_mk, transportAlong_mk, RawCap.transportAlong_trans]

variable {w : ℝ × ℝ → M} (hw : Continuous w) (hloop : ∀ s, w (s, 0) = w (s, 1))
  (h₀ : ∀ t : unitInterval, Filter.Tendsto w (Filter.atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
  (h₁ : ∀ t : unitInterval, Filter.Tendsto w (Filter.atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop y t)))

/-- **Carrying a disc class along a cylinder.** Let `w : ℝ × ℝ → M` be a continuous cylinder,
`w (s, 0) = w (s, 1)`, whose loops `t ↦ w (s, t)` converge, jointly with `t`, to the loop of `x`
as `s → -∞` and to the loop of `y` as `s → +∞`. The pair `(D, h)`, which stands for the disc
class `D - h`, goes to the pair `(D', h)`, where `D'` is the raw cap `D` carried along the free
homotopy of loops that `w` traces (`TauCeti.asymptoticLoopHomotopy`): the spherical class `h` is
kept. -/
def transportCylinder (q : DiscClass x) : DiscClass y :=
  transportAlong (asymptoticLoopHomotopy hw hloop h₀ h₁) q

theorem transportCylinder_def (q : DiscClass x) :
    transportCylinder hw hloop h₀ h₁ q = transportAlong (asymptoticLoopHomotopy hw hloop h₀ h₁) q :=
  (rfl)

/-- Carrying the disc class of a raw cap along a cylinder gives the disc class of the raw cap
carried along the free homotopy of loops that the cylinder traces. -/
@[simp]
theorem transportCylinder_mk (D : RawCap (orbitLoop x)) :
    transportCylinder hw hloop h₀ h₁ (mk D) =
      mk (RawCap.transportAlong (asymptoticLoopHomotopy hw hloop h₀ h₁) D) := by
  rw [transportCylinder_def, transportAlong_mk]

/-- **Carrying disc classes along a cylinder commutes with the action of the spherical
classes.** -/
@[simp]
theorem transportCylinder_vadd (h : sphericalClasses M 1) (q : DiscClass x) :
    transportCylinder hw hloop h₀ h₁ (h +ᵥ q) = h +ᵥ transportCylinder hw hloop h₀ h₁ q := by
  rw [transportCylinder_def, transportCylinder_def, transportAlong_vadd]

/-- **A stationary cylinder carries every disc class to itself**: if `w (s, t) = x t` for all `s`
and `t`, carrying a disc class of `x` along `w` is the identity. -/
theorem transportCylinder_of_forall_eq (h₁ : ∀ t : unitInterval,
      Filter.Tendsto w (Filter.atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (orbitLoop x t)))
    (hx : ∀ s (t : unitInterval), w (s, t) = x.val t) (q : DiscClass x) :
    transportCylinder hw hloop h₀ h₁ q = q := by
  rw [transportCylinder_def,
    asymptoticLoopHomotopy_eq_refl hw hloop h₀ h₁ fun s t ↦ by rw [hx, orbitLoop_apply],
    transportAlong_refl]

end transportAlong

/-- **The difference of the disc classes of two raw caps** is the Hurewicz class of the sphere by
which the caps differ. -/
@[simp]
theorem mk_vsub_mk (D' D : RawCap (orbitLoop x)) :
    mk D' -ᵥ mk D = hurewiczSphericalHom (x.val 0) 1 (D' -ᵥ D) := by
  rw [mk_def, mk_def, InducedAddTorsor.mk_vsub_mk, add_zero, sub_zero]

section ofCylinderClass

open CategoryTheory

variable {m : M}

/-- **The disc class of a class of cylinders from a constant loop.** For a point `m` and a
contractible `1`-periodic orbit `x`, a cylinder `w` from the constant map at `m` to the loop
`TauCeti.periodicSolutionLoop` of `x` on `AddCircle 1`, read as a free homotopy of loops from the
constant loop at `m` to the loop `TauCeti.orbitLoop x` (`ContinuousMap.Homotopy.toLoopHomotopy`),
carries the trivial raw cap of the constant loop to a raw cap of `x`
(`TauCeti.Floer.RawCap.transportAlong`); `w` goes to its disc class. Cylinders of one class give
one disc class, by `TauCeti.Floer.RawCap.hurewiczIntHom_transportAlong_toLoopHomotopy_vsub`. -/
def ofCylinderClass (β : CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
    (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x))) :
    DiscClass x :=
  CylinderClass.lift (fun w ↦ mk (RawCap.transportAlong
      (w.toLoopHomotopy (Path.toAddCircle_refl m) (toAddCircle_orbitLoop x)) (𝟙 _)))
    (fun w w' h ↦ eq_of_vsub_eq_zero (by
      rw [mk_vsub_mk, ← ZeroMemClass.coe_eq_zero, coe_hurewiczSphericalHom,
        RawCap.hurewiczIntHom_transportAlong_toLoopHomotopy_vsub, h])) β

/-- The disc class of the class of a cylinder `w` is that of the trivial raw cap carried along
`w`. -/
@[simp]
theorem ofCylinderClass_mk (w : ContinuousMap.Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) m)
    (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x))) :
    ofCylinderClass (CylinderClass.mk w) = mk (RawCap.transportAlong
      (w.toLoopHomotopy (Path.toAddCircle_refl m) (toAddCircle_orbitLoop x)) (𝟙 _)) :=
  CylinderClass.lift_mk _ _ w

/-- **The disc classes of two classes of cylinders from a constant loop differ by the difference
of the classes**, read as a spherical class
(`SymplecticGeometry.torusClasses_const_le_sphericalClasses`), with the sign `+1`. -/
@[simp]
theorem ofCylinderClass_vsub_ofCylinderClass
    (β' β : CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x))) :
    ofCylinderClass β' -ᵥ ofCylinderClass β =
      AddSubgroup.inclusion (torusClasses_const_le_sphericalClasses m) (β' -ᵥ β) := by
  induction β' using CylinderClass.ind with | h w' =>
  induction β using CylinderClass.ind with | h w =>
  refine Subtype.ext ?_
  rw [ofCylinderClass_mk, ofCylinderClass_mk, mk_vsub_mk, coe_hurewiczSphericalHom,
    RawCap.hurewiczIntHom_transportAlong_toLoopHomotopy_vsub, AddSubgroup.coe_inclusion,
    CylinderClass.coe_mk_vsub_mk]

/-- **The disc class of a class of cylinders from a constant loop is equivariant**: translating
the class by a torus class `k` of the constant loop translates its disc class by `k`, read as a
spherical class. -/
@[simp]
theorem ofCylinderClass_vadd
    (k : torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)))
    (β : CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x))) :
    ofCylinderClass (k +ᵥ β) =
      AddSubgroup.inclusion (torusClasses_const_le_sphericalClasses m) k +ᵥ
        ofCylinderClass β := by
  rw [eq_vadd_iff_vsub_eq, ofCylinderClass_vsub_ofCylinderClass, CylinderClass.vadd_vsub]

/-- **The disc class of a class of cylinders from a constant loop determines the class.** -/
theorem ofCylinderClass_injective :
    Function.Injective (ofCylinderClass (x := x) (m := m)) := by
  intro β' β h
  have h' := ofCylinderClass_vsub_ofCylinderClass β' β
  rw [h, vsub_self, eq_comm, map_eq_zero_iff _ (AddSubgroup.inclusion_injective _)] at h'
  rwa [← CylinderClass.vsub_self β, CylinderClass.vsub_left_cancel_iff] at h'

/-- **Every disc class is the disc class of a class of cylinders from a constant loop** when the
torus classes of the constant loop at `m` are all the spherical classes, such as on a
path-connected space (`SymplecticGeometry.torusClasses_const_eq_sphericalClasses`), and there is a
cylinder from the constant loop to the loop of `x`. -/
theorem ofCylinderClass_surjective
    (htorus : torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) =
      sphericalClasses M 1)
    [Nonempty (CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x)))] :
    Function.Surjective (ofCylinderClass (x := x) (m := m)) := by
  intro q
  obtain ⟨β⟩ := ‹Nonempty (CylinderClass _ _)›
  set h : sphericalClasses M 1 := q -ᵥ ofCylinderClass β
  refine ⟨(⟨h, by rw [htorus]; exact h.property⟩ : torusClasses _) +ᵥ β, ?_⟩
  rw [ofCylinderClass_vadd]
  exact vsub_vadd q (ofCylinderClass β)

/-- **The disc classes of a contractible orbit are the classes of cylinders from a constant
loop** when the torus classes of the constant loop at `m` are all the spherical classes and there
is a cylinder from the constant loop to the loop of `x`. -/
theorem ofCylinderClass_bijective
    (htorus : torusClasses (ZerothHomotopy.mk (ContinuousMap.const (AddCircle (1 : ℝ)) m)) =
      sphericalClasses M 1)
    [Nonempty (CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x)))] :
    Function.Bijective (ofCylinderClass (x := x) (m := m)) :=
  ⟨ofCylinderClass_injective, ofCylinderClass_surjective htorus⟩

/-- **On a path-connected space, the disc classes of a contractible orbit are the classes of
cylinders from any constant loop**: the torus classes of the constant loop at `m` are then all the
spherical classes (`SymplecticGeometry.torusClasses_const_eq_sphericalClasses`), and there is a
cylinder from the constant loop to the loop of `x`, which is null-homotopic
(`SymplecticGeometry.CylinderClass.nonempty_const_of_nullhomotopic`,
`TauCeti.nullhomotopic_periodicSolutionLoop`). -/
theorem ofCylinderClass_bijective_of_pathConnectedSpace [PathConnectedSpace M] :
    Function.Bijective (ofCylinderClass (x := x) (m := m)) :=
  have := CylinderClass.nonempty_const_of_nullhomotopic m (nullhomotopic_periodicSolutionLoop x)
  ofCylinderClass_bijective (torusClasses_const_eq_sphericalClasses m)

/-- A smooth based cap `u` of the loop of a contractible `1`-periodic orbit `x` starts at `x` on
the whole line `s = 0`: `u (0, t) = x t` for every `t : ℝ`, since both sides have period one in
`t` and agree on `[0, 1]`. -/
theorem _root_.TauCeti.Floer.IsSmoothBasedCap.apply_zero_eq_orbit {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) (t : ℝ) : u (0, t) = x.val t :=
  congrFun (Function.Periodic.eq_of_eqOn_Ico (f := fun t ↦ u (0, t)) (g := x.val)
    (fun t ↦ hu.apply_add_one (0, t))
    (periodic_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset x.property))
    one_pos 0 fun t ht ↦ by
      rw [zero_add] at ht
      exact (hu.apply_zero ⟨t, ht.1, ht.2.le⟩).trans (orbitLoop_apply x _)) t

/-- **A smooth based cap of an orbit as a smooth cylinder.** A smooth based cap `u` of the loop of
a contractible `1`-periodic orbit `x` is a smooth cylinder (`TauCeti.IsSmoothCylinder`) from the
loop `TauCeti.periodicSolutionLoop` of `x`, read on `ℝ`, to the constant loop at the centre
`x 0`. -/
theorem _root_.TauCeti.Floer.IsSmoothBasedCap.isSmoothCylinder_periodicSolutionLoop
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    IsSmoothCylinder I
      (fun t : ℝ ↦ periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩ t)
      (fun _ ↦ x.val 0) u := by
  convert IsSmoothBasedCap.isSmoothCylinder hu using 2 with t
  rw [periodicSolutionLoop_coe, IsSmoothBasedCap.apply_zero_eq_orbit hu]

/-- **The cylinder of a smooth based cap run backwards.** For a smooth based cap `u` of the loop
of a contractible `1`-periodic orbit `x`, the cylinder `(s, t) ↦ u (1 - s, t)` from the constant
map at the centre `x 0` to the loop `TauCeti.periodicSolutionLoop` of `x` on `AddCircle 1`: Tau
Ceti's free homotopy `TauCeti.Floer.IsSmoothBasedCap.freeHomotopy`, read on the circle. -/
def _root_.TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    ContinuousMap.Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) (x.val 0))
      (periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩) :=
  ((IsSmoothBasedCap.freeHomotopy hu).toAddCircleHomotopy 1).cast (Path.toAddCircle_refl _)
    (toAddCircle_orbitLoop x)

theorem _root_.TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy_def {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    IsSmoothBasedCap.orbitHomotopy hu =
      ((IsSmoothBasedCap.freeHomotopy hu).toAddCircleHomotopy 1).cast (Path.toAddCircle_refl _)
        (toAddCircle_orbitLoop x) :=
  (rfl)

/-- The cylinder of a smooth based cap `u` run backwards sends `(s, t)` to `u (1 - s, t)`, for
every `t : ℝ`. -/
@[simp]
theorem _root_.TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy_apply {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) (s : unitInterval) (t : ℝ) :
    IsSmoothBasedCap.orbitHomotopy hu (s, t) = u (1 - s, t) := by
  rw [IsSmoothBasedCap.orbitHomotopy_def, ContinuousMap.Homotopy.cast_apply]
  exact ContinuousMap.HomotopyWith.toAddCircleHomotopy_one_apply_coe_of_periodic _
    (g := fun q ↦ u (1 - q.1, q.2)) (fun s t ↦ hu.apply_add_one (1 - s, t))
    (fun s t ↦ IsSmoothBasedCap.freeHomotopy_apply hu (s, t)) s t

/-- **The disc class of a cylinder that is a smooth based cap run backwards.** Let `u` be a smooth
based cap of the loop of `x` (`TauCeti.Floer.IsSmoothBasedCap`), with its centre at `x 0`, and
`w` a cylinder from the constant map at `x 0` to the loop of `x` that sends `(s, t)` to
`u (1 - s, t)` for `s, t ∈ [0, 1]`. Then the class of `w` goes to the disc class of the raw cap of
`u`. -/
theorem ofCylinderClass_mk_of_isSmoothBasedCap {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u)
    (w : ContinuousMap.Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) (x.val 0))
      (periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩))
    (hw : ∀ s t : unitInterval, w (s, ((t : ℝ) : AddCircle (1 : ℝ))) = u (1 - s, t)) :
    ofCylinderClass (CylinderClass.mk w) = mk hu.homotopyClass := by
  rw [ofCylinderClass_mk, ← hu.transportAlong_freeHomotopy]
  congr 2
  ext q
  rw [ContinuousMap.Homotopy.toLoopHomotopy_apply, AddCircle.ofUnitInterval_apply, mul_one, hw,
    IsSmoothBasedCap.freeHomotopy_apply]

/-- The class of the cylinder `TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy` of a smooth based
cap `u` run backwards goes to the disc class of the raw cap of `u`. -/
theorem ofCylinderClass_mk_orbitHomotopy {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    ofCylinderClass (CylinderClass.mk (IsSmoothBasedCap.orbitHomotopy hu)) =
      mk hu.homotopyClass :=
  ofCylinderClass_mk_of_isSmoothBasedCap hu _ fun s t ↦
    IsSmoothBasedCap.orbitHomotopy_apply hu s t

/-- **The area of the cylinder of a smooth based cap run backwards.** For a closed two-form `σ`,
the class of the cylinder `TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy` of a smooth based cap `u`
has as area (`SymplecticGeometry.CylinderClass.area`) the integral of `σ` over
`(s, t) ↦ u (1 - s, t)` on the unit square. -/
theorem _root_.SymplecticGeometry.CylinderClass.area_mk_orbitHomotopy [FiniteDimensional ℝ E]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    (σ : closedForms I M 2) {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    CylinderClass.area σ (CylinderClass.mk (IsSmoothBasedCap.orbitHomotopy hu)) =
      rectangleIntegral σ.val.val (u ∘ Prod.map (fun s ↦ 1 - s) id) (0, 0) (1, 1) := by
  have hv := (IsSmoothBasedCap.isSmoothCylinder_periodicSolutionLoop hu).comp_prodMap_one_sub
  rw [funext (hu.apply_one_eq_apply_zero (isSmoothBasedCap_refl _))] at hv
  exact CylinderClass.area_eq σ (x := ContinuousMap.const _ (x.val 0))
    (y := periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩)
    (by simpa only [ContinuousMap.const_apply] using hv)
    (IsSmoothBasedCap.orbitHomotopy_apply hu) rfl

/-- **Moving the centre of a class of cylinders along a path.** For a path `ℓ` from `m` to `m'`
and a class `β` of cylinders from the constant map at `m'` to the loop of `x`, the class of the
cylinder of the constant maps at the points of `ℓ` followed by `β`, a class of cylinders from the
constant map at `m`, has the disc class of `β`. -/
@[simp]
theorem ofCylinderClass_mk_toHomotopyConst_trans {m' : M} (ℓ : Path m m')
    (β : CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m')
      (periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩)) :
    ofCylinderClass ((CylinderClass.mk ℓ.toHomotopyConst).trans β) = ofCylinderClass β := by
  induction β using CylinderClass.ind with | h w =>
  rw [← CylinderClass.mk_trans, ofCylinderClass_mk, ofCylinderClass_mk]
  -- Read as a free homotopy of loops, the glued cylinder runs through the constant loops along
  -- `ℓ` and then through the loops of `w`.
  have hK : (ℓ.toHomotopyConst.trans w).toLoopHomotopy (Path.toAddCircle_refl m)
      (toAddCircle_orbitLoop x) = ℓ.constLoopsHomotopy.trans
        (w.toLoopHomotopy (Path.toAddCircle_refl m') (toAddCircle_orbitLoop x)) := by
    ext q
    simp only [ContinuousMap.Homotopy.toLoopHomotopy_apply, ContinuousMap.Homotopy.trans_apply,
      ContinuousMap.HomotopyWith.trans_apply, Path.constLoopsHomotopy_apply,
      Path.toHomotopyConst_apply]
  rw [hK, RawCap.transportAlong_trans,
    RawCap.transportAlong_id_of_forall_apply_eq _ fun _ _ ↦ by
      rw [Path.constLoopsHomotopy_apply, Path.constLoopsHomotopy_apply]]

/-- **The capping of an orbit along a path and a smooth based cap.** For a path `ℓ` from `m` to
the centre `x 0` and a smooth based cap `u` of the loop of `x`, the class of cylinders from the
constant map at `m` to the loop of `x` that runs through the constant loops at the points of `ℓ`
(`Path.toHomotopyConst`) and then through the cap run backwards
(`TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy`). -/
def _root_.TauCeti.Floer.IsSmoothBasedCap.orbitCylinderClass {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) (ℓ : Path m (x.val 0)) :
    CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩) :=
  (CylinderClass.mk ℓ.toHomotopyConst).trans
    (CylinderClass.mk (IsSmoothBasedCap.orbitHomotopy hu))

theorem _root_.TauCeti.Floer.IsSmoothBasedCap.orbitCylinderClass_def {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) (ℓ : Path m (x.val 0)) :
    IsSmoothBasedCap.orbitCylinderClass hu ℓ =
      (CylinderClass.mk ℓ.toHomotopyConst).trans
        (CylinderClass.mk (IsSmoothBasedCap.orbitHomotopy hu)) :=
  (rfl)

/-- The capping of `x` along a path and a smooth based cap `u` has the disc class of the raw cap
of `u`: moving the centre along the path keeps the disc class. -/
@[simp]
theorem ofCylinderClass_orbitCylinderClass {u : ℝ × ℝ → M}
    (hu : IsSmoothBasedCap I (orbitLoop x) u) (ℓ : Path m (x.val 0)) :
    ofCylinderClass (IsSmoothBasedCap.orbitCylinderClass hu ℓ) = mk hu.homotopyClass := by
  rw [IsSmoothBasedCap.orbitCylinderClass_def, ofCylinderClass_mk_toHomotopyConst_trans,
    ofCylinderClass_mk_orbitHomotopy]

/-- **The area of the capping along a path and a smooth based cap.** For a closed two-form `σ`,
the capping of `x` along a path and a smooth based cap `u` has as area the integral of `σ` over
`(s, t) ↦ u (1 - s, t)` on the unit square: the cylinder of constant loops along the path has area
`0`. -/
theorem _root_.SymplecticGeometry.CylinderClass.area_orbitCylinderClass [FiniteDimensional ℝ E]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]
    [BoundarylessManifold I M]
    (σ : closedForms I M 2) {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u)
    (ℓ : Path m (x.val 0)) :
    CylinderClass.area σ (IsSmoothBasedCap.orbitCylinderClass hu ℓ) =
      rectangleIntegral σ.val.val (u ∘ Prod.map (fun s ↦ 1 - s) id) (0, 0) (1, 1) := by
  -- The loop of `x` is smooth, as the side `s = 0` of the cap.
  have hx : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ ↦
      periodicSolutionLoop ⟨x.val, contractiblePeriodicSolutions_subset x.property⟩ t := by
    convert (IsSmoothBasedCap.isSmoothCylinder hu).contMDiff.comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contMDiff using 1
    funext t
    rw [periodicSolutionLoop_coe, Function.comp_apply, id_eq,
      IsSmoothBasedCap.apply_zero_eq_orbit hu]
  rw [IsSmoothBasedCap.orbitCylinderClass_def,
    CylinderClass.area_trans σ contMDiff_const contMDiff_const hx,
    CylinderClass.area_mk_toHomotopyConst, CylinderClass.area_mk_orbitHomotopy, zero_add]

end ofCylinderClass

section toOrbitCapClass

variable (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

variable [PathConnectedSpace M]

/-- The **comparison with Tau Ceti's cap classes**, on a path-connected `M`: the disc class
`D - h` of the pair `(D, h)` goes to the translate of the cap class of `D` by minus the class of
`h` in the period group `TauCeti.Floer.SphericalPeriodGroup area chern`, for the recapping of
`TauCeti.Floer.OrbitCapClass`. -/
def toOrbitCapClass (q : DiscClass x) : OrbitCapClass area chern x :=
  OrbitCapClass.toSphericalCapClass.symm
    (InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
      (QuotientAddGroup.mk' _ : sphericalClasses M 1 →+ SphericalPeriodGroup area chern)
      (SphericalCapClass.mk area chern)
      (sphericalCapClass_mk_vadd area chern) q)

theorem toOrbitCapClass_def (q : DiscClass x) :
    toOrbitCapClass area chern q = OrbitCapClass.toSphericalCapClass.symm
      (InducedAddTorsor.lift (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
        (QuotientAddGroup.mk' _ : sphericalClasses M 1 →+ SphericalPeriodGroup area chern)
        (SphericalCapClass.mk area chern)
        (sphericalCapClass_mk_vadd area chern) q) :=
  (rfl)

/-- The comparison sends the disc class of a raw cap to its cap class. -/
@[simp]
theorem toOrbitCapClass_mk (D : RawCap (orbitLoop x)) :
    toOrbitCapClass area chern (mk D) =
      OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk area chern D) := by
  rw [toOrbitCapClass_def, mk_def]
  exact congrArg _ ((InducedAddTorsor.lift_mk _ _ _ _ D 0).trans (by rw [map_zero, zero_vadd]))

/-- **The comparison turns the plan's recapping into Tau Ceti's**: translating a disc class by a
spherical class `h` translates its image by minus the class of `h` in the period group, for the
recapping of `TauCeti.Floer.OrbitCapClass`. -/
@[simp]
theorem toOrbitCapClass_vadd (h : sphericalClasses M 1) (q : DiscClass x) :
    toOrbitCapClass area chern (h +ᵥ q) =
      (-(h : SphericalPeriodGroup area chern)) +ᵥ toOrbitCapClass area chern q := by
  apply OrbitCapClass.toSphericalCapClass.injective
  rw [OrbitCapClass.toSphericalCapClass_vadd, neg_neg, toOrbitCapClass_def, toOrbitCapClass_def,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (InducedAddTorsor.lift_vadd _ _ _ _ h q).trans (by rw [QuotientAddGroup.mk'_apply])

/-- The comparison sends the constant disc class of a constant orbit to Tau Ceti's constant cap
class. -/
@[simp]
theorem toOrbitCapClass_const (hx : ∀ t, x.val t = x.val 0) :
    toOrbitCapClass area chern (const hx) = OrbitCapClass.const area chern hx := by
  rw [const_def, toOrbitCapClass_mk, OrbitCapClass.const_def]

end toOrbitCapClass

end DiscClass

variable [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

/-- The **capped orbits** of a time-dependent Hamiltonian `H`: the pairs of a contractible
`1`-periodic orbit `x` of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` (so that
`ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`), and a disc class of `x`. The spherical classes act
on the disc class. -/
abbrev DiscCappedOrbit (ω : SmoothTwoForm I M) (H : ℝ → M → ℝ) : Type :=
  Σ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1, DiscClass x

namespace DiscCappedOrbit

variable {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}

/-- Translating a capped orbit by a spherical class does not change its orbit. -/
@[simp]
theorem vadd_fst (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) : (h +ᵥ p).1 = p.1 :=
  (rfl)

/-- Translating a capped orbit by a spherical class translates its disc class. -/
@[simp]
theorem vadd_snd (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) : (h +ᵥ p).2 = h +ᵥ p.2 :=
  (rfl)

/-- The orbit of a capped orbit, as a `1`-periodic solution of any class of loops. -/
def solution (p : DiscCappedOrbit ω H) :
    periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 :=
  Set.inclusion contractiblePeriodicSolutions_subset p.1

/-- The solution of a capped orbit is its orbit. -/
@[simp]
theorem coe_solution (p : DiscCappedOrbit ω H) : (p.solution : ℝ → M) = p.1 :=
  (rfl)

/-- The solution of a capped orbit is the image of its orbit under the inclusion of the
contractible `1`-periodic solutions into all `1`-periodic solutions. -/
theorem solution_def (p : DiscCappedOrbit ω H) :
    p.solution = Set.inclusion contractiblePeriodicSolutions_subset p.1 :=
  (rfl)

/-- Translating a capped orbit by a spherical class does not change its solution. -/
@[simp]
theorem solution_vadd (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) :
    (h +ᵥ p).solution = p.solution :=
  (rfl)

/-- **Finitely many capped orbits up to the spherical classes.** Let `M` be a compact boundaryless
manifold modelled on a finite-dimensional space, `ω` a nondegenerate two-form on it and `H` a
jointly `C²` time-dependent Hamiltonian. If every contractible `1`-periodic orbit `γ` of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` is nondegenerate, in the sense that `γ 0` is a
nondegenerate fixed point of the time-one map, then the capped orbits of `H` fall into finitely
many orbits of the spherical classes. -/
theorem finite_quotient [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [CompactSpace M] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry H))
    (hnd : ∀ γ ∈ contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H t)) 0 1) (γ 0)) :
    Finite (AddAction.orbitRel.Quotient (sphericalClasses M 1) (DiscCappedOrbit ω H)) := by
  have := (hω.finite_contractiblePeriodicSolutions_hamiltonianVectorField
    (H := fun t ↦ -H t) hH.neg hnd).to_subtype
  infer_instance

section toCappedOrbit

variable [PathConnectedSpace M]
  (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ)
  (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)

/-- The **comparison with Tau Ceti's capped orbits**, on a path-connected `M`: the capped orbit
`⟨x, q⟩` goes to Tau Ceti's capped orbit `⟨x, q'⟩` of the same field
`X_{H_t} = ω.hamiltonianVectorField (-H_t)`, for the image `q'` of `q` in Tau Ceti's cap classes
`TauCeti.Floer.OrbitCapClass area chern x`
(`SymplecticGeometry.Floer.DiscClass.toOrbitCapClass`). -/
def toCappedOrbit (p : DiscCappedOrbit ω H) :
    CappedOrbit area chern (fun t ↦ ω.hamiltonianVectorField (-H t)) :=
  ⟨p.1, DiscClass.toOrbitCapClass area chern p.2⟩

/-- The comparison with Tau Ceti's capped orbits keeps the orbit. -/
@[simp]
theorem toCappedOrbit_fst (p : DiscCappedOrbit ω H) : (toCappedOrbit area chern p).1 = p.1 :=
  (rfl)

/-- The comparison with Tau Ceti's capped orbits sends `⟨x, q⟩` to `x` with the image of `q` in
Tau Ceti's cap classes. -/
@[simp]
theorem toCappedOrbit_mk
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (q : DiscClass x) :
    toCappedOrbit area chern ⟨x, q⟩ = ⟨x, DiscClass.toOrbitCapClass area chern q⟩ :=
  (rfl)

/-- **The comparison turns the plan's recapping into Tau Ceti's**: translating a capped orbit by a
spherical class `h` translates its image by minus the class of `h` in the period group
`TauCeti.Floer.SphericalPeriodGroup area chern`. -/
@[simp]
theorem toCappedOrbit_vadd (h : sphericalClasses M 1) (p : DiscCappedOrbit ω H) :
    toCappedOrbit area chern (h +ᵥ p) =
      (-(h : SphericalPeriodGroup area chern)) +ᵥ toCappedOrbit area chern p := by
  obtain ⟨x, q⟩ := p
  rw [Sigma.vadd_mk]
  exact congrArg (Sigma.mk x) (DiscClass.toOrbitCapClass_vadd area chern h q)

end toCappedOrbit

section action

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
  {σ : RoughForm I M ℝ 2} (hσ : IsSmoothForm I 1 σ) (hdσ : mextDeriv σ = 0)
  {area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  (harea : ∀ y a, area (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)

/-- The **action of a capped orbit** `⟨x, ⟦(D, h)⟧⟩`, for a closed `C¹` two-form `σ` whose
integral over spheres is `area` of their Hurewicz classes (`harea`): minus Tau Ceti's action
`TauCeti.Floer.RawCap.action` of the raw cap `D` for the Hamiltonian `-H`, plus the area of the
spherical class `h`. On the class of a smooth based cap it is `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ` for
the disc `x̄` that the cap sweeps from its centre to `x`
(`SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc`).

The action functional of Floer theory is the case `σ = ω` of a closed `ω`, with
`hσ := SmoothForm.isSmoothForm_of_leInfty ω 1`; for another closed form `σ` the function
obeys the same recapping law but takes other values.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the action of
the capped orbits. -/
def action (p : DiscCappedOrbit ω H) : ℝ :=
  InducedAddTorsor.lift (A := Additive (π_ 2 M (p.1.val 0))) (hurewiczSphericalHom _ 1)
    (area.comp (sphericalClasses M 1).subtype)
    (fun D ↦ -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX p.1) D)
    (fun a D ↦ by
      rw [RawCap.action_vadd hσ hdσ, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
        coe_hurewiczSphericalHom, harea, vadd_eq_add]
      ring)
    p.2

/-- The action of the capped orbit of a pair `(D, h)` of a raw cap and a spherical class: minus
the action of `D` for `-H`, plus the area of `h`. -/
@[simp]
theorem action_mk (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) (h : sphericalClasses M 1) :
    action hX hσ hdσ harea
        ⟨x, InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1) D h⟩ =
      -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX x) D + area h := by
  rw [action, InducedAddTorsor.lift_mk, vadd_eq_add, AddMonoidHom.comp_apply,
    AddSubgroup.subtype_apply, add_comm]

/-- The action of the capped orbit of the disc class of a raw cap `D`: minus the action of `D`
for `-H`. -/
@[simp]
theorem action_discClass_mk
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) :
    action hX hσ hdσ harea ⟨x, DiscClass.mk D⟩ =
      -RawCap.action σ (-H) (exists_isSmoothBasedCap_orbitLoop hX x) D := by
  rw [DiscClass.mk_def, action_mk, ZeroMemClass.coe_zero, map_zero, add_zero]

/-- **The recapping law.** Translating the disc class `q` of a capped orbit by a spherical class
`h`, that is replacing `x̄` by `x̄ - h`, raises its action by the area of `h`. -/
@[simp]
theorem action_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (h : sphericalClasses M 1) (q : DiscClass x) :
    action hX hσ hdσ harea ⟨x, h +ᵥ q⟩ = action hX hσ hdσ harea ⟨x, q⟩ + area h :=
  (InducedAddTorsor.lift_vadd _ _ _ _ h q).trans (add_comm _ _)

/-- Capped orbits of equal Hamiltonians `H = H'` that are heterogeneously equal have the same
action. -/
theorem action_congr_heq {H' : ℝ → M → ℝ}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    (e : H = H') {p : DiscCappedOrbit ω H} {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    action hX hσ hdσ harea p = action hX' hσ hdσ harea p' := by
  subst e; cases hp; rfl

/-- **The action of a smooth cap.** On the disc class of a smooth based cap `u` of the orbit `x`,
the action is `∫₀¹ H_t(x(t)) dt - ∫ x̄^* σ`, for the disc `x̄ = u ∘ (1 - s, t)` swept by `u` from
its centre to `x`. For `σ = ω`, with `ω` closed and
`hσ := SmoothForm.isSmoothForm_of_leInfty ω 1`, this is the action functional
`∫₀¹ H_t(x(t)) dt - ∫ x̄^* ω` of Floer theory. -/
theorem action_mk_disc
    {x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1}
    {u : ℝ × ℝ → M} (hu : IsSmoothBasedCap I (orbitLoop x) u) :
    action hX hσ hdσ harea ⟨x, DiscClass.mk hu.homotopyClass⟩ =
      (∫ t in 0..1, H t (u (0, t))) -
        rectangleIntegral σ (u ∘ Prod.map (fun s ↦ 1 - s) id) (0, 0) (1, 1) := by
  rw [action_discClass_mk, RawCap.action_homotopyClass hσ hdσ (-H) hu, cappedLoopAction_def]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  ring

/-- **The action is minus Tau Ceti's**: on a path-connected `M`, the action of a capped orbit `p`
is minus Tau Ceti's capped action `TauCeti.Floer.CappedOrbit.action`, for the Hamiltonian `-H`, of
its image `toCappedOrbit area chern p`, for any `chern`. -/
theorem action_eq_neg_action_toCappedOrbit [PathConnectedSpace M]
    (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℤ) (p : DiscCappedOrbit ω H) :
    action hX hσ hdσ harea p =
      -CappedOrbit.action hX hσ hdσ harea (-H) (toCappedOrbit area chern p) := by
  obtain ⟨x, q⟩ := p
  obtain ⟨h, D, rfl⟩ := DiscClass.exists_vadd_mk q
  simp [CappedOrbit.action_def]

end action

section grading

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
  (hω : ω.IsSymplectic) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
  (chern : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ)
  (hc : ∀ y a, chern (hurewiczIntHom M y 1 a) = hω.isNondegenerate.firstChernHom y a)

/-- The **Conley–Zehnder index of a raw cap** `D` of a contractible orbit `x` of `X_{H_t}`: Tau
Ceti's index `TauCeti.Floer.RawCap.conleyZehnderIndex` of the linearized flow along the loop of `x`
(`TauCeti.orbitLinearizedFlow`), read in a symplectic frame that extends over `D`. This is the real
number whose nearest integer enters the grading. -/
def rawCapConleyZehnderIndex
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) : ℝ :=
  RawCap.conleyZehnderIndex hω.isNondegenerate (exists_isSmoothBasedCap_orbitLoop hX x)
    (continuous_orbitLinearizedFlow (hX.of_le ENat.LEInfty.out) x)
    (SmoothTwoForm.eval₂_orbitLinearizedFlow hω.isClosed
      (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
      (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out) x) D

/-- The Conley–Zehnder index of a raw cap is Tau Ceti's index of the raw cap
(`TauCeti.Floer.RawCap.conleyZehnderIndex`) for the linearized flow along the orbit. -/
theorem rawCapConleyZehnderIndex_def
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) :
    rawCapConleyZehnderIndex hX hω hH x D =
      RawCap.conleyZehnderIndex hω.isNondegenerate (exists_isSmoothBasedCap_orbitLoop hX x)
        (continuous_orbitLinearizedFlow (hX.of_le ENat.LEInfty.out) x)
        (SmoothTwoForm.eval₂_orbitLinearizedFlow hω.isClosed
          (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
          (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out) x) D :=
  (rfl)

/-- Gluing a sphere `a` to a raw cap lowers its Conley–Zehnder index by twice the first Chern
number of `a`. -/
@[simp]
theorem rawCapConleyZehnderIndex_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (a : Additive (π_ 2 M (x.val 0))) (D : RawCap (orbitLoop x)) :
    rawCapConleyZehnderIndex hX hω hH x (a +ᵥ D) =
      -2 * (hω.isNondegenerate.firstChernHom (x.val 0) a : ℝ) +
        rawCapConleyZehnderIndex hX hω hH x D := by
  rw [rawCapConleyZehnderIndex_def, rawCapConleyZehnderIndex_def, RawCap.conleyZehnderIndex_vadd]

/-- The **grading** of a capped orbit: on `⟨x, ⟦(D, h)⟧⟩` it is `n - round (CZ(D)) + 2 c₁(h)`, where
`2 n` is the dimension of `M`, `CZ(D)` is the Conley–Zehnder index of the raw cap `D`
(`SymplecticGeometry.Floer.DiscCappedOrbit.rawCapConleyZehnderIndex`) for the linearized flow of
the Hamiltonian vector fields `X_{H_t}` of the orbits, and `c₁ = chern` is the first Chern number
on spherical classes (`hc`). Tau Ceti's grading `μ` of the class of `D`, for the Hamiltonian `-H`,
is `round (CZ(D))` (`TauCeti.Floer.CappedOrbit.grading_eq_round`), so this is `n - μ`, shifted by
`2 c₁(h)`. It is well defined since gluing a sphere `a` to `D` lowers `CZ(D)` by the even integer
`2 c₁(a)` (`SymplecticGeometry.Floer.DiscCappedOrbit.rawCapConleyZehnderIndex_vadd`). -/
def grading (p : DiscCappedOrbit ω H) : ℤ :=
  InducedAddTorsor.lift (A := Additive (π_ 2 M (p.1.val 0))) (hurewiczSphericalHom _ 1)
    (2 • chern.comp (sphericalClasses M 1).subtype)
    (fun D ↦ ((Module.finrank ℝ E / 2 : ℕ) : ℤ) - round (rawCapConleyZehnderIndex hX hω hH p.1 D))
    (fun a D ↦ by
      rw [rawCapConleyZehnderIndex_vadd, ← hc, ← coe_hurewiczSphericalHom]
      have : (-2 * ((chern (hurewiczSphericalHom (p.1.val 0) 1 a) : ℤ) : ℝ)) =
          ((-2 * chern (hurewiczSphericalHom (p.1.val 0) 1 a) : ℤ) : ℝ) := by push_cast; ring
      rw [this, round_intCast_add, vadd_eq_add]
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
      ring)
    p.2

/-- The grading on a representative: `⟨x, ⟦(D, h)⟧⟩` has grading `n - round (CZ(D)) + 2 c₁(h)`. -/
theorem grading_mk (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) (h : sphericalClasses M 1) :
    grading hX hω hH chern hc
        ⟨x, InducedAddTorsor.mk (A := Additive (π_ 2 M (x.val 0))) (hurewiczSphericalHom _ 1)
          D h⟩ =
      ((Module.finrank ℝ E / 2 : ℕ) : ℤ) - round (rawCapConleyZehnderIndex hX hω hH x D) +
        2 * chern h := by
  rw [grading, InducedAddTorsor.lift_mk, vadd_eq_add]
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
  ring

/-- **The grading of the class of a raw cap** `D` is `n` minus Tau Ceti's grading
`TauCeti.Floer.CappedOrbit.grading` of the capped orbit of `D` for the Hamiltonian `-H`, for any
area homomorphism `area` of its period group. -/
theorem grading_discClass_mk
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ)
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (D : RawCap (orbitLoop x)) :
    grading hX hω hH chern hc ⟨x, DiscClass.mk D⟩ =
      ((Module.finrank ℝ E / 2 : ℕ) : ℤ) -
        CappedOrbit.grading hX hω
          (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
          (fun t ↦ (hH t).neg) hc
          ⟨x, OrbitCapClass.toSphericalCapClass.symm (SphericalCapClass.mk area chern D)⟩ := by
  rw [DiscClass.mk_def, grading_mk, ZeroMemClass.coe_zero, map_zero, mul_zero, add_zero,
    CappedOrbit.grading_def, Equiv.apply_symm_apply, SphericalCapClass.grading_def,
    SphericalCapClass.conleyZehnderIndex_mk, rawCapConleyZehnderIndex_def]

/-- **The recapping law of the grading.** Translating the disc class `q` of a capped orbit
`⟨x, q⟩` by a spherical class `h` raises its grading by `2 c₁(h)`. -/
@[simp]
theorem grading_vadd
    (x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    (h : sphericalClasses M 1) (q : DiscClass x) :
    grading hX hω hH chern hc ⟨x, h +ᵥ q⟩ = grading hX hω hH chern hc ⟨x, q⟩ + 2 * chern h := by
  rw [grading, grading, InducedAddTorsor.lift_vadd, vadd_eq_add]
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
  ring

/-- Capped orbits of equal Hamiltonians `H = H'` that are heterogeneously equal have the same
grading. -/
theorem grading_congr_heq {H' : ℝ → M → ℝ}
    (hX' : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H' p.1) p.2⟩ : TangentBundle I M)))
    (hH' : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H' t)) (e : H = H') {p : DiscCappedOrbit ω H}
    {p' : DiscCappedOrbit ω H'} (hp : p ≍ p') :
    grading hX hω hH chern hc p = grading hX' hω hH' chern hc p' := by
  subst e; cases hp; rfl

/-- **The grading is `n` minus Tau Ceti's**: on a path-connected `M`, the grading of a capped
orbit `p` is `n - μ`, where `2 n` is the dimension of `M` and `μ` is Tau Ceti's grading
`TauCeti.Floer.CappedOrbit.grading`, for the Hamiltonian `-H`, of its image
`toCappedOrbit area chern p`, for any `area`. -/
theorem grading_eq_sub_grading_toCappedOrbit [PathConnectedSpace M]
    (area : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M) →+ ℝ) (p : DiscCappedOrbit ω H) :
    grading hX hω hH chern hc p =
      ((Module.finrank ℝ E / 2 : ℕ) : ℤ) -
        CappedOrbit.grading hX hω
          (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
          (fun t ↦ (hH t).neg) hc (toCappedOrbit area chern p) := by
  obtain ⟨x, q⟩ := p
  obtain ⟨h, D, rfl⟩ := DiscClass.exists_vadd_mk q
  rw [grading_vadd, ← Sigma.vadd_mk, toCappedOrbit_vadd, toCappedOrbit_mk, Sigma.vadd_mk,
    CappedOrbit.grading_vadd, DiscClass.toOrbitCapClass_mk,
    grading_discClass_mk hX hω hH chern hc area]
  simp [PeriodGroup.degree_apply]
  ring

/-- **The normalization of the grading.** Let `ω` be a symplectic form on a compact boundaryless
manifold `M` and `f` a Morse function on `M`. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and
the Hamiltonian `H t = ε f`, every contractible `1`-periodic orbit `x` of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` stays at a critical point `p = x 0` of `f`, and the
capped orbit of `x` with the class of the constant disc at `p` has grading the Morse index
`ind_p(f)`.

The bound `ε₀` depends on `f`: the statement is for the multiples `ε f` of one Morse function, not
for all Morse functions that are small in `C²` with one bound.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the
normalization of the grading. -/
theorem exists_pos_forall_grading_const_eq_manifoldMorseIndex [CompactSpace M] {f : M → ℝ}
    (hf : IsMorse I f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {H : ℝ → M → ℝ}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
        (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t)), (∀ t, H t = ε • f) →
        ∀ x : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
          ∃ hx : ∀ t, x.val t = x.val 0, x.val 0 ∈ criticalPoints I f ∧
            grading hX hω hH chern hc
                ⟨x, DiscClass.const hx⟩ =
              manifoldMorseIndex I f (x.val 0) := by
  -- Tau Ceti's normalization for `-f`, whose Hamiltonian `ε (-f) = -H` has the fields `X_{H_t}`.
  obtain ⟨ε₀, hε₀, hTC⟩ := CappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex_sub
    (ω := 0) hω hc hf.neg
  refine ⟨ε₀, hε₀, fun ε hε hεle H hX hH hHε x ↦ ?_⟩
  obtain ⟨hx, hcrit, hgr⟩ := hTC ε hε hεle hX (Ham := fun t ↦ -H t)
    (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
    (fun t ↦ (hH t).neg) (fun t ↦ by rw [hHε, smul_neg]) x
  rw [criticalPoints_neg] at hcrit
  refine ⟨hx, hcrit, ?_⟩
  -- `ind_p(-f) + ind_p(f) = 2 n` turns Tau Ceti's `ind_p(-f) - n` into `n - ind_p(f)`.
  have hsum := (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
    hcrit).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  have hev : 2 ∣ Module.finrank ℝ E := even_iff_two_dvd.1
    (SymplecticForm.even_finrank (V := E) (hω.isNondegenerate.symplecticFormAt (x.val 0)))
  rw [DiscClass.const_def, grading_discClass_mk hX hω hH chern hc 0,
    ← OrbitCapClass.const_def 0 chern hx, hgr]
  omega

end grading

end DiscCappedOrbit

end SymplecticGeometry.Floer

end

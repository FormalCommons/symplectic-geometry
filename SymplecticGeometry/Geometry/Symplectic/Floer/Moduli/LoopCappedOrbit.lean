/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Torsor.Sigma
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Smooth
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass
public import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Period
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Orbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.ReferenceLoop
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Trans
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Cap.CylinderIndex
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.CylinderTrans
import SymplecticGeometry.Geometry.Symplectic.Manifold.CylinderChernNumber
import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
import SymplecticGeometry.Topology.Homotopy.Path
import TauCeti.Geometry.Symplectic.Floer.Cap.Disc
import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Torus

/-!
# Periodic solutions of a class of loops, capped by classes of cylinders

Fix reference loops `R : SymplecticGeometry.Floer.ReferenceLoops I ω` on a manifold `M` with a
two-form `ω`, a time-dependent Hamiltonian `H` and a free homotopy class
`c : ZerothHomotopy C(AddCircle (1 : ℝ), M)` of loops. The one-periodic solutions of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` (the sign of `Orbit.lean`, so that
`ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`) whose loops `TauCeti.periodicSolutionLoop` lie in
`c` are capped by classes of cylinders from the reference loop `R.point c` of `c` to them, in the
sense of `SymplecticGeometry.CylinderClass`. The torus classes `SymplecticGeometry.torusClasses c`
act on the cappings, and so on these capped solutions, freely and with the solutions in `c` as
orbits.

The torsor of `CylinderClass/Torsor.lean` on the classes of cylinders from `R.point c` is
indexed by `torusClasses (ZerothHomotopy.mk (R.point c))`; it is moved to `torusClasses c` along
`SymplecticGeometry.torusClasses_congr` and `R.mk_point c`. A torus class `h` acts by
`h +ᵥ (x, x̄) = (x, x̄ - h)`, that is, by the translation by `-h` of the torsor: its difference
with `x̄` is `-h` (`SymplecticGeometry.Floer.LoopCappedOrbit.coe_vadd_snd_vsub_snd`). Ginzburg and
Gürel identify cappings by a coarser relation than that of `CylinderClass/Basic.lean`; that file
says how the two differ.

`LoopCappedOrbit R H c` is a structure, not a sigma type, so that Mathlib's fibrewise action on
a sigma type, by `+h` and of the torus classes of `R.point c`, is not an instance on it. It is
equivalent to the sigma type of the cappings over the solutions
(`SymplecticGeometry.Floer.LoopCappedOrbit.toSigma`), which carries an action by `-h`
(`SymplecticGeometry.Floer.LoopCappedOrbit.toSigma_vadd`), and freeness, the orbits and their
finiteness come from `SymplecticGeometry/Algebra/Torsor/Sigma.lean` through that equivalence,
whose map of orbit spaces is Tau Ceti's `TauCeti.AddAction.orbitRelQuotientCongr`.

The action `∫₀¹ H_t(x(t)) dt - ∫ x̄^* ω` of a capped solution `(x, x̄)` is Tau Ceti's
`TauCeti.cylinderAction` for `-H`, measured against a smooth cylinder representing `x̄`, given by
`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`, run backwards so that it starts along
the loop of `x`. For a closed `ω`, it is `∫₀¹ H_t(x(t)) dt` minus the area
`SymplecticGeometry.CylinderClass.area` of `ω` on `x̄`
(`SymplecticGeometry.Floer.LoopCappedOrbit.action_eq_sub_area`). Since the area may be computed on
any smooth representative (`SymplecticGeometry.CylinderClass.area_eq`), so may the action, and the
recapping law comes from `SymplecticGeometry.CylinderClass.area_vadd`: the torus class `h` changes
the area of the capping by minus the period `TauCeti.closedFormSingularHomologyPeriod` of `ω` on
`h`, so it raises the action by that period.

The grading of `(x, x̄)` is `n - round (CZ)`, `2 n` the dimension of `M`, as for
`SymplecticGeometry.Floer.DiscCappedOrbit.grading`. Tau Ceti's cylinders run from a loop to the
reference loop, so `CZ` is Tau Ceti's index `TauCeti.IsSmoothCylinder.conleyZehnderIndex` of the
linearized flow `TauCeti.linearizedFlowAlong` along `x`, through a smooth cylinder from the loop
of `x` to `R.point c` that represents the reversed capping `x̄.symm`
(`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`), in the frame `R.frame c`. The index
is rounded before the grading is shown not to depend on the cylinder. The cylinder-change law
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_chernHomologyHom` of
`CylinderChernNumber.lean` shows that two cylinders change the index by twice the Chern
homomorphism of the difference of their classes; this gives both that independence and the
recapping law `grading_vadd`.

The index `SymplecticGeometry.Floer.LoopCappedOrbit.frameConleyZehnderIndex` of a solution `x`
read in a loop `ψ` of unitary frames along it can be computed from `ψ` alone: write
`ψ t = Φ(t) ∘ Ψ t` with the linearized flow `Φ` along `x`; then it is the index of the
propagator of the trivialized coefficient of `Ψ`
(`LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame`).
This applies Tau Ceti's
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft`.

Another choice `R'` of reference loops gives the same capped solutions up to a bijection
`SymplecticGeometry.Floer.LoopCappedOrbit.changeReference δ`, for a class `δ` of cylinders from
`R'.point c` to `R.point c`: it puts `δ` in front of every capping. It commutes with the torus
classes, since putting a class in front keeps differences of cappings
(`SymplecticGeometry.CylinderClass.trans_vadd`). It lowers the action by the area of `ω` on `δ`,
since areas add under concatenation (`SymplecticGeometry.CylinderClass.area_trans`). For the
grading, the reversed capping from `R'` is the reversed capping from `R` followed by a smooth
cylinder `v` representing `δ.symm`, glued to it by
`SymplecticGeometry.CylinderClass.exists_mk_eq_trans_rectangleTrans`. The index through the
glued cylinder, in the frame of `R'`, is the index through the first one in the frame of `R'`
carried over `v`
(`TauCeti.IsSmoothCylinder.conleyZehnderIndex_trans_of_isCylinderFrame`), and Tau Ceti's
`TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_add_maslovIndex` compares that frame with the frame
of `R` along `R.point c`; so the grading drops by twice a Maslov index that depends on `v` and its
frame only.

On a class `c` that contains a constant loop, the reference loop is the constant loop at
`m = R.point c 0` (`SymplecticGeometry.Floer.ReferenceLoops.point_eq_const`), the solutions of `c`
are contractible, and a capping is a class of cylinders from the constant loop at `m`, that is,
of discs. `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit` sends a capped solution
to the disc-capped orbit of `Orbit.lean` given by
`SymplecticGeometry.Floer.DiscClass.ofCylinderClass`. It is injective, and bijective on a
path-connected manifold, by the corresponding properties of `DiscClass.ofCylinderClass`. The
action of a torus class `h` goes to the action of the spherical class `-h`: the former translates
the capping by `-h`, and `DiscClass.ofCylinderClass` turns a translation of a class of cylinders
into the same translation of its disc class
(`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_vsub_ofCylinderClass`), which comes from the
comparison of the torus class of a self-cylinder of the constant loop with the Hurewicz class of
the sphere it closes up to.

To compare quantities of the two sides, each solution of such a class gets one capping built from
a smooth based cap `u` of its loop, centred at `x 0`, and a smooth curve `ℓ` from `x 0` to
`m` (`SymplecticGeometry.Floer.LoopCappedOrbit.exists_contMDiff_curve_point`): the class of the
glued smooth cylinder `TauCeti.rectangleTrans u (fun q ↦ ℓ q.1)`, run backwards. Read from the
constant loop at `m`, it is the capping `TauCeti.Floer.IsSmoothBasedCap.orbitCylinderClass` of `u`
along the reverse of `ℓ`, whose disc class is the class of `u`, since moving the centre along the
constant loops of a path keeps the disc class
(`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_orbitCylinderClass`).
Through this capping the index of `x` in the constant frame `R.frame c` is the index of the cap
`u` (`SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex_rectangleTrans`), so
the two gradings agree on it; both change by the same amount under a torus class `h`, which
`toDiscCappedOrbit` sends to `-h`, and so the comparison preserves the grading
(`SymplecticGeometry.Floer.LoopCappedOrbit.grading_toDiscCappedOrbit`), with `-chernHomologyHom`
as the Chern homomorphism of the disc-capped orbits.
The normalization of the grading for small multiples of a Morse function on such a class
(`SymplecticGeometry.Floer.LoopCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`)
is read through this comparison from
`SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`.

On a compact boundaryless manifold with a closed `ω`, the comparison keeps the action
(`SymplecticGeometry.Floer.LoopCappedOrbit.action_toDiscCappedOrbit`), the disc-capped orbits
being given the action of `ω` with the area `-closedFormSingularHomologyPeriod ω` of spherical
classes. Both sides move by the same amount under a change of capping, so one capping per
solution `x` suffices, the same as above (`TauCeti.Floer.IsSmoothBasedCap.orbitCylinderClass`):
the cylinder of the constant loops along a path from `m` to `x 0`, which has area `0`
(`SymplecticGeometry.CylinderClass.area_mk_toHomotopyConst`), followed by a smooth based cap of
`x` run backwards (`TauCeti.Floer.exists_isSmoothBasedCap_orbitLoop`,
`TauCeti.Floer.IsSmoothBasedCap.orbitHomotopy`). Its disc class is that of
the cap (`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_orbitCylinderClass`), on which
`SymplecticGeometry.Floer.DiscCappedOrbit.action_mk_disc` computes the action, and its area is
the integral of `ω` over the cap (`SymplecticGeometry.CylinderClass.area_orbitCylinderClass`).

## Main definitions

* `SymplecticGeometry.Floer.LoopCappedOrbit R H c`: the one-periodic solutions whose loops lie in
  `c`, each with a class of cylinders from `R.point c` to its loop.
* `SymplecticGeometry.Floer.LoopCappedOrbit.solution`: the periodic solution of a capped solution.
* The action of `torusClasses c` on `LoopCappedOrbit R H c`, with
  `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_fst` and
  `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_snd`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.toSigma`: the equivalence with the sigma type of the
  cappings over the solutions.
* `SymplecticGeometry.Floer.LoopCappedOrbit.addOrbitRelQuotientEquiv`: the orbits of the action
  are the periodic solutions whose loops lie in `c`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action`: the action of a capped solution.
* `SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex`: the Conley–Zehnder index
  of a periodic solution through a smooth cylinder to the reference loop.
* `SymplecticGeometry.Floer.LoopCappedOrbit.frameConleyZehnderIndex`: the Conley–Zehnder index
  of a periodic solution read in a symplectic frame along its loop.
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading`: the grading of a capped solution.
* `SymplecticGeometry.Floer.LoopCappedOrbit.changeReference`: the bijection between the capped
  solutions for two choices of reference loops.
* `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit`: on a class of constant loops,
  the capped solutions as disc-capped orbits.

## Main results

* `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_eq_self_iff`: the action is free, also as an
  instance of Mathlib's `IsCancelVAdd`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.addOrbitRel_iff`: two capped solutions lie in one
  orbit exactly when their solutions agree.
* `SymplecticGeometry.Floer.LoopCappedOrbit.finite_quotient`: for a nondegenerate Hamiltonian on a
  closed manifold there are finitely many orbits, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_eq_sub_area`: for a closed `ω`, the action is
  the Hamiltonian term minus the area of the capping.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_eq`: the action on any smooth representative
  of the capping.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_vadd`: a torus class `h` raises the action by
  the period of `ω` on `h`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex_eq_sub_of_mk`: two
  cylinders change the index by twice the Chern homomorphism of the difference of their classes.
* `LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame`:
  the index of a solution read in a loop of unitary frames is the index of the propagator of the
  trivialized coefficient of that loop relative to the linearized flow.
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading_mk`: the grading computed on any smooth
  representative of the reversed capping.
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading_vadd`: a torus class `h` raises the grading by
  `2 * chernHomologyHom h`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.changeReference_vadd`,
  `SymplecticGeometry.Floer.LoopCappedOrbit.action_changeReference` and
  `SymplecticGeometry.Floer.LoopCappedOrbit.grading_changeReference`: the change of reference loops
  commutes with the torus classes, lowers the action by the area of `δ`, and lowers the grading by
  twice a Maslov index that does not depend on the solution
  (`SymplecticGeometry.Floer.LoopCappedOrbit.exists_grading_changeReference`).
* `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit_injective`,
  `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit_vadd` and
  `SymplecticGeometry.Floer.LoopCappedOrbit.toDiscCappedOrbit_bijective`: the comparison with the
  disc-capped orbits is injective, sends the action of `h` to that of `-h`, and is bijective on a
  path-connected manifold.
* `SymplecticGeometry.Floer.LoopCappedOrbit.isSmoothCylinder_rectangleTrans` and
  `SymplecticGeometry.Floer.LoopCappedOrbit.exists_toDiscCappedOrbit_eq_of_isSmoothBasedCap`: on a
  class of constant loops, a smooth based cap followed by a smooth curve to the reference loop is
  a smooth cylinder, and, for a continuous curve, a capping whose disc class is that of the cap
  has as reverse the class of that cylinder.
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading_toDiscCappedOrbit`: on a class of constant
  loops, the comparison preserves the grading, with `-chernHomologyHom` as the Chern
  homomorphism of the disc-capped orbits.
* `SymplecticGeometry.Floer.LoopCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`:
  for small multiples `ε f` of a Morse function, with one bound for all reference loops and all
  classes of constant loops, a solution capped by a class whose disc class is that of the
  constant disc (`SymplecticGeometry.Floer.LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const`)
  has grading its Morse index.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_toDiscCappedOrbit`: for a closed `ω` on a
  compact manifold, the comparison with the disc-capped orbits keeps the action.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (cappings of the periodic
  orbits of a free homotopy class by cylinders from a reference loop, the action of a capped
  orbit, §2.1, and the Conley–Zehnder index in a trivialization along the reference loop extended
  over the capping)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits and its change
  `2 ⟨c₁(TM), h⟩` under a class `h`), §10.5 (the Hamiltonian `ε H₀` for a Morse function `H₀`,
  whose generators are graded by the Morse index)
-/

public section

noncomputable section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E HM : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

variable [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The torus classes of the class `c` of loops, read as the torus classes of the class of its
reference loop `R.point c`, which index the torsor of the classes of cylinders from `R.point c`
(`SymplecticGeometry.torusClasses_congr`). The underlying homology class is kept
(`SymplecticGeometry.Floer.ReferenceLoops.coe_torusClassesEquiv_apply`). -/
def ReferenceLoops.torusClassesEquiv (R : ReferenceLoops I ω)
    (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) :
    torusClasses c ≃+ torusClasses (ZerothHomotopy.mk (R.point c)) :=
  AddEquiv.addSubgroupCongr (torusClasses_congr (R.mk_point c)).symm

/-- The identification of the torus classes of `c` with those of its reference loop keeps the
homology class. -/
@[simp]
theorem ReferenceLoops.coe_torusClassesEquiv_apply (R : ReferenceLoops I ω)
    (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) (h : torusClasses c) :
    (R.torusClassesEquiv c h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = h :=
  AddEquiv.addSubgroupCongr_apply _ h

/-- The **periodic solutions of a class `c` of loops, capped by classes of cylinders**: for
reference loops `R` and a time-dependent Hamiltonian `H`, the pairs of a one-periodic solution `x`
of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` whose loop lies in `c`, and a class of cylinders
from the reference loop `R.point c` to the loop of `x`. The torus classes `torusClasses c` act on
the second component. -/
@[ext]
structure LoopCappedOrbit (R : ReferenceLoops I ω) (H : ℝ → M → ℝ)
    (c : ZerothHomotopy C(AddCircle (1 : ℝ), M)) where
  /-- The periodic solution, whose loop lies in the class `c`. -/
  fst : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
    ZerothHomotopy.mk (periodicSolutionLoop x) = c}
  /-- The capping: a class of cylinders from the reference loop of `c` to the loop of the
  solution. -/
  snd : CylinderClass (R.point c) (periodicSolutionLoop fst.val)

namespace LoopCappedOrbit

variable {R : ReferenceLoops I ω} {H : ℝ → M → ℝ} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

/-- The one-periodic solution of a capped solution, forgetting that its loop lies in `c`.

It is a reducible definition, exposed to other files, because the type of the capping `p.snd`
names the loop of the first component: `periodicSolutionLoop p.solution` must unify with it, also
when `rw` and `simp` match the implicit loops of a lemma about cylinder classes against `p.snd`,
so that statements such as `q.snd.trans β = p.snd`, for `β` a class of cylinders between the loops
of `q.solution` and `p.solution`, need no cast. -/
abbrev solution (p : LoopCappedOrbit R H c) :
    periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 :=
  p.fst.val

/-- The solution of a capped solution is the value of its first component. -/
theorem solution_def (p : LoopCappedOrbit R H c) : p.solution = p.fst.val :=
  (rfl)

/-- The solution of `(x, β)` is `x`. -/
@[simp]
theorem solution_mk
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    (⟨x, β⟩ : LoopCappedOrbit R H c).solution = x.val :=
  (rfl)

/-- A torus class `h` of `c` acts on a capped solution `(x, x̄)` by `(x, x̄ - h)`: the capping is
translated by `-h`, read as a torus class of the reference loop of `c`. -/
instance : VAdd (torusClasses c) (LoopCappedOrbit R H c) where
  vadd h p := ⟨p.fst, -R.torusClassesEquiv c h +ᵥ p.snd⟩

/-- Translating a capped solution by a torus class does not change its solution. -/
@[simp]
theorem vadd_fst (h : torusClasses c) (p : LoopCappedOrbit R H c) : (h +ᵥ p).fst = p.fst :=
  (rfl)

/-- Translating a capped solution by a torus class `h` translates its capping by `-h`. -/
@[simp]
theorem vadd_snd (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    (h +ᵥ p).snd = -R.torusClassesEquiv c h +ᵥ p.snd :=
  (rfl)

/-- Translating a capped solution `(x, β)` by a torus class `h` gives `(x, β - h)`. -/
@[simp]
theorem vadd_mk (h : torusClasses c)
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    h +ᵥ (⟨x, β⟩ : LoopCappedOrbit R H c) = ⟨x, -R.torusClassesEquiv c h +ᵥ β⟩ :=
  (rfl)

/-- Translating a capped solution by a torus class does not change its solution. -/
@[simp]
theorem solution_vadd (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    (h +ᵥ p).solution = p.solution :=
  (rfl)

/-- Translating a capped solution by a torus class `h` changes its capping by `-h`: the
difference of the two cappings is the homology class `-h`. -/
theorem coe_vadd_snd_vsub_snd (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    (((h +ᵥ p).snd -ᵥ p.snd : torusClasses (ZerothHomotopy.mk (R.point c))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = -h := by
  rw [vadd_snd, CylinderClass.vadd_vsub, AddSubgroup.coe_neg,
    ReferenceLoops.coe_torusClassesEquiv_apply]

instance : AddAction (torusClasses c) (LoopCappedOrbit R H c) where
  zero_vadd p := by
    ext1
    · rfl
    · rw [heq_iff_eq, vadd_snd, map_zero, neg_zero, zero_vadd]
  add_vadd g h p := by
    ext1
    · rfl
    · rw [heq_iff_eq, vadd_snd, vadd_snd, vadd_snd, map_add, neg_add, add_vadd]

variable (R H c) in
/-- The capped solutions of `c` as the sigma type, over the one-periodic solutions whose loops lie
in `c`, of the classes of cylinders from the reference loop of `c` to their loops. -/
def toSigma : LoopCappedOrbit R H c ≃
    Σ x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c},
      CylinderClass (R.point c) (periodicSolutionLoop x.val) where
  toFun p := ⟨p.fst, p.snd⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence with the sigma type keeps the solution and the capping. -/
@[simp]
theorem toSigma_apply (p : LoopCappedOrbit R H c) : toSigma R H c p = ⟨p.fst, p.snd⟩ :=
  (rfl)

/-- The inverse of the equivalence with the sigma type keeps the solution and the capping. -/
@[simp]
theorem toSigma_symm_apply
    (q : Σ x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c},
      CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    (toSigma R H c).symm q = ⟨q.1, q.2⟩ :=
  (rfl)

/-- The equivalence with the sigma type turns the action of a torus class `h` of `c` into the
fibrewise action of `-h`, read as a torus class of the reference loop of `c`. -/
theorem toSigma_vadd (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    toSigma R H c (h +ᵥ p) = -R.torusClassesEquiv c h +ᵥ toSigma R H c p :=
  (rfl)

/-- Over a solution whose loop lies in `c` there is a capping: a class of cylinders from the
reference loop of `c` to its loop. -/
instance (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
    ZerothHomotopy.mk (periodicSolutionLoop x) = c}) :
    Nonempty (CylinderClass (R.point c) (periodicSolutionLoop x.val)) :=
  CylinderClass.nonempty_iff.2 ((R.mk_point c).trans x.property.symm)

/-- **The torus classes act freely on the capped solutions**, stated with Mathlib's class of
cancellative actions, which for a group action means free. -/
instance : IsCancelVAdd (torusClasses c) (LoopCappedOrbit R H c) where
  left_cancel' g _ _ := (vadd_left_cancel_iff g).1
  right_cancel' g h p hgh := by
    have h' := congrArg (toSigma R H c) hgh
    rw [toSigma_vadd, toSigma_vadd] at h'
    exact (R.torusClassesEquiv c).injective (neg_injective (IsCancelVAdd.right_cancel _ _ _ h'))

/-- **The torus classes act freely on the capped solutions**: only `0` fixes a capped solution. -/
theorem vadd_eq_self_iff {h : torusClasses c} {p : LoopCappedOrbit R H c} : h +ᵥ p = p ↔ h = 0 :=
  ⟨IsCancelVAdd.eq_zero_of_vadd, fun hh ↦ hh ▸ zero_vadd _ p⟩

variable (R H c) in
/-- The equivalence with the sigma type maps the orbits of the torus classes of `c` onto the orbits
of the torus classes of the reference loop of `c`, by Tau Ceti's
`TauCeti.AddAction.orbitRelQuotientCongr` along `toSigma` and `toSigma_vadd`. -/
def addOrbitRelQuotientEquivSigma :
    AddAction.orbitRel.Quotient (torusClasses c) (LoopCappedOrbit R H c) ≃
      AddAction.orbitRel.Quotient (torusClasses (ZerothHomotopy.mk (R.point c)))
        (Σ x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
          ZerothHomotopy.mk (periodicSolutionLoop x) = c},
          CylinderClass (R.point c) (periodicSolutionLoop x.val)) :=
  AddAction.orbitRelQuotientCongr ((R.torusClassesEquiv c).trans (AddEquiv.neg _))
    (toSigma R H c) fun h p ↦ by
      rw [toSigma_vadd, AddEquiv.trans_apply, AddEquiv.neg_apply]

/-- The equivalence of orbit spaces sends the orbit of a capped solution to the orbit of its image
in the sigma type. -/
@[simp]
theorem addOrbitRelQuotientEquivSigma_mk (p : LoopCappedOrbit R H c) :
    addOrbitRelQuotientEquivSigma R H c
      (Quotient.mk (AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c)) p) =
        Quotient.mk (AddAction.orbitRel _ _) (toSigma R H c p) :=
  AddAction.orbitRelQuotientCongr_mk _ _ _ p

/-- **The orbits of the torus classes are the solutions**: two capped solutions lie in one orbit
of `torusClasses c` exactly when their periodic solutions agree. -/
theorem addOrbitRel_iff {p q : LoopCappedOrbit R H c} :
    AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c) p q ↔ p.fst = q.fst := by
  rw [← Quotient.eq (r := AddAction.orbitRel _ _),
    ← (addOrbitRelQuotientEquivSigma R H c).injective.eq_iff, addOrbitRelQuotientEquivSigma_mk,
    addOrbitRelQuotientEquivSigma_mk, Quotient.eq, Sigma.addOrbitRel_iff, toSigma_apply,
    toSigma_apply]

variable (R H c) in
/-- **The orbits of the torus classes are the solutions in `c`**: the orbit space of
`LoopCappedOrbit R H c` is equivalent to the set of one-periodic solutions whose loops lie in `c`,
by the solution of a capped solution. The inverse caps a solution by any class of cylinders
(`SymplecticGeometry.Floer.LoopCappedOrbit.addOrbitRelQuotientEquiv_symm_apply`). -/
def addOrbitRelQuotientEquiv :
    AddAction.orbitRel.Quotient (torusClasses c) (LoopCappedOrbit R H c) ≃
      {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
        ZerothHomotopy.mk (periodicSolutionLoop x) = c} :=
  (addOrbitRelQuotientEquivSigma R H c).trans Sigma.addOrbitRelQuotientEquiv

/-- The equivalence sends the orbit of a capped solution to its solution. -/
@[simp]
theorem addOrbitRelQuotientEquiv_mk (p : LoopCappedOrbit R H c) :
    addOrbitRelQuotientEquiv R H c
      (Quotient.mk (AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c)) p) = p.fst := by
  rw [addOrbitRelQuotientEquiv, Equiv.trans_apply, addOrbitRelQuotientEquivSigma_mk,
    Sigma.addOrbitRelQuotientEquiv_mk, toSigma_apply]

/-- The inverse of the equivalence sends a solution `x` to the orbit of `x` with any capping
`β`. -/
theorem addOrbitRelQuotientEquiv_symm_apply
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    (addOrbitRelQuotientEquiv R H c).symm x =
      Quotient.mk (AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c)) ⟨x, β⟩ :=
  (addOrbitRelQuotientEquiv R H c).symm_apply_eq.2 (addOrbitRelQuotientEquiv_mk ⟨x, β⟩).symm

/-- **Finitely many capped solutions up to the torus classes.** Let `M` be a compact boundaryless
manifold modelled on a finite-dimensional space, `ω` a nondegenerate two-form on it and `H` a
jointly `C²` time-dependent Hamiltonian. If every one-periodic solution `γ` of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` is nondegenerate, in the sense that `γ 0` is a
nondegenerate fixed point of the time-one map, then the capped solutions of every class `c` of
loops fall into finitely many orbits of `torusClasses c`. -/
theorem finite_quotient [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
    [CompactSpace M] (hω : ω.IsNondegenerate)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry H))
    (hnd : ∀ γ ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (-H t)) 0 1) (γ 0)) :
    Finite (AddAction.orbitRel.Quotient (torusClasses c) (LoopCappedOrbit R H c)) := by
  have := (hω.finite_periodicSolutions_hamiltonianVectorField
    (H := fun t ↦ -H t) hH.neg hnd).to_subtype
  exact .of_equiv _ (addOrbitRelQuotientEquiv R H c).symm

/-! ### Change of reference loops -/

section changeReference

variable {R' : ReferenceLoops I ω}

/-- **Change of reference loops.** For two choices `R`, `R'` of reference loops and a class `δ` of
cylinders from the reference loop `R'.point c` to `R.point c`, the bijection between the
solutions of `c` capped from `R.point c` and those capped from `R'.point c` that keeps the
solution and puts `δ` in front of the capping: `(x, x̄) ↦ (x, δ.trans x̄)`. Its inverse puts
`δ.symm` in front.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the bijection
given by another choice of reference loops and frames. -/
def changeReference (δ : CylinderClass (R'.point c) (R.point c)) :
    LoopCappedOrbit R H c ≃ LoopCappedOrbit R' H c where
  toFun p := ⟨p.fst, δ.trans p.snd⟩
  invFun q := ⟨q.fst, δ.symm.trans q.snd⟩
  left_inv := fun ⟨x, β⟩ ↦ by
    dsimp only
    rw [CylinderClass.symm_trans_trans]
  right_inv := fun ⟨x, β⟩ ↦ by
    dsimp only
    rw [CylinderClass.trans_symm_trans]

/-- The change of reference loops keeps the solution `x` and sends the capping `β` to
`δ.trans β`. -/
@[simp]
theorem changeReference_mk (δ : CylinderClass (R'.point c) (R.point c))
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    changeReference δ (⟨x, β⟩ : LoopCappedOrbit R H c) = ⟨x, δ.trans β⟩ :=
  (rfl)

/-- The change of reference loops keeps the solution. -/
@[simp]
theorem changeReference_apply_fst (δ : CylinderClass (R'.point c) (R.point c))
    (p : LoopCappedOrbit R H c) : (changeReference δ p).fst = p.fst :=
  (rfl)

/-- The change of reference loops keeps the solution. -/
@[simp]
theorem changeReference_apply_solution (δ : CylinderClass (R'.point c) (R.point c))
    (p : LoopCappedOrbit R H c) : (changeReference δ p).solution = p.solution :=
  (rfl)

/-- The change of reference loops along `δ` keeps the solution of `p` and puts `δ` in front of
its capping. -/
theorem changeReference_apply (δ : CylinderClass (R'.point c) (R.point c))
    (p : LoopCappedOrbit R H c) : changeReference δ p = ⟨p.fst, δ.trans p.snd⟩ :=
  (rfl)

/-- The inverse of the change of reference loops from `R` to `R'` along `δ` is the change from
`R'` to `R` along `δ.symm`. -/
@[simp]
theorem changeReference_symm (δ : CylinderClass (R'.point c) (R.point c)) :
    (changeReference δ).symm = (changeReference δ.symm : LoopCappedOrbit R' H c ≃ _) := by
  ext1 ⟨x, β⟩
  rw [Equiv.symm_apply_eq, changeReference_mk, changeReference_mk,
    CylinderClass.trans_symm_trans]

/-- Changing the reference loops from `R` to `R'` along `δ` and then from `R'` to `R''` along `δ'`
is the change from `R` to `R''` along `δ'.trans δ`. -/
theorem changeReference_trans {R'' : ReferenceLoops I ω}
    (δ : CylinderClass (R'.point c) (R.point c)) (δ' : CylinderClass (R''.point c) (R'.point c)) :
    (changeReference δ).trans (changeReference δ') =
      (changeReference (δ'.trans δ) : LoopCappedOrbit R H c ≃ _) := by
  ext1 ⟨x, β⟩
  simp [CylinderClass.trans_assoc]

/-- Changing the reference loops from `R` to itself along the constant class is the identity. -/
@[simp]
theorem changeReference_refl :
    changeReference (CylinderClass.refl (R.point c)) = Equiv.refl (LoopCappedOrbit R H c) := by
  ext1 ⟨x, β⟩
  rw [changeReference_mk, CylinderClass.refl_trans, Equiv.refl_apply]

/-- **The change of reference loops commutes with the torus classes**: for a torus class `h` of
`c`, acting on the solutions capped from `R.point c` and on those capped from `R'.point c`,
`changeReference δ (h +ᵥ p) = h +ᵥ changeReference δ p`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change
of reference loops commutes with the torus classes. -/
theorem changeReference_vadd (δ : CylinderClass (R'.point c) (R.point c)) (h : torusClasses c)
    (p : LoopCappedOrbit R H c) : changeReference δ (h +ᵥ p) = h +ᵥ changeReference δ p := by
  obtain ⟨x, β⟩ := p
  rw [vadd_mk, changeReference_mk, changeReference_mk, vadd_mk, CylinderClass.trans_vadd δ (by
    rw [AddSubgroup.coe_neg, AddSubgroup.coe_neg, ReferenceLoops.coe_torusClassesEquiv_apply,
      ReferenceLoops.coe_torusClassesEquiv_apply])]

end changeReference

/-- **A smooth curve from a solution to the reference loop.** For a periodic solution `x` whose
loop lies in `c`, there is a smooth curve `ℓ : ℝ → M` equal to `x 0` on `(-∞, 0]` and to
`R.point c 0` on `[1, ∞)`. The loops of `x` and `R.point c` both lie in `c`, so their values at
`0` lie in one path component of `M`, which is connected, so Tau Ceti's
`IsPreconnected.exists_contMDiff_curve` joins them. -/
theorem exists_contMDiff_curve_point
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c}) :
    ∃ ℓ : ℝ → M, ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) ℓ ∧ (∀ s ≤ 0, ℓ s = x.val.val 0) ∧
      ∀ s, 1 ≤ s → ℓ s = R.point c 0 := by
  have hj : Joined (x.val.val 0) (R.point c 0) := by
    have h := (ZerothHomotopy.mk_eq_mk_iff.1 (x.property.trans (R.mk_point c).symm)).map
      (continuous_eval_const ((0 : ℝ) : AddCircle (1 : ℝ)))
    rwa [periodicSolutionLoop_coe, QuotientAddGroup.mk_zero] at h
  exact isPathConnected_pathComponent.isConnected.isPreconnected.exists_contMDiff_curve
    (mem_pathComponent_self _) hj

/-! ### Comparison with the disc-capped orbits on a class of constant loops -/

section toDiscCappedOrbit

variable (hc : c.ContainsConst)
include hc

/-- **Loop-capped solutions of a class of constant loops as disc-capped orbits.** If `c` contains
a constant loop, its reference loop `R.point c` is the constant loop at `m = R.point c 0`, a
capped solution `(x, x̄)` of `c` has a contractible solution
(`TauCeti.mem_contractiblePeriodicSolutions_of_mk_eq`), and its capping, read as a class of
cylinders from the constant loop at `m` along that equality of loops
(`SymplecticGeometry.CylinderClass.ofEq`), gives a disc class of `x`
(`SymplecticGeometry.Floer.DiscClass.ofCylinderClass`). -/
def toDiscCappedOrbit (p : LoopCappedOrbit R H c) : DiscCappedOrbit ω H :=
  ⟨⟨p.solution.val, mem_contractiblePeriodicSolutions_of_mk_eq hc p.fst.property⟩,
    DiscClass.ofCylinderClass ((CylinderClass.ofEq (R.point_eq_const hc).symm).trans p.snd)⟩

/-- The disc-capped orbit of `(x, β)` is the contractible solution `x` with the disc class of
`β`, read as a class of cylinders from the constant loop at the point of the reference loop. -/
@[simp]
theorem toDiscCappedOrbit_mk
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) :
    toDiscCappedOrbit hc (⟨x, β⟩ : LoopCappedOrbit R H c) =
      ⟨⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩,
        DiscClass.ofCylinderClass ((CylinderClass.ofEq (R.point_eq_const hc).symm).trans β)⟩ :=
  (rfl)

/-- The disc-capped orbit of a capped solution has the same solution. -/
@[simp]
theorem coe_toDiscCappedOrbit_fst (p : LoopCappedOrbit R H c) :
    ((toDiscCappedOrbit hc p).fst : ℝ → M) = p.solution.val :=
  (rfl)

/-- The disc-capped orbit of a capped solution has that solution, as a `1`-periodic solution. -/
@[simp]
theorem solution_toDiscCappedOrbit (p : LoopCappedOrbit R H c) :
    (toDiscCappedOrbit hc p).solution = p.solution :=
  Subtype.ext (by rw [DiscCappedOrbit.coe_solution, coe_toDiscCappedOrbit_fst])

/-- **The comparison with the disc-capped orbits is injective.** -/
theorem toDiscCappedOrbit_injective :
    Function.Injective
      (toDiscCappedOrbit hc : LoopCappedOrbit R H c → DiscCappedOrbit ω H) := by
  rintro ⟨⟨x, hx⟩, β⟩ ⟨⟨y, hy⟩, β'⟩ h
  have h₁ := congrArg (fun z : DiscCappedOrbit ω H ↦ (z.fst : ℝ → M)) h
  simp only [coe_toDiscCappedOrbit_fst] at h₁
  obtain rfl : x = y := Subtype.ext h₁
  obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.1 h
  have h₃ := DiscClass.ofCylinderClass_injective (eq_of_heq h₂)
  rw [← CylinderClass.transLeft_apply, ← CylinderClass.transLeft_apply,
    Equiv.apply_eq_iff_eq] at h₃
  exact LoopCappedOrbit.ext rfl (heq_of_eq h₃)

/-- **The comparison with the disc-capped orbits is equivariant along `h ↦ -h`**: a torus class
`h` of `c`, which is a spherical class
(`SymplecticGeometry.torusClasses_le_sphericalClasses_of_const`), acts on the loop-capped
solutions by translating the capping by `-h`, and goes to the action of the spherical class `-h`
on the disc-capped orbits, which translates the disc class by `-h`. -/
theorem toDiscCappedOrbit_vadd (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    toDiscCappedOrbit hc (h +ᵥ p) =
      -AddSubgroup.inclusion (torusClasses_le_sphericalClasses_of_const hc) h +ᵥ
        toDiscCappedOrbit hc p := by
  obtain ⟨x, β⟩ := p
  rw [vadd_mk, toDiscCappedOrbit_mk, toDiscCappedOrbit_mk, Sigma.vadd_mk]
  congr 1
  rw [eq_vadd_iff_vsub_eq, DiscClass.ofCylinderClass_vsub_ofCylinderClass]
  refine Subtype.ext ?_
  rw [AddSubgroup.coe_inclusion, CylinderClass.coe_trans_vsub_trans, CylinderClass.vadd_vsub,
    AddSubgroup.coe_neg, AddSubgroup.coe_neg, AddSubgroup.coe_inclusion,
    ReferenceLoops.coe_torusClassesEquiv_apply]

/-- **On a path-connected manifold, the loop-capped solutions of the class of constant loops are
the disc-capped orbits**: the comparison is bijective. Every contractible solution has its loop in
`c`, and every disc class of it comes from a class of cylinders from the constant loop
(`SymplecticGeometry.Floer.DiscClass.ofCylinderClass_bijective_of_pathConnectedSpace`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), on a connected
manifold the solutions of the constant class capped by cylinders correspond to the contractible
solutions capped by disc classes. -/
theorem toDiscCappedOrbit_bijective [PathConnectedSpace M] :
    Function.Bijective
      (toDiscCappedOrbit hc : LoopCappedOrbit R H c → DiscCappedOrbit ω H) := by
  refine ⟨toDiscCappedOrbit_injective hc, fun ⟨x, q⟩ ↦ ?_⟩
  have hx : ZerothHomotopy.mk
      (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset x)) = c :=
    (ZerothHomotopy.containsConst_mk_iff.2 (nullhomotopic_periodicSolutionLoop x)).eq hc
  obtain ⟨β, hβ⟩ :=
    (DiscClass.ofCylinderClass_bijective_of_pathConnectedSpace (m := R.point c 0)).2 q
  obtain ⟨β, rfl⟩ := (CylinderClass.ofEq (R.point_eq_const hc).symm).transLeft.surjective β
  refine ⟨⟨⟨_, hx⟩, β⟩, ?_⟩
  rw [toDiscCappedOrbit_mk, ← CylinderClass.transLeft_apply, hβ]

/-- **A smooth based cap followed by a smooth curve is a smooth cylinder.** Let `x` be a solution
of `c`, `u` a smooth based cap of its loop (`TauCeti.Floer.IsSmoothBasedCap`), centred at `x 0`,
and `ℓ` a smooth curve from `x 0` at `s = 0` to `R.point c 0` at `s = 1`. Then
`rectangleTrans u v`, for the cylinder `v (s, t) = ℓ s` of constant loops along `ℓ`, is a smooth
cylinder from the loop of `x` to `R.point c`. -/
theorem isSmoothCylinder_rectangleTrans
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c}) {u : ℝ × ℝ → M}
    (hu : TauCeti.Floer.IsSmoothBasedCap I (orbitLoop (⟨x.val.val,
      mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩ :
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)) u)
    {ℓ : ℝ → M} (hℓ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) ℓ) (hℓ₀ : ℓ 0 = x.val.val 0)
    (hℓ₁ : ℓ 1 = R.point c 0) :
    IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x.val t) (fun t : ℝ ↦ R.point c t)
      (rectangleTrans u fun q ↦ ℓ q.1) :=
  (Floer.IsSmoothBasedCap.isSmoothCylinder_periodicSolutionLoop hu).trans
    (isSmoothCylinder_comp_fst hℓ (fun _ ↦ hℓ₀)
      fun t _ ↦ by rw [hℓ₁, R.point_apply_eq_of_const c hc (t : AddCircle (1 : ℝ))])
    fun t ↦ (hu.apply_one_eq t).trans hℓ₀.symm

/-- **A capping from a smooth based cap and a continuous curve.** Let `x` be a solution of `c`,
`u` a smooth based cap of its loop (`TauCeti.Floer.IsSmoothBasedCap`), centred at `x 0`, and `ℓ` a
continuous curve from `x 0` at `s = 0` to `R.point c 0` at `s = 1`. Then there is a capping `β`
of `x` whose disc-capped orbit has the disc class of `u` and whose reverse is the class of the
restriction `w` to `[0, 1] × ℝ` of the cylinder `rectangleTrans u v`, for the cylinder
`v (s, t) = ℓ s` of constant loops along `ℓ`. When `ℓ` is smooth, `rectangleTrans u v` is a
smooth cylinder (`isSmoothCylinder_rectangleTrans`). -/
theorem exists_toDiscCappedOrbit_eq_of_isSmoothBasedCap
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c}) {u : ℝ × ℝ → M}
    (hu : TauCeti.Floer.IsSmoothBasedCap I (orbitLoop (⟨x.val.val,
      mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩ :
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)) u)
    {ℓ : ℝ → M} (hℓ : Continuous ℓ) (hℓ₀ : ℓ 0 = x.val.val 0) (hℓ₁ : ℓ 1 = R.point c 0) :
    ∃ β : CylinderClass (R.point c) (periodicSolutionLoop x.val),
      toDiscCappedOrbit hc ⟨x, β⟩ =
        ⟨⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩,
          DiscClass.mk hu.homotopyClass⟩ ∧
      ∃ w : ContinuousMap.Homotopy (periodicSolutionLoop x.val) (R.point c),
        (∀ (s : unitInterval) (t : ℝ), w (s, t) = rectangleTrans u (fun q ↦ ℓ q.1) (s, t)) ∧
          CylinderClass.mk w = β.symm := by
  have hpt := R.point_eq_const hc
  -- The cap itself, as a cylinder from the loop of `x` to the constant loop, agrees with `u` on
  -- `[0, 1] × ℝ`.
  have hu' (s : unitInterval) (t : ℝ) :
      (Floer.IsSmoothBasedCap.orbitHomotopy hu).symm (s, t) = u (s, t) := by
    rw [ContinuousMap.Homotopy.symm_apply, Floer.IsSmoothBasedCap.orbitHomotopy_apply,
      unitInterval.coe_symm_eq, sub_sub_cancel]
  -- The cylinder of constant loops along `ℓ`, ending at the reference loop.
  let p : Path (x.val.val 0) (R.point c 0) :=
    ⟨⟨fun s ↦ ℓ s, hℓ.comp continuous_subtypeVal⟩, hℓ₀, hℓ₁⟩
  let wℓ : ContinuousMap.Homotopy (ContinuousMap.const (AddCircle (1 : ℝ)) (x.val.val 0))
      (R.point c) :=
    p.toHomotopyConst.cast rfl hpt.symm
  obtain ⟨-, W, hW, hWβ⟩ :=
    CylinderClass.exists_mk_eq_trans_rectangleTrans (w' := wℓ) (v := fun q ↦ ℓ q.1) hu'
      fun _ _ ↦ by simp [wℓ, p]
  refine ⟨(CylinderClass.mk W).symm, ?_, W, hW, (CylinderClass.symm_symm _).symm⟩
  -- Along `R.point c = const m`, the reversed cylinder along `ℓ` is the cylinder along `ℓ.symm`.
  have hℓ' : ∀ {y : C(AddCircle (1 : ℝ), M)} (h : y = ContinuousMap.const _ (R.point c 0)),
      (CylinderClass.ofEq h.symm).trans
        (CylinderClass.mk (p.toHomotopyConst.cast rfl h.symm)).symm =
          CylinderClass.mk p.symm.toHomotopyConst := by
    rintro _ rfl
    have hcast : p.toHomotopyConst.cast rfl rfl = p.toHomotopyConst (Y := AddCircle (1 : ℝ)) :=
      ContinuousMap.Homotopy.ext (ContinuousMap.Homotopy.cast_apply _ _ _)
    rw [CylinderClass.ofEq_rfl, CylinderClass.refl_trans, ← CylinderClass.mk_symm, hcast,
      Path.toHomotopyConst_symm]
  rw [toDiscCappedOrbit_mk]
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [hWβ, CylinderClass.trans_symm_rev, ← CylinderClass.trans_assoc,
    hℓ' hpt, ← CylinderClass.mk_symm, ContinuousMap.Homotopy.symm_symm,
    ← Floer.IsSmoothBasedCap.orbitCylinderClass_def hu p.symm,
    DiscClass.ofCylinderClass_orbitCylinderClass]

/-- **The capping by the constant disc.** If `c` contains a constant loop and a solution `x` of
`c` stays at `x 0`, some capping of `x` goes to the disc-capped orbit of `x` with the class
`SymplecticGeometry.Floer.DiscClass.const` of the constant disc at `x 0`. -/
theorem exists_toDiscCappedOrbit_eq_const
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (hx : ∀ t, x.val.val t = x.val.val 0) :
    ∃ β : CylinderClass (R.point c) (periodicSolutionLoop x.val),
      toDiscCappedOrbit hc ⟨x, β⟩ =
        ⟨⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩,
          DiscClass.const hx⟩ := by
  obtain ⟨ℓ, hℓ, hℓ₀, hℓ₁⟩ := exists_contMDiff_curve_point (R := R) x
  obtain ⟨β, hβ, -⟩ := exists_toDiscCappedOrbit_eq_of_isSmoothBasedCap hc x
    (TauCeti.Floer.isSmoothBasedCap_orbitLoop_const hx) hℓ.continuous (hℓ₀ 0 le_rfl)
    (hℓ₁ 1 le_rfl)
  exact ⟨β, by rw [hβ, DiscClass.const_def]⟩

end toDiscCappedOrbit


section action

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))

/-- The **action of a capped solution** `(x, x̄)`: Tau Ceti's action `TauCeti.cylinderAction` of
the loop of `x` for the Hamiltonian `-H`, measured against the cylinder `u` run backwards, from
the loop of `x` (at `s = 0`) to the reference loop of `c` (at `s = 1`), where `u` is a smooth
cylinder from the reference loop to the loop of `x` whose class is `x̄`
(`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`). For a closed `ω` this is
`∫₀¹ H_t(x(t)) dt - ∫_{[0,1]²} u^* ω` for every such `u`
(`SymplecticGeometry.Floer.LoopCappedOrbit.action_eq`), and a torus class `h` raises it by the
period of `ω` on `h` (`SymplecticGeometry.Floer.LoopCappedOrbit.action_vadd`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the action of
the capped periodic solutions. -/
def action (p : LoopCappedOrbit R H c) : ℝ :=
  cylinderAction ω.val (fun t ↦ -H t)
    ((CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
      (contMDiff_periodicSolutionLoop_coe hX p.solution) p.snd).choose ∘
        Prod.map (fun s ↦ 1 - s) id)

/-- The action is defined on the smooth cylinder chosen by
`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`, run backwards. -/
theorem action_def (p : LoopCappedOrbit R H c) :
    action hX p = cylinderAction ω.val (fun t ↦ -H t)
      ((CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
        (contMDiff_periodicSolutionLoop_coe hX p.solution) p.snd).choose ∘
          Prod.map (fun s ↦ 1 - s) id) :=
  (rfl)

/-- **The action through the area of the capping.** For a closed `ω`, the action of a capped
solution `(x, x̄)` is `∫₀¹ H_t(x(t)) dt` minus the area
`SymplecticGeometry.CylinderClass.area` of `ω` on its capping `x̄`, the class of cylinders from
the reference loop of `c` to the loop of `x`. -/
theorem action_eq_sub_area [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2)
    (p : LoopCappedOrbit R H c) :
    action hX p =
      (∫ t in (0 : ℝ)..1, H t (p.solution.val t)) - CylinderClass.area ⟨ω, hω⟩ p.snd := by
  obtain ⟨w₀, hu₀, hw₀, hw₀p⟩ := (CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.solution) p.snd).choose_spec
  set u₀ := (CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.solution) p.snd).choose
  -- The final edge of `u₀` is the solution on `[0, 1]`.
  have hint :
      ∫ t in (0 : ℝ)..1, (-H t) (u₀ (1, t)) = -∫ t in (0 : ℝ)..1, H t (p.solution.val t) := by
    simp only [Pi.neg_apply, intervalIntegral.integral_neg]
    refine congrArg Neg.neg (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [hu₀.apply_one t ht, periodicSolutionLoop_coe]
  rw [action_def, SmoothTwoForm.cylinderAction_eq_of_isSmoothCylinder hu₀.comp_prodMap_one_sub,
    hint, rectangleIntegral_comp_prodMap_one_sub (ω.isSmoothForm.of_le (by simp))
      (hu₀.contMDiff.of_le (by simp)), CylinderClass.area_eq ⟨ω, hω⟩ hu₀ hw₀ hw₀p]
  ring

/-- **The action on a smooth representative.** For a closed `ω`, the action of a capped solution
`(x, x̄)` is `∫₀¹ H_t(x(t)) dt - ∫_{[0,1]²} u^* ω` for every smooth cylinder `u` from the
reference loop of `c` to the loop of `x` (`TauCeti.IsSmoothCylinder`) that restricts to a
cylinder `w` of class `x̄`. -/
theorem action_eq [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2) (p : LoopCappedOrbit R H c)
    {u : ℝ × ℝ → M}
    {w : ContinuousMap.Homotopy (R.point c) (periodicSolutionLoop p.solution)}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ R.point c t)
      (fun t : ℝ ↦ periodicSolutionLoop p.solution t) u)
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) (hwp : CylinderClass.mk w = p.snd) :
    action hX p = (∫ t in (0 : ℝ)..1, H t (p.solution.val t)) -
      rectangleIntegral ω.val u (0, 0) (1, 1) := by
  rw [action_eq_sub_area hX hω, CylinderClass.area_eq ⟨ω, hω⟩ hu hw hwp]

/-- **The recapping law.** For a closed `ω`, translating a capped solution `p` by a torus class
`h` of `c`, that is replacing its capping `x̄` by `x̄ - h`, raises its action by the period
`TauCeti.closedFormSingularHomologyPeriod` of `ω` on `h`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change of
the action under the torus classes. -/
theorem action_vadd [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2) (h : torusClasses c)
    (p : LoopCappedOrbit R H c) :
    action hX (h +ᵥ p) = action hX p + closedFormSingularHomologyPeriod ⟨ω, hω⟩ h := by
  -- The class of `x̄` against `x̄ - h` is `h`.
  have hcls : ((p.snd -ᵥ (h +ᵥ p).snd : torusClasses (ZerothHomotopy.mk (R.point c))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = h := by
    rw [← neg_vsub_eq_vsub_rev, AddSubgroup.coe_neg, coe_vadd_snd_vsub_snd, neg_neg]
  have harea := CylinderClass.area_vadd ⟨ω, hω⟩ (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.solution) (p.snd -ᵥ (h +ᵥ p).snd) (h +ᵥ p).snd
  rw [vsub_vadd, hcls] at harea
  rw [action_eq_sub_area hX hω, action_eq_sub_area hX hω, harea]
  -- `h` does not move the solution.
  have hint : ∫ t in (0 : ℝ)..1, H t ((h +ᵥ p).solution.val t) =
      ∫ t in (0 : ℝ)..1, H t (p.solution.val t) := by
    rw [solution_vadd]
  rw [hint]
  ring

/-- **The change of reference loops shifts the action by a constant.** For a closed `ω` and a
class `δ` of cylinders from `R'.point c` to `R.point c`, changing the reference loops from `R` to
`R'` along `δ` lowers the action of every capped solution by the area
`SymplecticGeometry.CylinderClass.area` of `ω` on `δ`, which does not depend on the solution.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change
of reference loops adds a constant to the action. -/
theorem action_changeReference [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2)
    {R' : ReferenceLoops I ω} (δ : CylinderClass (R'.point c) (R.point c))
    (p : LoopCappedOrbit R H c) :
    action hX (changeReference δ p) = action hX p - CylinderClass.area ⟨ω, hω⟩ δ := by
  obtain ⟨x, β⟩ := p
  rw [changeReference_mk, action_eq_sub_area hX hω, action_eq_sub_area hX hω,
    CylinderClass.area_trans ⟨ω, hω⟩ (R'.contMDiff_point_coe c) (R.contMDiff_point_coe c)
      (contMDiff_periodicSolutionLoop_coe hX x.val)]
  ring

end action

section actionToDiscCappedOrbit

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))

/-- **The comparison with the disc-capped orbits preserves the action.** Let `M` be compact and
boundaryless, `ω` closed, and `c` a class that contains a constant loop. The action of a capped
solution `p` of `c` is the action
`SymplecticGeometry.Floer.DiscCappedOrbit.action` of the disc-capped orbit
`toDiscCappedOrbit hc p`, taken for the form `ω` itself and the area homomorphism
`-closedFormSingularHomologyPeriod ω` on `H₂(M; ℤ)`, which on the Hurewicz class of a sphere is
the integral of `ω` over it (`TauCeti.neg_closedFormSingularHomologyPeriod_hurewiczIntHom`). -/
theorem action_toDiscCappedOrbit (hω : ω ∈ closedForms I M 2)
    (hc : c.ContainsConst) (p : LoopCappedOrbit R H c) :
    action hX p = DiscCappedOrbit.action hX (SmoothForm.isSmoothForm_of_leInfty ω 1)
      ((mem_closedForms I _).mp hω) (area := -closedFormSingularHomologyPeriod ⟨ω, hω⟩)
      (neg_closedFormSingularHomologyPeriod_hurewiczIntHom ⟨ω, hω⟩) (toDiscCappedOrbit hc p) := by
  obtain ⟨x, β⟩ := p
  rw [toDiscCappedOrbit_mk]
  let x' : contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 :=
    ⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩
  have hxs := contMDiff_periodicSolutionLoop_coe hX x.val
  -- A smooth based cap `u` of the loop of `x`; run backwards, it is a cylinder from the constant
  -- loop at `x 0` to the loop of `x`.
  obtain ⟨u, hu⟩ := Floer.exists_isSmoothBasedCap_orbitLoop hX x'
  -- A path `ℓ` from the centre `m` of the reference loop to `x 0`.
  set m := R.point c 0
  obtain ⟨W, -⟩ := CylinderClass.mk_surjective
    (Classical.arbitrary (CylinderClass (R.point c) (periodicSolutionLoop x.val)))
  let ℓ : Path m (x.val.val 0) :=
    (W.evalAt 0).cast rfl (by rw [← AddCircle.coe_zero, periodicSolutionLoop_coe])
  -- The capping `γ₀` that runs along the constant loops of `ℓ` and then along the cap.
  set γ₀ : CylinderClass (ContinuousMap.const (AddCircle (1 : ℝ)) m)
      (periodicSolutionLoop x.val) :=
    Floer.IsSmoothBasedCap.orbitCylinderClass hu ℓ
  set γ := (CylinderClass.ofEq (R.point_eq_const hc).symm).trans β
  have harea : CylinderClass.area ⟨ω, hω⟩ β = CylinderClass.area ⟨ω, hω⟩ γ₀ +
      closedFormSingularHomologyPeriod ⟨ω, hω⟩ (γ -ᵥ γ₀ : torusClasses _) := by
    rw [← CylinderClass.area_vadd _ contMDiff_const hxs, CylinderClass.vsub_vadd,
      CylinderClass.area_trans _ contMDiff_const (R.contMDiff_point_coe c) hxs,
      CylinderClass.area_ofEq, zero_add]
  rw [← CylinderClass.vsub_vadd γ γ₀, DiscClass.ofCylinderClass_vadd,
    DiscClass.ofCylinderClass_orbitCylinderClass]
  refine Eq.trans ?_ (DiscCappedOrbit.action_vadd _ _ _ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg (· + _) (DiscCappedOrbit.action_mk_disc _ _ _ _ hu).symm)
  have hint : ∫ t in (0 : ℝ)..1, H t (u (0, t)) = ∫ t in (0 : ℝ)..1, H t (x.val.val t) := by
    simp only [Floer.IsSmoothBasedCap.apply_zero_eq_orbit hu, x']
  rw [action_eq_sub_area hX hω, harea, CylinderClass.area_orbitCylinderClass, hint,
    AddSubgroup.coe_inclusion, AddMonoidHom.neg_apply]
  ring

end actionToDiscCappedOrbit

end LoopCappedOrbit

end SymplecticGeometry.Floer

/-! ### The grading -/

namespace SymplecticGeometry.Floer.LoopCappedOrbit

open Module

variable {E HM M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {ω : SmoothTwoForm I M} {R : ReferenceLoops I ω}

variable {H : ℝ → M → ℝ} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
  (hω : ω.IsSymplectic) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))

variable (R) in
/-- The **Conley–Zehnder index of a periodic solution `x` through a smooth cylinder `u`** from the
loop of `x` to the reference loop `R.point c`: Tau Ceti's index
`TauCeti.IsSmoothCylinder.conleyZehnderIndex` of the linearized flow
`TauCeti.linearizedFlowAlong` of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` along `x`, read in a
frame of the cylinder that extends the frame `R.frame c` of the reference loop. This is the real
number whose nearest integer enters the grading. -/
def cylinderConleyZehnderIndex
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {u : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u) : ℝ :=
  hu.conleyZehnderIndex hω.isNondegenerate (R.isSymplecticFrame c) (R.frame_zero c)
    ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
      (hasMFDerivAt_periodicSolutionLoop_coe x)).comp (continuous_subtypeVal.prodMap continuous_id))
    (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
      (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
      (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out) (hasMFDerivAt_periodicSolutionLoop_coe x) t)

/-- The Conley–Zehnder index of a periodic solution through a smooth cylinder is Tau Ceti's index
`TauCeti.IsSmoothCylinder.conleyZehnderIndex` of the linearized flow along the solution, read in
the frame of the reference loop. -/
theorem cylinderConleyZehnderIndex_def
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {u : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u) :
    cylinderConleyZehnderIndex R hX hω hH x hu =
      hu.conleyZehnderIndex hω.isNondegenerate (R.isSymplecticFrame c) (R.frame_zero c)
        ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
          (hasMFDerivAt_periodicSolutionLoop_coe x)).comp
            (continuous_subtypeVal.prodMap continuous_id))
        (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
          (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
          (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
          (hasMFDerivAt_periodicSolutionLoop_coe x) t) :=
  (rfl)

omit [SigmaCompactSpace M] in
/-- The **Conley–Zehnder index of a periodic solution `x` in a symplectic frame `χ`** along its
loop on `[0, 1]`, with a finite-dimensional symplectic model `(W, ω₀)`: Tau Ceti's index
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex` of the linearized flow
`TauCeti.linearizedFlowAlong` of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` along `x`, read
in `χ`. -/
def frameConleyZehnderIndex {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (ω₀ : SymplecticForm W)
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {χ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (periodicSolutionLoop x (t : ℝ))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) χ) : ℝ :=
  SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ
    ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
      (hasMFDerivAt_periodicSolutionLoop_coe x)).comp (continuous_subtypeVal.prodMap continuous_id))
    (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
      (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
      (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out) (hasMFDerivAt_periodicSolutionLoop_coe x) t)

omit [SigmaCompactSpace M] in
/-- The Conley–Zehnder index of a periodic solution in a symplectic frame is Tau Ceti's index
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex` of the linearized flow along the solution, read
in that frame. -/
theorem frameConleyZehnderIndex_def {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (ω₀ : SymplecticForm W)
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {χ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (periodicSolutionLoop x (t : ℝ))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) χ) :
    frameConleyZehnderIndex hX hω hH ω₀ x hχ =
      SmoothTwoForm.frameConleyZehnderIndex ω₀ hχ
        ((continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
          (hasMFDerivAt_periodicSolutionLoop_coe x)).comp
            (continuous_subtypeVal.prodMap continuous_id))
        (fun t ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
          (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
          (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
          (hasMFDerivAt_periodicSolutionLoop_coe x) t) :=
  (rfl)

omit [SigmaCompactSpace M] in
/-- **The index of the trivialized loop of a unitary frame along an orbit.** Let `x` be a
one-periodic solution of the Hamiltonian vector fields `X_{H_t} = ω.hamiltonianVectorField (-H_t)`
of a symplectic form, and `ψ` a loop of unitary frames along `x`, written relative to the linearized
flow `Φ_x(t)` of `x` as `ψ t = Φ_x(t) ∘ Ψ t`. Then the Conley–Zehnder index, for `Im ⟪·, ·⟫`, of
any path of linear symplectic maps that agrees on `[0, 1]` with the propagator of the trivialized
coefficient `-Ψ_t⁻¹ Ψ'_t` is the index of `x` read in the frame `ψ`. -/
theorem conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {J : SmoothAlmostComplexStructure I M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : IsUnitaryLoopFrame ω J x.val ψ)
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I x.val u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ω.hamiltonianVectorField (-H u) (x.val u))))
    {A B : F →L[ℝ] F} (P : Path A B)
    (hP : ∀ t u v, imInnerSymplecticForm F (P t u) (P t v) = imInnerSymplecticForm F u v)
    (hPΨ : ∀ t : unitInterval, P t = dysonSeriesLeft (trivializedCoeff (fun t ↦
      ((linearizedFlowAlong hX₁ hγ t).symm.toContinuousLinearMap ∘L ψ t : F →L[ℝ] E)) 0) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex P hP =
      frameConleyZehnderIndex hX hω hH (imInnerSymplecticForm F) x
        ((hψ.isSymplecticFrame.comp continuous_subtypeVal).congr fun _ ↦
          periodicSolutionLoop_coe _ _) := by
  set Ψ : ℝ → F →L[ℝ] E :=
    fun t ↦ (linearizedFlowAlong hX₁ hγ t).symm.toContinuousLinearMap ∘L ψ t
  have hΨv (t : ℝ) (v : F) : linearizedFlowAlong hX₁ hγ t (Ψ t v) = ψ t v :=
    (linearizedFlowAlong hX₁ hγ t).apply_symm_apply (ψ t v)
  refine Eq.trans ?_ (frameConleyZehnderIndex_def ..).symm
  refine (SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft _
    (Ψ := Ψ) _ _ (fun v ↦ ?_)
    (contDiff_linearizedFlowAlong_symm_comp hX₁ hγ (m := 1) (n := 2) le_rfl
      (hX.of_le (by simp)) fun v ↦ (hψ.contMDiff v).of_le (by simp))
    (fun t ↦ ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ.isInvertible t))
    (fun t v ↦ ?_) P hP fun t ↦ by rw [hPΨ, Pi.zero_def]).symm
  · simp only [Set.Icc.coe_zero, linearizedFlowAlong_zero]
  · refine ((hψ.isInvertible t).toContinuousLinearEquiv_apply v).trans ((hΨv t v).symm.trans ?_)
    exact (linearizedFlowAlong_periodicSolutionLoop_coe_apply (hX.of_le ENat.LEInfty.out) x t
      (Ψ t v)).symm

omit [SigmaCompactSpace M] in
/-- **Change of model.** Precomposing a symplectic frame along a periodic solution with a linear
symplectomorphism of models `e : W' ≃ W` does not change the Conley–Zehnder index read in it. -/
theorem frameConleyZehnderIndex_trans {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    {ω₀ : SymplecticForm W} {ω' : SymplecticForm W'}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {χ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (periodicSolutionLoop x (t : ℝ))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) χ)
    (e : W' ≃L[ℝ] W) (he : ∀ v w, ω₀ (e v) (e w) = ω' v w) :
    frameConleyZehnderIndex hX hω hH ω' x (hχ.trans e he) =
      frameConleyZehnderIndex hX hω hH ω₀ x hχ := by
  rw [frameConleyZehnderIndex_def, frameConleyZehnderIndex_def]
  exact SmoothTwoForm.frameConleyZehnderIndex_trans hχ e he _ _

omit [SigmaCompactSpace M] in
/-- Two symplectic frames along a periodic solution that agree at every time give the same
Conley–Zehnder index. -/
theorem frameConleyZehnderIndex_congr {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ω₀ : SymplecticForm W}
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {χ χ' : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace I (periodicSolutionLoop x (t : ℝ))}
    (hχ : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) χ)
    (hχ' : SmoothTwoForm.IsSymplecticFrame ω ω₀
      (fun t : unitInterval ↦ periodicSolutionLoop x (t : ℝ)) χ')
    (h : ∀ t v, χ t v = χ' t v) :
    frameConleyZehnderIndex hX hω hH ω₀ x hχ = frameConleyZehnderIndex hX hω hH ω₀ x hχ' := by
  obtain rfl : χ = χ' := funext fun t ↦ ContinuousLinearEquiv.ext (funext (h t))
  rfl

/-- **The cylinder-change law.** Let `u`, `u'` be smooth cylinders from the loop of a periodic
solution `x` to the reference loop `R.point c`, restricting to the cylinders `w`, `w'` on the unit
square. Then the Conley–Zehnder index of `x` through `u'` is its index through `u` minus twice the
Chern homomorphism `chernHomologyHom`, for any complex model `G`, of the class of `w'` against `w`.
This is `TauCeti.IsSmoothCylinder.conleyZehnderIndex_eq_sub_two_mul_chernHomologyHom` for the
linearized flow along `x` and the frame `R.frame c`. -/
theorem cylinderConleyZehnderIndex_eq_sub (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {u u' : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u')
    {w w' : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t)) :
    cylinderConleyZehnderIndex R hX hω hH x hu' =
      cylinderConleyZehnderIndex R hX hω hH x hu -
        2 * (hω.isNondegenerate.chernHomologyHom G (w'.cylinderHomologyClass w) : ℝ) := by
  rw [cylinderConleyZehnderIndex_def, cylinderConleyZehnderIndex_def]
  exact hu.conleyZehnderIndex_eq_sub_two_mul_chernHomologyHom G hω.isNondegenerate hu'
    (R.isSymplecticFrame c) (R.frame_zero c) w w' hw hw' _ _

/-- **The cylinder-change law for classes of cylinders.** Let `u`, `u'` be smooth cylinders from
the loop of a periodic solution `x` to the reference loop `R.point c` whose restrictions `w`, `w'`
to the unit square have the reversed classes of two cappings `β`, `β'` of `x`. Then the
Conley–Zehnder index of `x` through `u'` is its index through `u` minus twice the Chern
homomorphism, for any complex model `G`, of the difference `β -ᵥ β'`. -/
theorem cylinderConleyZehnderIndex_eq_sub_of_mk (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {β β' : CylinderClass (R.point c) (periodicSolutionLoop x)} {u u' : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u')
    {w w' : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    (hβ : CylinderClass.mk w = β.symm) (hβ' : CylinderClass.mk w' = β'.symm) :
    cylinderConleyZehnderIndex R hX hω hH x hu' =
      cylinderConleyZehnderIndex R hX hω hH x hu -
        2 * (hω.isNondegenerate.chernHomologyHom G
          (β -ᵥ β' : torusClasses (ZerothHomotopy.mk (R.point c))) : ℝ) := by
  rw [cylinderConleyZehnderIndex_eq_sub hX hω hH G x hu hu' hw hw',
    ← CylinderClass.coe_symm_vsub_symm, ← hβ, ← hβ', CylinderClass.coe_mk_vsub_mk]

/-- **The index through a cylinder depends only on its class.** Two smooth cylinders `u`, `u'`
from the loop of a periodic solution `x` to the reference loop `R.point c` whose restrictions to
the unit square represent the same class give the same Conley–Zehnder index of `x`. -/
theorem cylinderConleyZehnderIndex_eq_of_mk_eq
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1) {u u' : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u)
    (hu' : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x t)
      (fun t : ℝ ↦ R.point c t) u')
    {w w' : ContinuousMap.Homotopy (periodicSolutionLoop x) (R.point c)}
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hw' : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w' (s, t) = u' (s, t))
    (hww' : CylinderClass.mk w = CylinderClass.mk w') :
    cylinderConleyZehnderIndex R hX hω hH x hu' = cylinderConleyZehnderIndex R hX hω hH x hu := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨hω.isNondegenerate.two_mul_finrank_euclideanSpace (x.val 0)⟩
  rw [cylinderConleyZehnderIndex_eq_sub_of_mk hX hω hH
    (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) x hu hu' hw hw'
    (CylinderClass.symm_symm (CylinderClass.mk w)).symm
    (hww'.symm.trans (CylinderClass.symm_symm (CylinderClass.mk w)).symm)]
  simp

/-- The **grading** of a capped solution `(x, x̄)`: `n - round (CZ)`, where `2 n` is the dimension
of `M` and `CZ` is the Conley–Zehnder index of `x` through a smooth cylinder `u` from the loop of
`x` to the reference loop `R.point c` that represents the reversed capping `x̄.symm`
(`SymplecticGeometry.Floer.LoopCappedOrbit.cylinderConleyZehnderIndex`): the index of the
linearized flow of `X_{H_t} = ω.hamiltonianVectorField (-H_t)` along `x`, read in a frame of the
cylinder that extends the frame `R.frame c`. The cylinder is chosen
(`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`); the grading does not depend on the
choice (`SymplecticGeometry.Floer.LoopCappedOrbit.grading_mk`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the grading of
the capped solutions. -/
def grading (p : LoopCappedOrbit R H c) : ℤ :=
  ((finrank ℝ E / 2 : ℕ) : ℤ) - round (cylinderConleyZehnderIndex R hX hω hH p.solution
    (CylinderClass.exists_isSmoothCylinder (contMDiff_periodicSolutionLoop_coe hX p.solution)
      (R.contMDiff_point_coe c) p.snd.symm).choose_spec.choose_spec.1)

/-- **The grading on any smooth representative.** If `u` is a smooth cylinder from the loop of a
periodic solution `x` to the reference loop `R.point c` whose restriction `w` to the unit square
represents the reversed capping `β.symm`, then the grading of `(x, β)` is `n - round (CZ)`, for the
Conley–Zehnder index `CZ` of `x` through `u`. -/
theorem grading_mk
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c})
    (β : CylinderClass (R.point c) (periodicSolutionLoop x.val)) {u : ℝ × ℝ → M}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x.val t)
      (fun t : ℝ ↦ R.point c t) u)
    {w : ContinuousMap.Homotopy (periodicSolutionLoop x.val) (R.point c)}
    (hw : ∀ (s : unitInterval) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → w (s, t) = u (s, t))
    (hβ : CylinderClass.mk w = β.symm) :
    grading hX hω hH (⟨x, β⟩ : LoopCappedOrbit R H c) =
      ((finrank ℝ E / 2 : ℕ) : ℤ) - round (cylinderConleyZehnderIndex R hX hω hH x.val hu) := by
  obtain ⟨hu₀, hw₀, hβ₀⟩ := (CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x.val) (R.contMDiff_point_coe c)
      β.symm).choose_spec.choose_spec
  rw [grading, cylinderConleyZehnderIndex_eq_of_mk_eq hX hω hH x.val hu hu₀ hw
    (fun s t _ ↦ hw₀ s t) (hβ.trans hβ₀.symm)]

/-- **The recapping law of the grading.** Translating a capped solution `p` by a torus class `h` of
`c` adds `2 c₁(h)` to its grading, for the Chern homomorphism `c₁ = chernHomologyHom` of `ω` with
any complex model `G`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change of
the grading under the torus classes. -/
theorem grading_vadd (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] (h : torusClasses c) (p : LoopCappedOrbit R H c) :
    grading hX hω hH (h +ᵥ p) =
      grading hX hω hH p + 2 * hω.isNondegenerate.chernHomologyHom G h := by
  obtain ⟨x, β⟩ := p
  have hx := contMDiff_periodicSolutionLoop_coe hX x.val
  obtain ⟨u, w, hu, hw, hβ⟩ :=
    CylinderClass.exists_isSmoothCylinder hx (R.contMDiff_point_coe c) β.symm
  obtain ⟨u', w', hu', hw', hβ'⟩ := CylinderClass.exists_isSmoothCylinder hx
    (R.contMDiff_point_coe c) (-R.torusClassesEquiv c h +ᵥ β).symm
  rw [vadd_mk, grading_mk hX hω hH x _ hu' (fun s t _ ↦ hw' s t) hβ',
    grading_mk hX hω hH x β hu (fun s t _ ↦ hw s t) hβ,
    cylinderConleyZehnderIndex_eq_sub_of_mk hX hω hH G x.val hu hu' (fun s t _ ↦ hw s t)
      (fun s t _ ↦ hw' s t) hβ hβ',
    ← neg_vsub_eq_vsub_rev, vadd_vsub, neg_neg, ReferenceLoops.coe_torusClassesEquiv_apply]
  have : (2 * (hω.isNondegenerate.chernHomologyHom G h : ℝ)) =
      ((2 * hω.isNondegenerate.chernHomologyHom G h : ℤ) : ℝ) := by push_cast; ring
  rw [this, round_sub_intCast]
  ring

/-- **The change of reference loops shifts the grading by an even constant.** Let `δ` be a class
of cylinders from `R'.point c` to `R.point c`, `v` a smooth cylinder from `R.point c` to
`R'.point c` whose restriction `wv` to the unit square represents `δ.symm`, and `χ` a frame of
`v` extending the frame `R'.frame c` (`TauCeti.SmoothTwoForm.IsCylinderFrame`). Then changing the
reference loops from `R` to `R'` along `δ` lowers the grading of every capped solution by twice
the Maslov index of the loop of changes of frame `t ↦ (R.frame c t)⁻¹ ∘ χ (0, t)` along
`R.point c` (`TauCeti.SmoothTwoForm.transitionLoop`), which does not depend on the solution. -/
theorem grading_changeReference {R' : ReferenceLoops I ω}
    {δ : CylinderClass (R'.point c) (R.point c)} {v : ℝ × ℝ → M}
    (hv : IsSmoothCylinder I (fun t : ℝ ↦ R.point c t) (fun t : ℝ ↦ R'.point c t) v)
    {wv : ContinuousMap.Homotopy (R.point c) (R'.point c)}
    (hwv : ∀ (s : unitInterval) (t : ℝ), wv (s, t) = v (s, t)) (hδ : CylinderClass.mk wv = δ.symm)
    {χ : ∀ z : unitInterval × unitInterval,
      EuclideanSpace ℂ (Fin (finrank ℝ E / 2)) ≃L[ℝ] TangentSpace I (v (z.1, z.2))}
    (hχ : SmoothTwoForm.IsCylinderFrame ω
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) v (R'.frame c) χ)
    (p : LoopCappedOrbit R H c) :
    grading hX hω hH (changeReference δ p) = grading hX hω hH p -
      2 * (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))).maslovIndex
        (SmoothTwoForm.transitionLoop (R.isSymplecticFrame c).continuous
          (hχ.isSymplecticFrame_apply_zero hv).continuous
          (SmoothTwoForm.trans_symm_zero_eq_trans_symm_one (χ' := fun t ↦ χ (0, t))
            (R.frame_zero c) fun w ↦ (hχ.periodic 0 w).symm))
        (SmoothTwoForm.apply_transitionLoop_apply (R.isSymplecticFrame c)
          (hχ.isSymplecticFrame_apply_zero hv)
          (SmoothTwoForm.trans_symm_zero_eq_trans_symm_one (χ' := fun t ↦ χ (0, t))
            (R.frame_zero c) fun w ↦ (hχ.periodic 0 w).symm)) := by
  obtain ⟨x, β⟩ := p
  obtain ⟨u, w, hu, hw, hβ⟩ := CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x.val) (R.contMDiff_point_coe c) β.symm
  obtain ⟨huv, W, hW, hWβ⟩ := CylinderClass.exists_mk_eq_trans_rectangleTrans hw hwv
  rw [hβ, hδ, ← CylinderClass.trans_symm_rev] at hWβ
  rw [changeReference_mk, grading_mk hX hω hH x _ (hu.trans hv huv) (fun s t _ ↦ hW s t) hWβ,
    grading_mk hX hω hH x β hu (fun s t _ ↦ hw s t) hβ, cylinderConleyZehnderIndex_def,
    cylinderConleyZehnderIndex_def, hu.conleyZehnderIndex_trans_of_isCylinderFrame
      hω.isNondegenerate hv huv (R'.isSymplecticFrame c) (R'.frame_zero c) hχ,
    hu.conleyZehnderIndex_eq_add_maslovIndex hω.isNondegenerate (R.isSymplecticFrame c)
      (R.frame_zero c) (hχ.isSymplecticFrame_apply_zero hv) fun w ↦ (hχ.periodic 0 w).symm,
    ← Int.cast_ofNat, ← Int.cast_mul, round_add_intCast]
  ring

/-- **The change of reference loops shifts the grading by an even constant**: for a class `δ` of
cylinders from `R'.point c` to `R.point c` there is an integer `k` such that changing the
reference loops from `R` to `R'` along `δ` adds `2 * k` to the grading of every capped solution
(`SymplecticGeometry.Floer.LoopCappedOrbit.grading_changeReference` gives `k`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change
of reference loops adds an even constant to the grading. -/
theorem exists_grading_changeReference {R' : ReferenceLoops I ω}
    (δ : CylinderClass (R'.point c) (R.point c)) :
    ∃ k : ℤ, ∀ p : LoopCappedOrbit R H c,
      grading hX hω hH (changeReference δ p) = grading hX hω hH p + 2 * k := by
  obtain ⟨v, wv, hv, hwv, hδ⟩ :=
    CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c) (R'.contMDiff_point_coe c)
      δ.symm
  obtain ⟨χ, hχ⟩ :=
    hv.exists_isCylinderFrame hω.isNondegenerate (R'.isSymplecticFrame c) (R'.frame_zero c)
  have h := grading_changeReference hX hω hH hv hwv hδ hχ
  exact ⟨-_, fun p ↦ by rw [h p]; ring⟩

/-- **The index through a based cap followed by a curve to the reference loop.** Let `c` contain
a constant loop, `x` a solution of `c`, `u` a smooth based cap of its loop, centred at `x 0`, and
`ℓ` a smooth curve from `x 0` at `s = 0` to `R.point c 0` at `s = 1`. Then the Conley–Zehnder
index of `x` through the smooth cylinder of the cap followed by the constant loops along `ℓ`
(`isSmoothCylinder_rectangleTrans`), in the frame `R.frame c`, is the index
`SymplecticGeometry.Floer.DiscCappedOrbit.rawCapConleyZehnderIndex` of the raw cap of `u`. -/
theorem cylinderConleyZehnderIndex_rectangleTrans (hc : c.ContainsConst)
    (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
      ZerothHomotopy.mk (periodicSolutionLoop x) = c}) {u : ℝ × ℝ → M}
    (hu : TauCeti.Floer.IsSmoothBasedCap I (orbitLoop (⟨x.val.val,
      mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩ :
        contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)) u)
    {ℓ : ℝ → M} (hℓ : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) ℓ) (hℓ₀ : ℓ 0 = x.val.val 0)
    (hℓ₁ : ℓ 1 = R.point c 0) :
    cylinderConleyZehnderIndex R hX hω hH x.val
        (isSmoothCylinder_rectangleTrans hc x hu hℓ hℓ₀ hℓ₁) =
      DiscCappedOrbit.rawCapConleyZehnderIndex hX hω hH
        ⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩
        hu.homotopyClass := by
  have hcap : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x.val t)
      (fun _ ↦ x.val.val 0) u :=
    Floer.IsSmoothBasedCap.isSmoothCylinder_periodicSolutionLoop hu
  have hv : IsSmoothCylinder I (fun _ ↦ x.val.val 0) (fun _ ↦ R.point c 0) (ℓ ∘ Prod.fst) :=
    isSmoothCylinder_comp_fst hℓ (fun _ ↦ hℓ₀) fun _ _ ↦ hℓ₁
  have huv (t : ℝ) : u (1, t) = (ℓ ∘ Prod.fst) (0, t) :=
    (hu.apply_one_eq t).trans hℓ₀.symm
  have hΦ : Continuous fun q : unitInterval ×
      TangentSpace I (periodicSolutionLoop x.val ((0 : ℝ) : AddCircle (1 : ℝ))) ↦
        (⟨periodicSolutionLoop x.val ((q.1 : ℝ) : AddCircle (1 : ℝ)),
          linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
            (hasMFDerivAt_periodicSolutionLoop_coe x.val) q.1 q.2⟩ : TangentBundle I M) :=
    (continuous_linearizedFlowAlong (hX.of_le ENat.LEInfty.out)
      (hasMFDerivAt_periodicSolutionLoop_coe x.val)).comp
        (continuous_subtypeVal.prodMap continuous_id)
  have hΦσ := fun t : unitInterval ↦ SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed
    (fun t ↦ hω.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField (-H t))
    (fun t ↦ (hH t).neg) (hX.of_le ENat.LEInfty.out)
    (hasMFDerivAt_periodicSolutionLoop_coe x.val) t
  have hφ : SmoothTwoForm.IsSymplecticFrame ω
      (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
      (fun _ : unitInterval ↦ R.point c 0) (R.frame c) :=
    (funext fun t ↦ R.point_apply_eq_of_const c hc _ :
      (fun t : unitInterval ↦ R.point c (t : ℝ)) = fun _ ↦ R.point c 0) ▸ R.isSymplecticFrame c
  -- The reference loop is `fun t ↦ R.point c t`, equal but not syntactically equal to the
  -- constant loop that the lemma on the cap followed by a curve takes; once it is replaced by
  -- the constant loop, the two indices are the same term up to proofs.
  have key : ∀ {γ₀ : ℝ → M} (_ : γ₀ = fun _ ↦ R.point c 0)
      (hs : IsSmoothCylinder I (fun t : ℝ ↦ periodicSolutionLoop x.val t) γ₀
        (rectangleTrans u (ℓ ∘ Prod.fst)))
      (hφ' : SmoothTwoForm.IsSymplecticFrame ω
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))))
        (fun t : unitInterval ↦ γ₀ t) (R.frame c)),
      hs.conleyZehnderIndex hω.isNondegenerate hφ' (R.frame_zero c) hΦ hΦσ =
        (hcap.trans hv huv).conleyZehnderIndex hω.isNondegenerate hφ
          (fun v ↦ (R.frame_apply_eq_of_const c hc 1 v).symm) hΦ hΦσ := by
    rintro _ rfl hs hφ'
    rfl
  rw [cylinderConleyZehnderIndex_def, DiscCappedOrbit.rawCapConleyZehnderIndex_def,
    TauCeti.Floer.RawCap.conleyZehnderIndex_homotopyClass]
  refine (key (funext fun t ↦ R.point_apply_eq_of_const c hc t) _
    (R.isSymplecticFrame c)).trans
      (hcap.conleyZehnderIndex_trans_eq_isSmoothBasedCap_conleyZehnderIndex
        hω.isNondegenerate hu hv huv hφ (R.frame_apply_eq_of_const c hc) hΦ hΦσ _ _ fun t v ↦ ?_)
  -- Tau Ceti relates `orbitLinearizedFlow` to `linearizedFlowAlong` only through their value
  -- lemmas. `Eq.symm (…)` rather than `.symm` lets the goal fix the orbit in the last one.
  exact (linearizedFlowAlong_periodicSolutionLoop_coe_apply _ x.val t v).trans
    ((linearizedFlowAlong_apply _ _ t v).trans (Eq.symm (orbitLinearizedFlow_apply _ _ t v)))

/-- **The comparison with the disc-capped orbits preserves the grading.** If `c` contains a
constant loop, the grading of a capped solution `p` of `c` is the grading
`SymplecticGeometry.Floer.DiscCappedOrbit.grading` of the disc-capped orbit
`toDiscCappedOrbit hc p`, taken with the Chern homomorphism `-chernHomologyHom`, for any complex
model `G`; on Hurewicz classes of spheres it is Tau Ceti's first Chern number
(`TauCeti.SmoothTwoForm.IsNondegenerate.chernHomologyHom_hurewiczIntHom`).

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), on the class of
constant loops the gradings of the capped solutions agree with those of the disc-capped orbits. -/
theorem grading_toDiscCappedOrbit (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G]
    [FiniteDimensional ℂ G] [Fact (finrank ℝ E = 2 * finrank ℂ G)] (hc : c.ContainsConst)
    (p : LoopCappedOrbit R H c) :
    grading hX hω hH p =
      DiscCappedOrbit.grading hX hω hH (-hω.isNondegenerate.chernHomologyHom G)
        (hω.isNondegenerate.neg_chernHomologyHom_hurewiczIntHom G) (toDiscCappedOrbit hc p) := by
  obtain ⟨x, β⟩ := p
  -- A capping `β₀` from a smooth based cap `u` and a smooth curve `ℓ`, and `h` with
  -- `h +ᵥ (x, β₀) = (x, β)`.
  obtain ⟨u, hu⟩ := TauCeti.Floer.exists_isSmoothBasedCap_orbitLoop hX
    (⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩ :
      contractiblePeriodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
  obtain ⟨ℓ, hℓ, hℓ₀, hℓ₁⟩ := exists_contMDiff_curve_point (R := R) x
  obtain ⟨β₀, hβ₀, w, hw, hwβ⟩ :=
    exists_toDiscCappedOrbit_eq_of_isSmoothBasedCap hc x hu hℓ.continuous (hℓ₀ 0 le_rfl)
      (hℓ₁ 1 le_rfl)
  obtain ⟨h, hh⟩ : AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c) ⟨x, β⟩ ⟨x, β₀⟩ :=
    addOrbitRel_iff.2 rfl
  rw [← hh, grading_vadd hX hω hH G, toDiscCappedOrbit_vadd, hβ₀, Sigma.vadd_mk,
    DiscCappedOrbit.grading_vadd,
    grading_mk hX hω hH x β₀ (isSmoothCylinder_rectangleTrans hc x hu hℓ (hℓ₀ 0 le_rfl)
      (hℓ₁ 1 le_rfl)) (fun s t _ ↦ hw s t) hwβ,
    cylinderConleyZehnderIndex_rectangleTrans hX hω hH hc x hu hℓ (hℓ₀ 0 le_rfl)
      (hℓ₁ 1 le_rfl), DiscClass.mk_def, DiscCappedOrbit.grading_mk]
  simp only [ZeroMemClass.coe_zero, map_zero, mul_zero, add_zero, AddSubgroup.coe_neg,
    AddSubgroup.coe_inclusion, map_neg, AddMonoidHom.neg_apply, neg_neg]

/-- **The normalization of the grading on the classes of constant loops.** Let `ω` be a symplectic
form on a compact boundaryless manifold `M`, `G` a complex model of its tangent spaces, and `f` a
Morse function on `M`. There is `ε₀ > 0` such that for `0 < ε ≤ ε₀` and the Hamiltonian
`H t = ε f`, for all reference loops `R` and every class `c` that contains a constant loop, every
solution `x` of `c` for `X_{H_t} = ω.hamiltonianVectorField (-H_t)` stays at a critical point
`x 0` of `f`, and every capping of `x` that goes to the constant disc at `x 0` under
`toDiscCappedOrbit` (one exists, by
`SymplecticGeometry.Floer.LoopCappedOrbit.exists_toDiscCappedOrbit_eq_const`) gives a capped
solution of grading the Morse index `ind_{x 0}(f)`. This is
`SymplecticGeometry.Floer.DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex`
read through `SymplecticGeometry.Floer.LoopCappedOrbit.grading_toDiscCappedOrbit`; as there, the
bound `ε₀` is for the multiples of the one Morse function `f`, and it depends neither on `R` nor
on `c`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the
normalization of the grading. -/
theorem exists_pos_forall_grading_const_eq_manifoldMorseIndex [CompactSpace M] (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] {f : M → ℝ} (hf : IsMorse I f) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {H : ℝ → M → ℝ}
        (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
        (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t)), (∀ t, H t = ε • f) →
        ∀ (R : ReferenceLoops I ω) {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}
          (hc : c.ContainsConst)
          (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
            ZerothHomotopy.mk (periodicSolutionLoop x) = c}),
          ∃ hx : ∀ t, x.val.val t = x.val.val 0, x.val.val 0 ∈ criticalPoints I f ∧
            ∀ β : CylinderClass (R.point c) (periodicSolutionLoop x.val),
              toDiscCappedOrbit hc ⟨x, β⟩ =
                  ⟨⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩,
                    DiscClass.const hx⟩ →
                grading hX hω hH (⟨x, β⟩ : LoopCappedOrbit R H c) =
                  manifoldMorseIndex I f (x.val.val 0) := by
  obtain ⟨ε₀, hε₀, hD⟩ := DiscCappedOrbit.exists_pos_forall_grading_const_eq_manifoldMorseIndex hω
    (-hω.isNondegenerate.chernHomologyHom G)
    (hω.isNondegenerate.neg_chernHomologyHom_hurewiczIntHom G) hf
  refine ⟨ε₀, hε₀, fun ε hε hεle H hX hH hHε R c hc x ↦ ?_⟩
  obtain ⟨hx, hcrit, hgr⟩ := hD ε hε hεle hX hH hHε
    ⟨x.val.val, mem_contractiblePeriodicSolutions_of_mk_eq hc x.property⟩
  exact ⟨hx, hcrit, fun β hβ ↦ by rw [grading_toDiscCappedOrbit hX hω hH G hc, hβ, hgr]⟩

end SymplecticGeometry.Floer.LoopCappedOrbit

end

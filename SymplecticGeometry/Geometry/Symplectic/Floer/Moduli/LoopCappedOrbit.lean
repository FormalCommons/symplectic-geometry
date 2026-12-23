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
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.ReferenceLoop
public import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder.Cylinder
import SymplecticGeometry.Geometry.Symplectic.Manifold.CylinderChernNumber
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

The torsor of `CylinderClass/Basic.lean` on the classes of cylinders from `R.point c` is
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
the area of the capping by minus the period `TauCeti.closedFormHomologyPeriod` of `ω` on `h`, so
it raises the action by that period.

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

## Main definitions

* `SymplecticGeometry.Floer.LoopCappedOrbit R H c`: the one-periodic solutions whose loops lie in
  `c`, each with a class of cylinders from `R.point c` to its loop.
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
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading`: the grading of a capped solution.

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
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading_mk`: the grading computed on any smooth
  representative of the reversed capping.
* `SymplecticGeometry.Floer.LoopCappedOrbit.grading_vadd`: a torus class `h` raises the grading by
  `2 * chernHomologyHom h`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (cappings of the periodic
  orbits of a free homotopy class by cylinders from a reference loop, the action of a capped
  orbit, §2.1, and the Conley–Zehnder index in a trivialization along the reference loop extended
  over the capping)
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits and its change
  `2 ⟨c₁(TM), h⟩` under a class `h`)
-/

public section

noncomputable section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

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
      (contMDiff_periodicSolutionLoop_coe hX p.fst.val) p.snd).choose ∘
        Prod.map (fun s ↦ 1 - s) id)

/-- The action is defined on the smooth cylinder chosen by
`SymplecticGeometry.CylinderClass.exists_isSmoothCylinder`, run backwards. -/
theorem action_def (p : LoopCappedOrbit R H c) :
    action hX p = cylinderAction ω.val (fun t ↦ -H t)
      ((CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
        (contMDiff_periodicSolutionLoop_coe hX p.fst.val) p.snd).choose ∘
          Prod.map (fun s ↦ 1 - s) id) :=
  (rfl)

/-- **The action through the area of the capping.** For a closed `ω`, the action of a capped
solution `(x, x̄)` is `∫₀¹ H_t(x(t)) dt` minus the area
`SymplecticGeometry.CylinderClass.area` of `ω` on its capping `x̄`, the class of cylinders from
the reference loop of `c` to the loop of `x`. -/
theorem action_eq_sub_area [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2)
    (p : LoopCappedOrbit R H c) :
    action hX p =
      (∫ t in (0 : ℝ)..1, H t (p.fst.val.val t)) - CylinderClass.area ⟨ω, hω⟩ p.snd := by
  obtain ⟨w₀, hu₀, hw₀, hw₀p⟩ := (CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.fst.val) p.snd).choose_spec
  set u₀ := (CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.fst.val) p.snd).choose
  -- The final edge of `u₀` is the solution on `[0, 1]`.
  have hint :
      ∫ t in (0 : ℝ)..1, (-H t) (u₀ (1, t)) = -∫ t in (0 : ℝ)..1, H t (p.fst.val.val t) := by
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
    {w : ContinuousMap.Homotopy (R.point c) (periodicSolutionLoop p.fst.val)}
    (hu : IsSmoothCylinder I (fun t : ℝ ↦ R.point c t)
      (fun t : ℝ ↦ periodicSolutionLoop p.fst.val t) u)
    (hw : ∀ (s : unitInterval) (t : ℝ), w (s, t) = u (s, t)) (hwp : CylinderClass.mk w = p.snd) :
    action hX p = (∫ t in (0 : ℝ)..1, H t (p.fst.val.val t)) -
      rectangleIntegral ω.val u (0, 0) (1, 1) := by
  rw [action_eq_sub_area hX hω, CylinderClass.area_eq ⟨ω, hω⟩ hu hw hwp]

/-- **The recapping law.** For a closed `ω`, translating a capped solution `p` by a torus class
`h` of `c`, that is replacing its capping `x̄` by `x̄ - h`, raises its action by the period
`TauCeti.closedFormHomologyPeriod` of `ω` on `h`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@5`), the change of
the action under the torus classes. -/
theorem action_vadd [SigmaCompactSpace M] (hω : ω ∈ closedForms I M 2) (h : torusClasses c)
    (p : LoopCappedOrbit R H c) :
    action hX (h +ᵥ p) = action hX p + closedFormHomologyPeriod ⟨ω, hω⟩
      (h : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := by
  -- The class of `x̄` against `x̄ - h` is `h`.
  have hcls : ((p.snd -ᵥ (h +ᵥ p).snd : torusClasses (ZerothHomotopy.mk (R.point c))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = h := by
    rw [← neg_vsub_eq_vsub_rev, AddSubgroup.coe_neg, coe_vadd_snd_vsub_snd, neg_neg]
  have harea := CylinderClass.area_vadd ⟨ω, hω⟩ (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.fst.val) (p.snd -ᵥ (h +ᵥ p).snd) (h +ᵥ p).snd
  rw [vsub_vadd, hcls] at harea
  rw [action_eq_sub_area hX hω, action_eq_sub_area hX hω, harea]
  -- `h` does not move the solution.
  have hint : ∫ t in (0 : ℝ)..1, H t ((h +ᵥ p).fst.val.val t) =
      ∫ t in (0 : ℝ)..1, H t (p.fst.val.val t) := by
    rw [vadd_fst]
  rw [hint]
  ring

end action

end LoopCappedOrbit

end SymplecticGeometry.Floer

/-! ### The grading -/

namespace SymplecticGeometry.Floer.LoopCappedOrbit

open Module

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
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
  ((finrank ℝ E / 2 : ℕ) : ℤ) - round (cylinderConleyZehnderIndex R hX hω hH p.fst.val
    (CylinderClass.exists_isSmoothCylinder (contMDiff_periodicSolutionLoop_coe hX p.fst.val)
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
  have : Fact (finrank ℝ E = 2 * finrank ℂ (EuclideanSpace ℂ (Fin (finrank ℝ E / 2)))) :=
    ⟨hω.isNondegenerate.two_mul_finrank_euclideanSpace (x.val.val 0)⟩
  obtain ⟨hu₀, hw₀, hβ₀⟩ := (CylinderClass.exists_isSmoothCylinder
    (contMDiff_periodicSolutionLoop_coe hX x.val) (R.contMDiff_point_coe c)
      β.symm).choose_spec.choose_spec
  rw [grading, cylinderConleyZehnderIndex_eq_sub_of_mk hX hω hH
    (EuclideanSpace ℂ (Fin (finrank ℝ E / 2))) x.val hu₀ hu (fun s t _ ↦ hw₀ s t) hw hβ₀ hβ,
    vsub_self, ZeroMemClass.coe_zero, map_zero, Int.cast_zero, mul_zero, sub_zero]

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

end SymplecticGeometry.Floer.LoopCappedOrbit

end

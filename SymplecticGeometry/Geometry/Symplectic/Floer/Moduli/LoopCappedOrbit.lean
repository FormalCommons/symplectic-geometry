/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Torsor.Sigma
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Smooth
public import SymplecticGeometry.Geometry.Manifold.Flow.Periodic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.ReferenceLoop
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.CylinderClass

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
the loop of `x`. For a closed `ω`, two smooth representatives of `x̄` have the same rectangle
integral `TauCeti.rectangleIntegral`
(`SymplecticGeometry.CylinderClass.rectangleIntegral_eq_of_mk_eq`), so the action may be computed
on any of them. The recapping law comes from
`SymplecticGeometry.CylinderClass.closedFormHomologyPeriod_vsub`: the torus class `h` changes the
area of the capping by minus the period `TauCeti.closedFormHomologyPeriod` of `ω` on `h`, so it
raises the action by that period.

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

## Main results

* `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_eq_self_iff`: the action is free, also as an
  instance of Mathlib's `IsCancelVAdd`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.addOrbitRel_iff`: two capped solutions lie in one
  orbit exactly when their solutions agree.
* `SymplecticGeometry.Floer.LoopCappedOrbit.finite_quotient`: for a nondegenerate Hamiltonian on a
  closed manifold there are finitely many orbits, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_eq`: the action on any smooth representative
  of the capping.
* `SymplecticGeometry.Floer.LoopCappedOrbit.action_vadd`: a torus class `h` raises the action by
  the period of `ω` on `h`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (cappings of the periodic
  orbits of a free homotopy class by cylinders from a reference loop, and the action of a capped
  orbit, §2.1)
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
      (hu₀.contMDiff.of_le (by simp)),
    CylinderClass.rectangleIntegral_eq_of_mk_eq ⟨ω, hω⟩ hu₀ hw₀ hu hw (hw₀p.trans hwp.symm)]
  ring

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
  obtain ⟨u, w, hu, hw, hwp⟩ := CylinderClass.exists_isSmoothCylinder (R.contMDiff_point_coe c)
    (contMDiff_periodicSolutionLoop_coe hX p.fst.val) p.snd
  obtain ⟨u', w', hu', hw', hwp'⟩ := CylinderClass.exists_isSmoothCylinder
    (R.contMDiff_point_coe c) (contMDiff_periodicSolutionLoop_coe hX p.fst.val) (h +ᵥ p).snd
  -- The class of `x̄` against `x̄ - h` is `h`.
  have hcls : ((p.snd -ᵥ (h +ᵥ p).snd : torusClasses (ZerothHomotopy.mk (R.point c))) :
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) = h := by
    rw [← neg_vsub_eq_vsub_rev, AddSubgroup.coe_neg, coe_vadd_snd_vsub_snd, neg_neg]
  rw [action_eq hX hω (h +ᵥ p) hu' hw' hwp', action_eq hX hω p hu hw hwp, ← hcls,
    CylinderClass.closedFormHomologyPeriod_vsub ⟨ω, hω⟩ hu hw hwp hu' hw' hwp', vadd_fst]
  ring

end action

end LoopCappedOrbit

end SymplecticGeometry.Floer

end

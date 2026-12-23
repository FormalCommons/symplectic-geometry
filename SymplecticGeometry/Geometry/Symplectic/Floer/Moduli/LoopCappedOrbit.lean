/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.ReferenceLoop
public import SymplecticGeometry.Topology.Instances.AddCircle.Lift
public import TauCeti.Geometry.Symplectic.Hamiltonian.PeriodicOrbit

/-!
# Periodic solutions of a class of loops, capped by classes of cylinders

Fix reference loops `R : SymplecticGeometry.Floer.ReferenceLoops I ω` on a manifold `M` with a
two-form `ω`, a time-dependent Hamiltonian `H` and a free homotopy class
`c : ZerothHomotopy C(AddCircle (1 : ℝ), M)` of loops. The one-periodic solutions of
`X_{H_t} = ω.hamiltonianVectorField (-H_t)` (the sign of `Orbit.lean`, so that
`ι(X_{H_t}) ω = -dH_t` for a nondegenerate `ω`) whose loops lie in `c` are capped by classes of
cylinders from the reference loop `R.point c` of `c` to them, in the sense of
`SymplecticGeometry.CylinderClass`. The torus classes `SymplecticGeometry.torusClasses c` act on
the cappings, and so on these capped solutions, freely and with the solutions in `c` as orbits.

The torsor of `CylinderClass.lean` on the classes of cylinders from `R.point c` is indexed by
`torusClasses (ZerothHomotopy.mk (R.point c))`; it is moved to `torusClasses c` along
`SymplecticGeometry.torusClasses_congr` and `R.mk_point c`. A torus class `h` acts by
`h +ᵥ (x, x̄) = (x, x̄ - h)`, that is, by the translation by `-h` of the torsor: its difference
with `x̄` is `-h` (`SymplecticGeometry.Floer.LoopCappedOrbit.coe_vadd_snd_vsub_snd`).

## Main definitions

* `SymplecticGeometry.Floer.periodicSolutionLoop`: a `T`-periodic solution, read as a loop on
  `AddCircle T`.
* `SymplecticGeometry.Floer.LoopCappedOrbit R H c`: the one-periodic solutions whose loops lie in
  `c`, each with a class of cylinders from `R.point c` to its loop.
* The action of `torusClasses c` on `LoopCappedOrbit R H c`, with
  `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_fst` and
  `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_snd`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.orbitRelQuotientEquiv`: the orbits of the action are
  the periodic solutions whose loops lie in `c`.

## Main results

* `SymplecticGeometry.Floer.LoopCappedOrbit.vadd_eq_self_iff`: the action is free, also as an
  instance of Mathlib's `IsCancelVAdd`.
* `SymplecticGeometry.Floer.LoopCappedOrbit.addOrbitRel_iff`: two capped solutions lie in one
  orbit exactly when their solutions agree.
* `SymplecticGeometry.Floer.LoopCappedOrbit.finite_quotient`: for a nondegenerate Hamiltonian on a
  closed manifold there are finitely many orbits, by Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.finite_periodicSolutions_hamiltonianVectorField`.

## References

* [V. L. Ginzburg, B. Z. Gürel, *Non-contractible periodic orbits in Hamiltonian dynamics on
  closed symplectic manifolds*][GinzburgGurel2016], §2.1 and §3.2 (cappings of the periodic
  orbits of a free homotopy class by cylinders from a reference loop)
-/

public section

noncomputable section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry.Floer

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

section periodicSolutionLoop

variable {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ}

/-- A `T`-periodic solution `x` of a time-dependent vector field, read as a loop on the circle
`AddCircle T`: the class of `t` goes to `x t` (`SymplecticGeometry.Floer.periodicSolutionLoop_coe`).
-/
def periodicSolutionLoop (x : periodicSolutions X T) : C(AddCircle T, M) :=
  (periodic_of_mem_periodicSolutions x.property).liftContinuousMap
    (continuous_of_mem_periodicSolutions x.property)

theorem periodicSolutionLoop_def (x : periodicSolutions X T) :
    periodicSolutionLoop x =
      (periodic_of_mem_periodicSolutions x.property).liftContinuousMap
        (continuous_of_mem_periodicSolutions x.property) :=
  (rfl)

/-- The loop of a periodic solution `x` sends the class of `t` to `x t`. -/
@[simp]
theorem periodicSolutionLoop_coe (x : periodicSolutions X T) (t : ℝ) :
    periodicSolutionLoop x t = x.val t := by
  rw [periodicSolutionLoop_def, Function.Periodic.liftContinuousMap_coe]

end periodicSolutionLoop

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

/-- **The torus classes act freely on the capped solutions**: only `0` fixes a capped solution. -/
theorem vadd_eq_self_iff {h : torusClasses c} {p : LoopCappedOrbit R H c} : h +ᵥ p = p ↔ h = 0 := by
  refine ⟨fun hp ↦ ?_, fun hh ↦ hh ▸ zero_vadd _ p⟩
  have h' : (h +ᵥ p).snd = p.snd := by
    obtain ⟨x, β⟩ := p
    exact eq_of_heq (LoopCappedOrbit.ext_iff.1 hp).2
  have hh := (CylinderClass.eq_vadd_iff_vsub_eq _ _ _).1 ((vadd_snd h p).symm.trans h').symm
  rwa [CylinderClass.vsub_self, eq_comm, neg_eq_zero, AddEquivClass.map_eq_zero_iff] at hh

/-- **The torus classes act freely on the capped solutions**, stated with Mathlib's class of
cancellative actions, which for a group action means free. -/
instance : IsCancelVAdd (torusClasses c) (LoopCappedOrbit R H c) where
  left_cancel' g _ _ := (vadd_left_cancel_iff g).1
  right_cancel' g h p hgh := by
    rw [← sub_eq_zero, ← vadd_eq_self_iff (p := h +ᵥ p), vadd_vadd, sub_add_cancel, hgh]

/-- **The orbits of the torus classes are the solutions**: two capped solutions lie in one orbit
of `torusClasses c` exactly when their periodic solutions agree. -/
theorem addOrbitRel_iff {p q : LoopCappedOrbit R H c} :
    AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c) p q ↔ p.fst = q.fst := by
  obtain ⟨x, β⟩ := p
  obtain ⟨y, β'⟩ := q
  rw [AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  refine ⟨fun ⟨h, hh⟩ ↦ by rw [← hh, vadd_fst], ?_⟩
  rintro (rfl : x = y)
  refine ⟨-(R.torusClassesEquiv c).symm (β -ᵥ β'), LoopCappedOrbit.ext rfl (heq_of_eq ?_)⟩
  rw [vadd_snd, map_neg, neg_neg, AddEquiv.apply_symm_apply]
  exact CylinderClass.vsub_vadd β β'

/-- Over a solution whose loop lies in `c` there is a capping: a class of cylinders from the
reference loop of `c` to its loop. -/
instance (x : {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
    ZerothHomotopy.mk (periodicSolutionLoop x) = c}) :
    Nonempty (CylinderClass (R.point c) (periodicSolutionLoop x.val)) :=
  CylinderClass.nonempty_iff.2 ((R.mk_point c).trans x.property.symm)

variable (R H c) in
/-- **The orbits of the torus classes are the solutions in `c`**: the orbit space of
`LoopCappedOrbit R H c` is equivalent to the set of one-periodic solutions whose loops lie in `c`,
by the solution of a capped solution. The inverse caps a solution by any class of cylinders. -/
def orbitRelQuotientEquiv :
    AddAction.orbitRel.Quotient (torusClasses c) (LoopCappedOrbit R H c) ≃
      {x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1 //
        ZerothHomotopy.mk (periodicSolutionLoop x) = c} where
  toFun := Quotient.lift fst fun _ _ ↦ addOrbitRel_iff.1
  invFun x := Quotient.mk _ ⟨x, Classical.arbitrary _⟩
  left_inv := Quotient.ind fun _ ↦ Quotient.sound (addOrbitRel_iff.2 rfl)
  right_inv _ := rfl

/-- The equivalence sends the orbit of a capped solution to its solution. -/
@[simp]
theorem orbitRelQuotientEquiv_mk (p : LoopCappedOrbit R H c) :
    orbitRelQuotientEquiv R H c
      (Quotient.mk (AddAction.orbitRel (torusClasses c) (LoopCappedOrbit R H c)) p) = p.fst :=
  (rfl)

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
  exact .of_equiv _ (orbitRelQuotientEquiv R H c).symm

end LoopCappedOrbit

end SymplecticGeometry.Floer

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic

/-!
# The coefficient field of a cylinder frame does not depend on the connection

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`. The coefficient field `CylinderFrame.frameCoeffOf Φ cov` reads in `Φ` the operator `D + Z`,
with `D` Tau Ceti's covariant linearization of the Floer operator of the flow line `x.flowLine i`
for the connection `cov` and `Z = x.cylinderFrozenDeriv i z cov` the covariant derivative of the
frozen perturbation field. Each of `D` and `Z` depends on `cov`, but their sum does not when
`cov` is torsion-free. This file proves it, at every point and on every jet.

## Main results

* `CylinderFrame.zeroOrderCoeff_eq_of_isTorsionFree`: the coefficient of order zero is the same
  for any two torsion-free connections.
* `CylinderFrame.frameCoeffOf_eq_of_isTorsionFree`: so is the coefficient field.
* `CylinderFrame.frameCoeffOf_eq_frameCoeff`: for every torsion-free `cov`, `frameCoeffOf Φ cov`
  is `frameCoeff Φ`, the field built on `CovariantDerivative.torsionFreeConnection I M`.

## Proof

Let `Δ = cov.difference cov'` be the difference tensor of the two connections, `y` the point of
`x.u` at `z`, `ξ` the field `w ↦ Φ w a` along the cylinder, `F` the Floer operator of `x.u` on the
cylinder and `P = x.cylinderFrozenField i z x.e` the frozen perturbation field. Changing the
connection adds `Δ(ξ, F)` to `D ξ` (Tau Ceti's
`TauCeti.SmoothTwoForm.floerLinearization_sub_floerLinearization`) and `Δ(P(y), ξ)` to `Z ξ`
(`CovariantDerivative.difference_apply`). The tensor of two torsion-free connections is symmetric
(`CovariantDerivative.IsTorsionFree.difference_apply_comm`), so the sum of the two changes is
`Δ(ξ, F + P(y))`, and `F + P(y) = 0` is the perturbed Floer equation of `x`
(`ThickenedTrajectory.floerOperator_add_cylinderFrozenField_eq_zero`). This is the argument of
Tau Ceti's `TauCeti.SmoothTwoForm.floerLinearization_eq_of_floerOperator_eq_zero`, with the term
`Z` added.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open TauCeti TauCeti.Manifold
open scoped Manifold

namespace SymplecticGeometry

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A} {i : Fin (x.domain.length + 1)}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)
  {cov cov' : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)}

/-- **The coefficient of order zero of a cylinder frame does not depend on the torsion-free
connection.** For torsion-free connections `cov` and `cov'` on `TM`,
`CylinderFrame.zeroOrderCoeff Φ cov` and `CylinderFrame.zeroOrderCoeff Φ cov'` agree at every
point. -/
theorem zeroOrderCoeff_eq_of_isTorsionFree (htor : cov.IsTorsionFree)
    (htor' : cov'.IsTorsionFree) : Φ.zeroOrderCoeff cov = Φ.zeroOrderCoeff cov' := by
  funext z
  refine ContinuousLinearMap.ext fun a ↦ ?_
  rw [zeroOrderCoeff_apply, zeroOrderCoeff_apply]
  congr 1
  set y := x.u (x.domain.cylinderPoint i z)
  have hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) fun z' ↦ x.u (x.domain.cylinderPoint i z') :=
    x.contMDiff_cylinder i
  have hKs : MDifferentiableAt I I.tangent (fun y : M ↦
      (⟨y, ω.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) y⟩ : TangentBundle I M)) y := by
    simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply]
    exact Bundle.mdifferentiableAt_zeroSection ℝ (TangentSpace I : M → Type)
  -- The change of `D`.
  have hD := ω.floerLinearization_sub_floerLinearization htor htor'
    (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
    (σ.flowLineHamiltonian (x.flowLine i)) (u := fun z' ↦ x.u (x.domain.cylinderPoint i z'))
    (fun w ↦ Φ w a) (z := z)
    ((hu.comp (contDiff_id.prodMk contDiff_const).contMDiff).mdifferentiableAt (by simp))
    ((hu.comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp))
    ((σ.J ((x.flowLine i).curve z.1)).mdifferentiableAt_toEndomorphism y) hKs
    ((σ.contMDiff_hamiltonianVectorField_flowLineHamiltonian (x.flowLine i) z y).mdifferentiableAt
      (by simp))
  -- The change of `Z`. The vector `Φ z a` is read in `E`; the tensor `Δ` at `y` takes it in the
  -- tangent space there, which `show` names so that `rw` finds it in the goal below.
  have hZ : x.cylinderFrozenDeriv i z cov (Φ z a) - x.cylinderFrozenDeriv i z cov' (Φ z a) =
      cov.difference cov' y (show TangentSpace I y from Φ z a)
        (x.cylinderFrozenField i z x.e y) := by
    rw [htor.difference_apply_comm htor',
      cov.difference_apply cov' (x.mdifferentiableAt_cylinderFrozenField i z x.e y),
      cylinderFrozenDeriv_def, cylinderFrozenDeriv_def]
    exact (sub_apply _ _ _).symm
  rw [← sub_eq_zero]
  calc _ = (ω.floerLinearization cov
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) (fun z' ↦ x.u (x.domain.cylinderPoint i z'))
          (fun w ↦ Φ w a) z -
        ω.floerLinearization cov'
          (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y) (fun _ _ ↦ 0)
          (σ.flowLineHamiltonian (x.flowLine i)) (fun z' ↦ x.u (x.domain.cylinderPoint i z'))
          (fun w ↦ Φ w a) z) +
        (x.cylinderFrozenDeriv i z cov (Φ z a) - x.cylinderFrozenDeriv i z cov' (Φ z a)) := by
        abel
    _ = cov.difference cov' y (Φ z a)
          (ω.floerOperator (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
              (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
              (fun z' ↦ x.u (x.domain.cylinderPoint i z')) z +
            x.cylinderFrozenField i z x.e y) := by
        rw [hD, hZ]
        exact (map_add _ _ _).symm
    _ = 0 := by
        rw [x.floerOperator_add_cylinderFrozenField_eq_zero i z, map_zero]

/-- **The coefficient field of a cylinder frame does not depend on the torsion-free
connection.** For torsion-free connections `cov` and `cov'` on `TM`,
`CylinderFrame.frameCoeffOf Φ cov` and `CylinderFrame.frameCoeffOf Φ cov'` agree at every point
and on every jet. -/
theorem frameCoeffOf_eq_of_isTorsionFree (htor : cov.IsTorsionFree)
    (htor' : cov'.IsTorsionFree) : Φ.frameCoeffOf cov = Φ.frameCoeffOf cov' := by
  funext z
  rw [frameCoeffOf_def, frameCoeffOf_def, Φ.zeroOrderCoeff_eq_of_isTorsionFree htor htor']

/-- **The coefficient field of a cylinder frame is that of any torsion-free connection**:
for every torsion-free connection `cov` on `TM`, `CylinderFrame.frameCoeffOf Φ cov` is
`CylinderFrame.frameCoeff Φ`. -/
theorem frameCoeffOf_eq_frameCoeff (htor : cov.IsTorsionFree) :
    Φ.frameCoeffOf cov = Φ.frameCoeff := by
  rw [frameCoeff_def]
  exact Φ.frameCoeffOf_eq_of_isTorsionFree htor
    CovariantDerivative.isTorsionFree_torsionFreeConnection

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

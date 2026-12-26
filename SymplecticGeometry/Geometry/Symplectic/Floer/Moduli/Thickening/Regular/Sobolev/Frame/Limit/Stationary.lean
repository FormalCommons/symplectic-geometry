/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.TrivializedCoeff

/-!
# The linearization at the stationary cylinders of the ends, in the limit frames

A frame `Φ` along a cylinder of a thickened Floer trajectory tends at `-∞` and at `+∞` to loops
`ψ` of unitary frames along the periodic orbits `γ` of the two ends
(`CylinderFrame.limitFrameAtBot`, `CylinderFrame.limitFrameAtTop`). This file
shows that the covariant linearization of the Floer operator for the structure and the Hamiltonian
of the vertex of an end, at the stationary cylinder
`(s, t) ↦ γ t`, read in the frame `ψ`, is the stationary operator `∂ₛ + i (∂ₜ - T_t)` of the limit
loop `T` of that end (`CylinderFrame.limitLoopAtBot`, `CylinderFrame.limitLoopAtTop`): on the field
`(s, t) ↦ ψ t a` of a fixed vector `a`, it is `ψ t (-(i • T_t a))`, the term of order zero of that
operator.

This is `IsUnitaryLoopFrame.floerLinearization_eq_trivializedCoeff`, which comes from Tau Ceti's
`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff` (in the namespace
`TauCeti.SmoothTwoForm`), together with `CylinderFrame.coe_limitLoopAtBot` and
`CylinderFrame.coe_limitLoopAtTop`, which say that the limit loops are the trivialized coefficients
of the limit frames relative to the linearized flows of the orbits.

## Main results

* `CylinderFrame.floerLinearization_limitFrameAtBot`,
  `CylinderFrame.floerLinearization_limitFrameAtTop`: at each end, the covariant linearization at
  the stationary cylinder over the orbit, applied to the limit frame on a fixed vector `a`, is the
  limit frame applied to `-(i • T_t a)`, for the limit loop `T` of that end.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator at a
  nondegenerate periodic orbit in a unitary trivialization).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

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
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The linearization at the stationary cylinder of the end `-∞`, in the limit frame.** Let `γ`
be the periodic orbit of the end `-∞` of the cylinder, `ψ = Φ.limitFrameAtBot` the limit of the
frame there and `T = Φ.limitLoopAtBot` its limit loop. For a torsion-free connection, the
covariant linearization of the Floer operator for the structure `J` and the Hamiltonian `H` of
the vertex of that end (`Ks = 0`, `Kt = -H_t`) at the stationary cylinder `(s, t) ↦ γ t`, applied
to `(s, t) ↦ ψ t a`, is `ψ t (-(i • T_t a))`: in the frame `ψ`, that operator is the stationary
operator `∂ₛ + i (∂ₜ - T_t)`. -/
theorem floerLinearization_limitFrameAtBot (htor : cov.IsTorsionFree) (z : ℝ × ℝ) (a : F) :
    ω.floerLinearization cov (fun _ y ↦ (σ.vertexJ (x.orbit i.castSucc).1).toEndomorphism y)
        (fun _ _ ↦ 0) (fun w ↦ -σ.vertexH (x.orbit i.castSucc).1 w.2)
        (fun w ↦ (x.orbit i.castSucc).2.val w.2) (fun w ↦ Φ.limitFrameAtBot w.2 a) z =
      Φ.limitFrameAtBot z.2 (-(Complex.I • Φ.limitLoopAtBot z.2 a)) := by
  have hX := σ.contMDiff_hamiltonianVectorField_neg_vertexH (x.orbit i.castSucc).1
  have hγ := (mem_periodicSolutions.1 (x.orbit i.castSucc).2.property).1
  rw [Φ.isUnitaryLoopFrame_limitFrameAtBot.floerLinearization_eq_trivializedCoeff cov htor
    (G := fun u ↦ -σ.vertexH (x.orbit i.castSucc).1 u) (hX.of_le (by simp)) (hX.of_le (by simp))
    hγ, ← congrFun (Φ.coe_limitLoopAtBot _ hγ) z.2]

/-- **The linearization at the stationary cylinder of the end `+∞`, in the limit frame.** Let `γ`
be the periodic orbit of the end `+∞` of the cylinder, `ψ = Φ.limitFrameAtTop` the limit of the
frame there and `T = Φ.limitLoopAtTop` its limit loop. For a torsion-free connection, the
covariant linearization of the Floer operator for the structure `J` and the Hamiltonian `H` of
the vertex of that end (`Ks = 0`, `Kt = -H_t`) at the stationary cylinder `(s, t) ↦ γ t`, applied
to `(s, t) ↦ ψ t a`, is `ψ t (-(i • T_t a))`: in the frame `ψ`, that operator is the stationary
operator `∂ₛ + i (∂ₜ - T_t)`. -/
theorem floerLinearization_limitFrameAtTop (htor : cov.IsTorsionFree) (z : ℝ × ℝ) (a : F) :
    ω.floerLinearization cov (fun _ y ↦ (σ.vertexJ (x.orbit i.succ).1).toEndomorphism y)
        (fun _ _ ↦ 0) (fun w ↦ -σ.vertexH (x.orbit i.succ).1 w.2)
        (fun w ↦ (x.orbit i.succ).2.val w.2) (fun w ↦ Φ.limitFrameAtTop w.2 a) z =
      Φ.limitFrameAtTop z.2 (-(Complex.I • Φ.limitLoopAtTop z.2 a)) := by
  have hX := σ.contMDiff_hamiltonianVectorField_neg_vertexH (x.orbit i.succ).1
  have hγ := (mem_periodicSolutions.1 (x.orbit i.succ).2.property).1
  rw [Φ.isUnitaryLoopFrame_limitFrameAtTop.floerLinearization_eq_trivializedCoeff cov htor
    (G := fun u ↦ -σ.vertexH (x.orbit i.succ).1 u) (hX.of_le (by simp)) (hX.of_le (by simp))
    hγ, ← congrFun (Φ.coe_limitLoopAtTop _ hγ) z.2]

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

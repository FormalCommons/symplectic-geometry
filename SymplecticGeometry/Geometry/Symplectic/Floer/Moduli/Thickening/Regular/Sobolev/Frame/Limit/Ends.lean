/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian

/-!
# The coefficient of order zero of a cylinder frame near the ends

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, and `v` the vertex of the orbit at one end of the cylinder: `(x.orbit i.succ).1` at `+∞`,
`(x.orbit i.castSucc).1` at `-∞`. Far enough along that end, the coefficient of order zero
`CylinderFrame.zeroOrderCoeff Φ cov` of the operator read in `Φ` equals Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` in `Φ` of the covariant linearization
`ω.floerLinearization cov` of the Floer operator for the data `(σ.vertexJ v, -σ.vertexH v)` of
the vertex alone, with no term from the perturbations of the thickening. This is the first step
towards the limits of the coefficient field `CylinderFrame.frameCoeff Φ` at the ends.

## Main results

* `ThickenedTrajectory.CylinderFrame.eventually_zeroOrderCoeff_eq_atTop`,
  `ThickenedTrajectory.CylinderFrame.eventually_zeroOrderCoeff_eq_atBot`: near each end, the
  coefficient of order zero is the coefficient `floerFrameCoeff` in the frame of the covariant
  linearization for the data of the vertex of that end.

## Proof

Three facts hold near each end: the covariant derivative of the frozen perturbation field
vanishes (`ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atTop`); the structure
along the flow line is that of the vertex (`PreTrajectory.eventually_J_curve_eq_atTop`); and the
Hamiltonian along it is minus that of the vertex
(`PreTrajectory.eventually_flowLineHamiltonian_eq_atTop`). The coefficient `floerFrameCoeff` at a
point sees the Floer data only at that point (`TauCeti.SmoothTwoForm.floerFrameCoeff_congr`), so
these pointwise equalities suffice.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder near its ends).
-/

public section

open Filter TauCeti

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

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))

/-- At a point `(s, t)` where the structure along the flow line is that of a vertex `v`, the
Hamiltonian along it is `-σ.vertexH v`, and the covariant derivative of the frozen perturbation
field vanishes, the coefficient of order zero of the frame is Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` in the frame of the covariant linearization for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex. -/
theorem zeroOrderCoeff_eq_floerFrameCoeff_of_eq {v : Fin (n + 1)} {s t : ℝ}
    (hJ : σ.J ((x.flowLine i).curve s) = σ.vertexJ v)
    (hH : σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH v t)
    (hZ : x.cylinderFrozenDeriv i (s, t) cov = 0) :
    Φ.zeroOrderCoeff cov (s, t) =
      haveI := Φ.finiteDimensional
      ω.floerFrameCoeff cov (fun _ y ↦ (σ.vertexJ v).toEndomorphism y) (fun _ _ ↦ 0)
        (fun w ↦ -σ.vertexH v w.2) (x.cylinderMap i) (fun w ↦ Φ w) (s, t) := by
  have := Φ.finiteDimensional
  rw [zeroOrderCoeff_def, hZ]
  -- `rw` cannot remove the zero map: the tangent spaces along the cylinder are `E` only after
  -- unfolding, and the rewritten goal is not type-correct.
  refine (congrArg (_ + ·) ((congrArg _ (ContinuousLinearMap.zero_comp _)).trans
    (ContinuousLinearMap.comp_zero _))).trans ((add_zero _).trans ?_)
  exact SmoothTwoForm.floerFrameCoeff_congr ω cov _ _ _ _ (funext fun y ↦ by rw [hJ]) rfl hH
    (.of_forall fun _ ↦ rfl)

/-- **Near `+∞`, the coefficient of order zero of a frame is that of the vertex data.** For `s`
large and all `t`, the coefficient of order zero of `Φ` at `(s, t)` is Tau Ceti's coefficient
`TauCeti.SmoothTwoForm.floerFrameCoeff` in `Φ` of the covariant linearization of the Floer
operator for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex `v = (x.orbit i.succ).1` of the
orbit at the positive end: the perturbations of the thickening play no part there. -/
theorem eventually_zeroOrderCoeff_eq_atTop :
    ∀ᶠ s in atTop, ∀ t, Φ.zeroOrderCoeff cov (s, t) =
      haveI := Φ.finiteDimensional
      ω.floerFrameCoeff cov
        (fun _ y ↦ (σ.vertexJ (x.orbit i.succ).1).toEndomorphism y) (fun _ _ ↦ 0)
        (fun w ↦ -σ.vertexH (x.orbit i.succ).1 w.2)
        (x.cylinderMap i) (fun w ↦ Φ w) (s, t) := by
  filter_upwards [x.eventually_J_curve_eq_atTop i, x.eventually_flowLineHamiltonian_eq_atTop i,
    x.eventually_cylinderFrozenDeriv_eq_zero_atTop i cov] with s hJ hH hZ t
  exact Φ.zeroOrderCoeff_eq_floerFrameCoeff_of_eq cov hJ (hH t) (hZ t)

/-- **Near `-∞`, the coefficient of order zero of a frame is that of the vertex data.** For `s`
small enough and all `t`, the coefficient of order zero of `Φ` at `(s, t)` is Tau Ceti's
coefficient `TauCeti.SmoothTwoForm.floerFrameCoeff` in `Φ` of the covariant linearization of the
Floer operator for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex
`v = (x.orbit i.castSucc).1` of the orbit at the negative end: the perturbations of the
thickening play no part there. -/
theorem eventually_zeroOrderCoeff_eq_atBot :
    ∀ᶠ s in atBot, ∀ t, Φ.zeroOrderCoeff cov (s, t) =
      haveI := Φ.finiteDimensional
      ω.floerFrameCoeff cov
        (fun _ y ↦ (σ.vertexJ (x.orbit i.castSucc).1).toEndomorphism y) (fun _ _ ↦ 0)
        (fun w ↦ -σ.vertexH (x.orbit i.castSucc).1 w.2)
        (x.cylinderMap i) (fun w ↦ Φ w) (s, t) := by
  filter_upwards [x.eventually_J_curve_eq_atBot i, x.eventually_flowLineHamiltonian_eq_atBot i,
    x.eventually_cylinderFrozenDeriv_eq_zero_atBot i cov] with s hJ hH hZ t
  exact Φ.zeroOrderCoeff_eq_floerFrameCoeff_of_eq cov hJ (hH t) (hZ t)

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

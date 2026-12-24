/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.Congr
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian

/-!
# The coefficient of order zero of a cylinder frame near the ends

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, and `v` the vertex of the orbit at one end of the cylinder: `(x.orbit i.succ).1` at `+∞`,
`(x.orbit i.castSucc).1` at `-∞`. Far enough along that end, the coefficient of order zero
`CylinderFrame.zeroOrderCoeff Φ cov` of the operator read in `Φ` is that of Tau Ceti's covariant
linearization `ω.floerLinearization cov` of the Floer operator for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex alone, read in `Φ`, with no term from the
perturbations of the thickening. This is the first step towards the limits of the coefficient
field `CylinderFrame.frameCoeff Φ` at the ends.

## Main results

* `ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atTop`,
  `ThickenedTrajectory.eventually_cylinderFrozenDeriv_eq_zero_atBot`: near each end, the covariant
  derivative of the frozen perturbation field vanishes.
* `ThickenedTrajectory.CylinderFrame.eventually_zeroOrderCoeff_eq_atTop`,
  `ThickenedTrajectory.CylinderFrame.eventually_zeroOrderCoeff_eq_atBot`: near each end, the
  coefficient of order zero is that of the covariant linearization for the data of the vertex of
  that end.

## Proof

Three facts hold near each end: the frozen perturbation field vanishes
(`ThickenedTrajectory.eventually_cylinderFrozenField_eq_zero_atTop`), so its covariant derivative
does (`CovariantDerivative.zero`); the structure along the flow line is that of the vertex
(`JHSimplex.eventually_J_eq_vertexJ_of_tendsto`); and the Hamiltonian along it is minus that of
the vertex (`JHSimplex.eventually_flowLineHamiltonian_eq_atTop`). The covariant linearization at a
point sees its data only at that point
(`TauCeti.SmoothTwoForm.floerLinearization_congr_data`), so these pointwise equalities suffice.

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

variable (x i) in
/-- **The covariant derivative of the frozen perturbation field vanishes near `+∞`**, for every
connection: so does the field (`eventually_cylinderFrozenField_eq_zero_atTop`). -/
theorem eventually_cylinderFrozenDeriv_eq_zero_atTop
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    ∀ᶠ s in atTop, ∀ t, x.cylinderFrozenDeriv i (s, t) cov = 0 := by
  filter_upwards [x.eventually_cylinderFrozenField_eq_zero_atTop i] with s hs t
  rw [cylinderFrozenDeriv_def, hs t, LinearMap.zero_apply, cov.zero, Pi.zero_apply]

variable (x i) in
/-- **The covariant derivative of the frozen perturbation field vanishes near `-∞`**, for every
connection: so does the field (`eventually_cylinderFrozenField_eq_zero_atBot`). -/
theorem eventually_cylinderFrozenDeriv_eq_zero_atBot
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y)) :
    ∀ᶠ s in atBot, ∀ t, x.cylinderFrozenDeriv i (s, t) cov = 0 := by
  filter_upwards [x.eventually_cylinderFrozenField_eq_zero_atBot i] with s hs t
  rw [cylinderFrozenDeriv_def, hs t, LinearMap.zero_apply, cov.zero, Pi.zero_apply]

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))

/-- At a point `(s, t)` where the structure along the flow line is that of a vertex `v`, the
Hamiltonian along it is `-σ.vertexH v`, and the covariant derivative of the frozen perturbation
field vanishes, the coefficient of order zero of the frame is that of the covariant linearization
for the data `(σ.vertexJ v, -σ.vertexH v)` of the vertex. -/
theorem zeroOrderCoeff_apply_of_eq {v : Fin (n + 1)} {s t : ℝ}
    (hJ : σ.J ((x.flowLine i).curve s) = σ.vertexJ v)
    (hH : σ.flowLineHamiltonian (x.flowLine i) (s, t) = -σ.vertexH v t)
    (hZ : x.cylinderFrozenDeriv i (s, t) cov = 0) (a : F) :
    Φ.zeroOrderCoeff cov (s, t) a =
      (Φ.toEquiv (s, t)).symm
        (ω.floerLinearization cov (fun _ y ↦ (σ.vertexJ v).toEndomorphism y) (fun _ _ ↦ 0)
          (fun w ↦ -σ.vertexH v w.2) (fun z' ↦ x.u (x.domain.cylinderPoint i z'))
          (fun w ↦ Φ w a) (s, t)) := by
  have hD := SmoothTwoForm.floerLinearization_congr_data ω cov
    (J := fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
    (J' := fun _ y ↦ (σ.vertexJ v).toEndomorphism y) (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0)
    (Kt' := fun w ↦ -σ.vertexH v w.2)
    (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a)
    (funext fun y ↦ by rw [hJ]) rfl hH
  rw [zeroOrderCoeff_apply, hZ, hD]
  -- What is left is `D + 0 (Φ (s, t) a) = D`, the zero map applied to a vector; the sum is taken
  -- in `E`, the tangent space at the point by definition, so `rw` cannot reach the term.
  exact congrArg (Φ.toEquiv (s, t)).symm (add_zero (M := E) _)

/-- **Near `+∞`, the coefficient of order zero of a frame is that of the vertex data.** For `s`
large, for all `t` and `a`, the coefficient of order zero of `Φ` at `(s, t)` sends `a` to the
reading in `Φ` of the covariant linearization of the Floer operator for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex `v = (x.orbit i.succ).1` of the orbit at the positive
end, applied to the field `w ↦ Φ w a`: the perturbations of the thickening play no part there. -/
theorem eventually_zeroOrderCoeff_eq_atTop :
    ∀ᶠ s in atTop, ∀ t a, Φ.zeroOrderCoeff cov (s, t) a =
      (Φ.toEquiv (s, t)).symm
        (ω.floerLinearization cov
          (fun _ y ↦ (σ.vertexJ (x.orbit i.succ).1).toEndomorphism y) (fun _ _ ↦ 0)
          (fun w ↦ -σ.vertexH (x.orbit i.succ).1 w.2)
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) (s, t)) := by
  have hJ := σ.eventually_J_eq_vertexJ_of_tendsto (x.flowLine i).tendsto_curve_atTop
  have hH := σ.eventually_flowLineHamiltonian_eq_atTop (x.flowLine i)
  rw [← x.fst_orbit_succ] at hJ hH
  filter_upwards [hJ, hH, eventually_cylinderFrozenDeriv_eq_zero_atTop x i cov] with s hJ hH hZ t
  exact Φ.zeroOrderCoeff_apply_of_eq cov hJ (hH t) (hZ t)

/-- **Near `-∞`, the coefficient of order zero of a frame is that of the vertex data.** For `s`
small enough, for all `t` and `a`, the coefficient of order zero of `Φ` at `(s, t)` sends `a` to
the reading in `Φ` of the covariant linearization of the Floer operator for the data
`(σ.vertexJ v, -σ.vertexH v)` of the vertex `v = (x.orbit i.castSucc).1` of the orbit at the
negative end, applied to the field `w ↦ Φ w a`: the perturbations of the thickening play no part
there. -/
theorem eventually_zeroOrderCoeff_eq_atBot :
    ∀ᶠ s in atBot, ∀ t a, Φ.zeroOrderCoeff cov (s, t) a =
      (Φ.toEquiv (s, t)).symm
        (ω.floerLinearization cov
          (fun _ y ↦ (σ.vertexJ (x.orbit i.castSucc).1).toEndomorphism y) (fun _ _ ↦ 0)
          (fun w ↦ -σ.vertexH (x.orbit i.castSucc).1 w.2)
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) (s, t)) := by
  have hJ := σ.eventually_J_eq_vertexJ_of_tendsto (x.flowLine i).tendsto_curve_atBot
  have hH := σ.eventually_flowLineHamiltonian_eq_atBot (x.flowLine i)
  rw [← x.fst_orbit_castSucc] at hJ hH
  filter_upwards [hJ, hH, eventually_cylinderFrozenDeriv_eq_zero_atBot x i cov] with s hJ hH hZ t
  exact Φ.zeroOrderCoeff_apply_of_eq cov hJ (hH t) (hZ t)

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Continuity of the coefficients of a cylinder frame

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, and `D = ω.floerLinearization cov` Tau Ceti's covariant linearization of the Floer operator
along that cylinder, for the structure `σ.J` along the flow line `x.flowLine i`, the
Hamiltonian `σ.flowLineHamiltonian (x.flowLine i)` in `t` and none in `s`. This file shows that
for each `a : F` the vector field `z ↦ D (w ↦ Φ w a) z` along the cylinder is continuous, as a map
into the tangent bundle of `M`, for every continuous connection `cov` on `TM`. These are the
vector fields from which `CylinderFrame.zeroOrderCoeff` is built.

It is the case of `TauCeti.SmoothTwoForm.continuous_floerLinearization_tangentBundle` in which
the vector field is the frame applied to `a`, smooth by `CylinderFrame.contMDiff`; the structure
along the flow line is smooth in `(z, y)` by `Floer.JHSimplex.contMDiff_toEndomorphism_J_flowLine`,
the Hamiltonian vector field in `t` by
`Floer.JHSimplex.contMDiff_uncurry_hamiltonianVectorField_flowLineHamiltonian`, and the
Hamiltonian vector field in `s`, that of the zero Hamiltonian, by
`TauCeti.SmoothTwoForm.contMDiff_hamiltonianVectorField_const`.

## Main results

* `Floer.ThickenedTrajectory.CylinderFrame.continuous_floerLinearization`: the covariant
  linearization along the cylinder of the frame applied to a vector is continuous.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 3.1 (the linearized operator along a map).
-/

public section

open CovariantDerivative TauCeti TauCeti.Manifold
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

/-- **The covariant linearization of a frame vector along a cylinder is continuous.** Let `Φ` be
a frame along the cylinder `i` of a thickened trajectory `x`, `cov` a continuous connection on
`TM` and `a : F`. Then the covariant linearization of the Floer operator along the cylinder, for
the structure along the flow line `x.flowLine i`, no Hamiltonian in `s` and its Hamiltonian in
`t`, applied to the vector field `w ↦ Φ w a`, is continuous as a map into the tangent bundle. -/
theorem continuous_floerLinearization (Φ : x.CylinderFrame i F)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [ContMDiffCovariantDerivative cov 0] (a : F) :
    Continuous fun z ↦
      (⟨x.u (x.domain.cylinderPoint i z),
        ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) z⟩ :
        TangentBundle I M) := by
  have hJ := (σ.contMDiff_toEndomorphism_J_flowLine (x.flowLine i)).of_le (m := 1) (by simp)
  have hKt := (σ.contMDiff_uncurry_hamiltonianVectorField_flowLineHamiltonian
    (x.flowLine i)).of_le (m := 1) (by simp)
  have hξ := (Φ.contMDiff a).of_le (m := 1) (by simp)
  rw [PreTrajectory.cylinderMap_def] at hξ
  exact ω.continuous_floerLinearization_tangentBundle cov hJ
    ((ω.contMDiff_hamiltonianVectorField_const 0 (by simp)).comp contMDiff_snd) hKt hξ

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

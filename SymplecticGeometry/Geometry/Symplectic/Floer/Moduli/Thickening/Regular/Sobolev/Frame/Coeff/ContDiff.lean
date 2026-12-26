/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.CylinderFrozenDeriv

/-!
# Smoothness of the coefficients of a cylinder frame

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, and `D = ω.floerLinearization cov` Tau Ceti's covariant linearization of the Floer operator
along that cylinder, as in `Sobolev/Frame/Coeff/Basic.lean`. This file shows that the
coefficient fields of the operator read in `Φ` are smooth: for a connection `cov` on `TM` of
class `C^k`, with `k ≤ ∞`, the coefficient of order zero and the coefficient field
`frameCoeffOf Φ cov` are `C^k` maps `ℝ × ℝ → F →L[ℝ] F` and `ℝ × ℝ → F × F × F →L[ℝ] F`, and
`frameCoeff Φ`, built on a smooth connection, is `C^∞`. The continuity results of
`Sobolev/Frame/Coeff/Continuous.lean` are the case of order `0`.

The frame applied to a vector is smooth into the tangent bundle (`CylinderFrame.contMDiff`), and
so are the structure along the flow line and the Hamiltonian vector fields in `s` and in `t`, so
`contMDiff_floerLinearization_tangentBundle`, the `C^k` form of Tau Ceti's
`TauCeti.SmoothTwoForm.continuous_floerLinearization_tangentBundle`, makes the covariant
linearization of each frame vector `C^k`; `contMDiff_cylinderFrozenDeriv_apply` does the same
for the frozen perturbation term, and the frame reads both `C^k`
(`CylinderFrame.contDiff_toEquiv_symm_apply`). Since `F` is finite-dimensional, this is
smoothness in the operator norm (`contDiff_clm_apply_iff`), and
`TauCeti.contDiff_firstOrderJetCoeff` passes it to the field on jets.

The order is at most `∞`, not analytic: the frame and the connection are only smooth.

## Main results

* `Floer.ThickenedTrajectory.CylinderFrame.contMDiff_floerLinearization`: the covariant
  linearization along the cylinder of the frame applied to a vector is `C^k` into the tangent
  bundle, for a `C^k` connection.
* `Floer.ThickenedTrajectory.CylinderFrame.contDiff_zeroOrderCoeff`: the coefficient of order
  zero is `C^k`, for a `C^k` connection.
* `Floer.ThickenedTrajectory.CylinderFrame.contDiff_frameCoeffOf`,
  `Floer.ThickenedTrajectory.CylinderFrame.contDiff_frameCoeff`: the coefficient fields of the
  frame are `C^k` and `C^∞`.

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

/-- **The covariant linearization of a frame vector along a cylinder is `C^k`.** Let `Φ` be a
frame along the cylinder `i` of a thickened trajectory `x`, `cov` a connection on `TM` of class
`C^k`, `k ≤ ∞`, and `a : F`. Then the covariant linearization of the Floer operator along the
cylinder, for the structure along the flow line `x.flowLine i`, no Hamiltonian in `s` and its
Hamiltonian in `t`, applied to the vector field `w ↦ Φ w a`, is `C^k` as a map into the tangent
bundle. -/
theorem contMDiff_floerLinearization {k : WithTop ℕ∞} [ENat.LEInfty k] (Φ : x.CylinderFrame i F)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [ContMDiffCovariantDerivative cov k] (a : F) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent k fun z ↦
      (⟨x.u (x.domain.cylinderPoint i z),
        ω.floerLinearization cov (fun z' y ↦ (σ.J ((x.flowLine i).curve z'.1)).toEndomorphism y)
          (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i))
          (fun z' ↦ x.u (x.domain.cylinderPoint i z')) (fun w ↦ Φ w a) z⟩ :
        TangentBundle I M) := by
  lift k to ℕ∞ using ENat.LEInfty.ne_top k
  have hk : (k : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hJ := (σ.contMDiff_toEndomorphism_J_flowLine (x.flowLine i)).of_le hk
  have hKt := (σ.contMDiff_uncurry_hamiltonianVectorField_flowLineHamiltonian
    (x.flowLine i)).of_le hk
  have hξ := (Φ.contMDiff a).of_le hk
  rw [PreTrajectory.cylinderMap_def] at hξ
  exact ω.contMDiff_floerLinearization_tangentBundle cov hJ
    ((ω.contMDiff_hamiltonianVectorField_const 0).comp contMDiff_snd) hKt hξ

/-- **The coefficient of order zero of a frame is `C^k`.** For a connection `cov` on `TM` of
class `C^k`, `k ≤ ∞`, the coefficient of order zero `z ↦ CylinderFrame.zeroOrderCoeff Φ cov z`
of the operator read in the frame `Φ` is `C^k` in the operator norm. -/
theorem contDiff_zeroOrderCoeff {k : WithTop ℕ∞} [ENat.LEInfty k] (Φ : x.CylinderFrame i F)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [ContMDiffCovariantDerivative cov k] :
    ContDiff ℝ k (Φ.zeroOrderCoeff cov) := by
  have := Φ.finiteDimensional
  have hk : k ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := ENat.LEInfty.out
  refine contDiff_clm_apply_iff.2 fun a ↦ ?_
  have hξ := (Φ.contMDiff a).of_le hk
  rw [PreTrajectory.cylinderMap_def] at hξ
  -- `contMDiff_floerLinearization` and `contMDiff_cylinderFrozenDeriv_apply` give their fields
  -- over `fun z ↦ x.u (x.domain.cylinderPoint i z)`, while `contDiff_toEquiv_symm_apply` asks for
  -- fields over `x.cylinderMap i`, whose body this file does not see; generalizing the map
  -- moves them from one to the other.
  have hread : ∀ f : ℝ × ℝ → M, x.cylinderMap i = f → ∀ V : ∀ z, TangentSpace I (f z),
      (ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent k fun z ↦ (⟨f z, V z⟩ : TangentBundle I M)) →
        ContDiff ℝ k fun z ↦ (Φ.toEquiv z).symm (V z) := by
    rintro f rfl V hV
    exact Φ.contDiff_toEquiv_symm_apply hk hV
  simp only [zeroOrderCoeff_apply]
  convert (hread _ (PreTrajectory.cylinderMap_def _ i) _ (Φ.contMDiff_floerLinearization cov a)).add
    (hread _ (PreTrajectory.cylinderMap_def _ i) _
      (x.contMDiff_cylinderFrozenDeriv_apply i cov hξ)) using 1
  exact funext fun z ↦ map_add _ _ _

/-- **The coefficient field of a frame for a `C^k` connection is `C^k`**, for `k ≤ ∞`, as a map
`ℝ × ℝ → F × F × F →L[ℝ] F`. -/
theorem contDiff_frameCoeffOf {k : WithTop ℕ∞} [ENat.LEInfty k] (Φ : x.CylinderFrame i F)
    (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
    [ContMDiffCovariantDerivative cov k] :
    ContDiff ℝ k (Φ.frameCoeffOf cov) := by
  simp only [funext (Φ.frameCoeffOf_def cov)]
  exact contDiff_firstOrderJetCoeff contDiff_const (Φ.contDiff_zeroOrderCoeff cov)

/-- **The coefficient field of a frame is smooth**, as a map `ℝ × ℝ → F × F × F →L[ℝ] F`. -/
theorem contDiff_frameCoeff (Φ : x.CylinderFrame i F) : ContDiff ℝ (⊤ : ℕ∞) Φ.frameCoeff := by
  have := CovariantDerivative.contMDiffCovariantDerivative_torsionFreeConnection (I := I) (M := M)
  rw [frameCoeff_def]
  exact Φ.contDiff_frameCoeffOf _

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.TrivializedCoeff

/-!
# The limit loops of a frame along a cylinder

A frame `Φ` along a cylinder of a thickened Floer trajectory tends at each end to a loop `ψ` of
unitary frames along the periodic orbit `γ` of that end (`CylinderFrame.limitFrameAtBot`,
`CylinderFrame.limitFrameAtTop`). Reading the linearized operator at the stationary cylinder over
`γ` in the frame `ψ` gives the stationary operator `∂ₛ + i (∂ₜ - T_t)` of a loop `T` of
real-linear maps of `F`. This file defines these loops, `Φ.limitLoopAtBot` and
`Φ.limitLoopAtTop`, and proves the facts that make their stationary operators invertible.

As in Tau Ceti's `TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UnitaryFrame`, the
frame `ψ` is written relative to the linearized flow `Φ_γ(t) = dφ_{0,t}(γ 0)` of the orbit,
`ψ t = Φ_γ(t) ∘ Ψ t` with `Ψ t = Φ_γ(t)⁻¹ ∘ ψ t : F → T_(γ 0) M`, and `T` is the trivialized
coefficient `T_t = -Ψ_t⁻¹ Ψ'_t` (`TauCeti.trivializedCoeff Ψ 0`). This is the loop that Tau Ceti's
`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff` (in the
namespace `TauCeti.SmoothTwoForm`) puts in the stationary operator.

The facts about these loops are those of
`IsUnitaryLoopFrame.exists_loop_eq_trivializedCoeff`, for the Hamiltonian vector fields of the
vertex of each end.

## Main definitions

* `CylinderFrame.limitLoopAtBot`, `CylinderFrame.limitLoopAtTop`: the limit loops of a frame at
  the two ends, loops on `AddCircle 1` of real-linear maps of `F`.

## Main results

* `CylinderFrame.coe_limitLoopAtBot`, `CylinderFrame.contDiff_limitLoopAtBot`,
  `CylinderFrame.im_inner_limitLoopAtBot_add_eq_zero`,
  `CylinderFrame.limitFrameAtBot_zero_dysonSeriesLeft_limitLoopAtBot` and
  `CylinderFrame.isNondegenerateDysonSeriesLeft_limitLoopAtBot`, and their versions at
  `+∞`: the limit loop is the trivialized coefficient, it is `C¹` and infinitesimally symplectic,
  its return map is conjugate to the derivative of the return map of the orbit, and so has no
  eigenvalue `1` (`IsNondegenerateDysonSeriesLeft`). These are the hypotheses of Tau Ceti's
  `TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`, whose condition on
  the return map is the determinant form of `IsNondegenerateDysonSeriesLeft`
  (`isNondegenerateDysonSeriesLeft_iff_det_ne_zero`).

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

/-- The trivialized loop of a loop of unitary frames along the orbit at a puncture of a thickened
trajectory, `IsUnitaryLoopFrame.exists_loop_eq_trivializedCoeff` for the Hamiltonian vector
fields `X_{H_t}` of its vertex. -/
private theorem exists_loop_of_isUnitaryLoopFrame (k : Fin (x.domain.length + 2))
    {ψ : ℝ → F →L[ℝ] E}
    (hψ : IsUnitaryLoopFrame ω (σ.vertexJ (x.orbit k).1) (x.orbit k).2.val ψ) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (∀ (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
          (⟨p.2, ω.hamiltonianVectorField (-σ.vertexH (x.orbit k).1 p.1) p.2⟩ :
            TangentBundle I M)))
        (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (x.orbit k).2.val u ((1 : ℝ →L[ℝ] ℝ).smulRight
          (ω.hamiltonianVectorField (-σ.vertexH (x.orbit k).1 u) ((x.orbit k).2.val u)))),
        (fun t : ℝ ↦ T t) = trivializedCoeff (fun t ↦
          ((linearizedFlowAlong (X := fun u ↦ ω.hamiltonianVectorField (-σ.vertexH _ u)) hX hγ
            t).symm.toContinuousLinearMap ∘L ψ t : F →L[ℝ] E)) 0) ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ T t) ∧
      (∀ θ v w, (inner ℂ (T θ v) w).im + (inner ℂ v (T θ w)).im = 0) ∧
      (∀ v, ψ 0 (dysonSeriesLeft (fun t : ℝ ↦ T t) 1 v) =
        mfderiv I I (timeDependentFlowOf
          (fun u ↦ ω.hamiltonianVectorField (-σ.vertexH (x.orbit k).1 u)) 0 1)
          ((x.orbit k).2.val 0) (ψ 0 v)) ∧
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ T t) 1 := by
  have hXs := σ.contMDiff_hamiltonianVectorField_neg_vertexH (x.orbit k).1
  have hγ := (mem_periodicSolutions.1 (x.orbit k).2.property).1
  obtain ⟨T, hT, hrest⟩ := hψ.exists_loop_eq_trivializedCoeff hω
    (X := fun u ↦ ω.hamiltonianVectorField (-σ.vertexH (x.orbit k).1 u))
    (fun t ↦ σ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (σ.contMDiff_vertexH _ t).neg)
    (fun t ↦ by simp only [σ.periodic, JHSimplex.vertexH_def])
    (hXs.of_le (by simp)) (hXs.of_le (by simp)) hγ
    (σ.isNondegenerateFixedPt_vertexH _ (x.orbit k).2)
  exact ⟨T, fun _ _ ↦ hT, hrest⟩

variable (Φ : x.CylinderFrame i F)

namespace CylinderFrame

/-- **The limit loop of a frame at `-∞`**: the loop `T` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` that the linearized operator at the orbit of the end `-∞` becomes in the limit
frame `ψ = Φ.limitFrameAtBot`. Writing `ψ t = Φ_γ(t) ∘ Ψ t` with the linearized flow `Φ_γ` of the
orbit, it is `T_t = -Ψ_t⁻¹ Ψ'_t` (`CylinderFrame.coe_limitLoopAtBot`). -/
def limitLoopAtBot : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose

/-- **The limit loop of a frame at `+∞`**: the loop `T` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` that the linearized operator at the orbit of the end `+∞` becomes in the limit
frame `ψ = Φ.limitFrameAtTop`. Writing `ψ t = Φ_γ(t) ∘ Ψ t` with the linearized flow `Φ_γ` of the
orbit, it is `T_t = -Ψ_t⁻¹ Ψ'_t` (`CylinderFrame.coe_limitLoopAtTop`). -/
def limitLoopAtTop : C(AddCircle (1 : ℝ), F →L[ℝ] F) :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose

/-- The limit loop at `-∞` is the trivialized coefficient `-Ψ_t⁻¹ Ψ'_t` of the limit frame
`ψ = Φ.limitFrameAtBot` written relative to the linearized flow of the orbit,
`Ψ t = Φ_γ(t)⁻¹ ∘ ψ t`. -/
theorem coe_limitLoopAtBot
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.castSucc).1 p.1) p.2⟩ :
        TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (x.orbit i.castSucc).2.val u ((1 : ℝ →L[ℝ] ℝ).smulRight
      (ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.castSucc).1 u)
        ((x.orbit i.castSucc).2.val u)))) :
    (fun t : ℝ ↦ Φ.limitLoopAtBot t) = trivializedCoeff (fun t ↦
      ((linearizedFlowAlong (X := fun u ↦ ω.hamiltonianVectorField (-σ.vertexH _ u)) hX hγ
        t).symm.toContinuousLinearMap ∘L Φ.limitFrameAtBot t : F →L[ℝ] E)) 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.1 hX hγ

/-- The limit loop at `+∞` is the trivialized coefficient `-Ψ_t⁻¹ Ψ'_t` of the limit frame
`ψ = Φ.limitFrameAtTop` written relative to the linearized flow of the orbit,
`Ψ t = Φ_γ(t)⁻¹ ∘ ψ t`. -/
theorem coe_limitLoopAtTop
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.succ).1 p.1) p.2⟩ :
        TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I (x.orbit i.succ).2.val u ((1 : ℝ →L[ℝ] ℝ).smulRight
      (ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.succ).1 u)
        ((x.orbit i.succ).2.val u)))) :
    (fun t : ℝ ↦ Φ.limitLoopAtTop t) = trivializedCoeff (fun t ↦
      ((linearizedFlowAlong (X := fun u ↦ ω.hamiltonianVectorField (-σ.vertexH _ u)) hX hγ
        t).symm.toContinuousLinearMap ∘L Φ.limitFrameAtTop t : F →L[ℝ] E)) 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.1 hX hγ

/-- The limit loop at `-∞` is `C¹` in the time. -/
theorem contDiff_limitLoopAtBot : ContDiff ℝ 1 fun t : ℝ ↦ Φ.limitLoopAtBot t :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.2.1

/-- The limit loop at `+∞` is `C¹` in the time. -/
theorem contDiff_limitLoopAtTop : ContDiff ℝ 1 fun t : ℝ ↦ Φ.limitLoopAtTop t :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.2.1

/-- The limit loop at `-∞` is infinitesimally symplectic for `Im ⟪·, ·⟫`. -/
theorem im_inner_limitLoopAtBot_add_eq_zero (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.limitLoopAtBot θ v) w).im + (inner ℂ v (Φ.limitLoopAtBot θ w)).im = 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.2.2.1
    θ v w

/-- The limit loop at `+∞` is infinitesimally symplectic for `Im ⟪·, ·⟫`. -/
theorem im_inner_limitLoopAtTop_add_eq_zero (θ : AddCircle (1 : ℝ)) (v w : F) :
    (inner ℂ (Φ.limitLoopAtTop θ v) w).im + (inner ℂ v (Φ.limitLoopAtTop θ w)).im = 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.2.2.1
    θ v w

/-- **The return map of the limit loop at `-∞`** is conjugate, by the limit frame at time `0`, to
the derivative at `γ 0` of the time-one map of the Hamiltonian flow of the vertex of that end,
`γ` being the orbit of the end. -/
theorem limitFrameAtBot_zero_dysonSeriesLeft_limitLoopAtBot (v : F) :
    Φ.limitFrameAtBot 0 (dysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtBot t) 1 v) =
      mfderiv I I (timeDependentFlowOf
        (fun u ↦ ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.castSucc).1 u)) 0 1)
        ((x.orbit i.castSucc).2.val 0) (Φ.limitFrameAtBot 0 v) :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.2.2.2.1
    v

/-- **The return map of the limit loop at `+∞`** is conjugate, by the limit frame at time `0`, to
the derivative at `γ 0` of the time-one map of the Hamiltonian flow of the vertex of that end,
`γ` being the orbit of the end. -/
theorem limitFrameAtTop_zero_dysonSeriesLeft_limitLoopAtTop (v : F) :
    Φ.limitFrameAtTop 0 (dysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtTop t) 1 v) =
      mfderiv I I (timeDependentFlowOf
        (fun u ↦ ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.succ).1 u)) 0 1)
        ((x.orbit i.succ).2.val 0) (Φ.limitFrameAtTop 0 v) :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.2.2.2.1
    v

/-- **The return map of the limit loop at `-∞` has no eigenvalue `1`**, since the orbit of that
end is nondegenerate. -/
theorem isNondegenerateDysonSeriesLeft_limitLoopAtBot :
    IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtBot t) 1 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.2.2.2.2

/-- **The return map of the limit loop at `+∞` has no eigenvalue `1`**, since the orbit of that
end is nondegenerate. -/
theorem isNondegenerateDysonSeriesLeft_limitLoopAtTop :
    IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtTop t) 1 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.2.2.2.2

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong

/-!
# The Conley–Zehnder index of the limit loops of a frame along a cylinder

Let `Φ` be a frame along a cylinder of a thickened Floer trajectory, `ψ` its limit at one end, a
loop of unitary frames along the periodic orbit `γ` of that end, and `T` the limit loop of that
end (`CylinderFrame.limitLoopAtBot`, `CylinderFrame.limitLoopAtTop`). This file shows that the
Conley–Zehnder index, for `Im ⟪·, ·⟫`, of the propagator `t ↦ dysonSeriesLeft T t` on `[0, 1]` is
the index of the orbit `γ` read in the frame `ψ`,
`SymplecticGeometry.Floer.LoopCappedOrbit.frameConleyZehnderIndex`.

Writing `ψ t = Φ_γ(t) ∘ Ψ t` with the linearized flow `Φ_γ` of the orbit, the limit loop is the
trivialized coefficient of `Ψ` (`CylinderFrame.coe_limitLoopAtTop`), and the path
`ψ(t)⁻¹ ∘ Φ_γ(t) ∘ ψ(0)`, whose index `frameConleyZehnderIndex` is, is the propagator of that
coefficient: this is Tau Ceti's
`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft`, which
gives the step for any loop of unitary frames along any periodic solution
(`LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame`).

The path is taken as any path of linear symplectic maps that agrees with the propagator on
`[0, 1]`, as in the hypotheses of Tau Ceti's
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`, whose index formula
these theorems read in terms of the orbits.

## Main results

* `LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame`: for a
  loop `ψ` of unitary frames along a one-periodic Hamiltonian orbit, the index of the propagator
  of the trivialized coefficient of `ψ` relative to the linearized flow is the index of the orbit
  read in `ψ`.
* `CylinderFrame.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtBot`,
  `CylinderFrame.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtTop`: the index of the
  propagator of the limit loop at an end is the index of the orbit of that end read in the limit
  frame.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the Conley–Zehnder index of
  a nondegenerate periodic orbit in a unitary trivialization).
-/

public section

open TauCeti
open scoped Manifold

namespace SymplecticGeometry

namespace Floer

namespace LoopCappedOrbit

variable {E HM M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [I.Boundaryless] [T2Space M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

/-- **The index of the trivialized loop of a unitary frame along an orbit.** Let `x` be a
one-periodic solution of the Hamiltonian vector fields `X_{H_t} = ω.hamiltonianVectorField (-H_t)`
of a symplectic form, and `ψ` a loop of unitary frames along `x`, written relative to the linearized
flow `Φ_x(t)` of `x` as `ψ t = Φ_x(t) ∘ Ψ t`. Then the Conley–Zehnder index, for `Im ⟪·, ·⟫`, of
any path of linear symplectic maps that agrees on `[0, 1]` with the propagator of the trivialized
coefficient `-Ψ_t⁻¹ Ψ'_t` is the index of `x` read in the frame `ψ`. -/
theorem conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
    (hω : ω.IsSymplectic) (hH : ∀ t, ContMDiff I 𝓘(ℝ) 2 (H t))
    (x : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-H t)) 1)
    {J : SmoothAlmostComplexStructure I M} {ψ : ℝ → F →L[ℝ] E}
    (hψ : IsUnitaryLoopFrame ω J x.val ψ)
    (hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (-H p.1) p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I x.val u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ω.hamiltonianVectorField (-H u) (x.val u))))
    {A B : F →L[ℝ] F} (P : Path A B)
    (hP : ∀ t u v, imInnerSymplecticForm F (P t u) (P t v) = imInnerSymplecticForm F u v)
    (hPΨ : ∀ t : unitInterval, P t = dysonSeriesLeft (trivializedCoeff (fun t ↦
      ((linearizedFlowAlong hX₁ hγ t).symm.toContinuousLinearMap ∘L ψ t : F →L[ℝ] E)) 0) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex P hP =
      frameConleyZehnderIndex hX hω hH (imInnerSymplecticForm F) x
        ((hψ.isSymplecticFrame.comp continuous_subtypeVal).congr fun _ ↦
          periodicSolutionLoop_coe _ _) := by
  set Ψ : ℝ → F →L[ℝ] E :=
    fun t ↦ (linearizedFlowAlong hX₁ hγ t).symm.toContinuousLinearMap ∘L ψ t
  have hΨv (t : ℝ) (v : F) : linearizedFlowAlong hX₁ hγ t (Ψ t v) = ψ t v :=
    (linearizedFlowAlong hX₁ hγ t).apply_symm_apply (ψ t v)
  refine Eq.trans ?_ (frameConleyZehnderIndex_def ..).symm
  refine (SmoothTwoForm.frameConleyZehnderIndex_eq_conleyZehnderIndex_of_eq_dysonSeriesLeft _
    (Ψ := Ψ) _ _ (fun v ↦ ?_)
    (contDiff_linearizedFlowAlong_symm_comp hX₁ hγ (m := 1) (n := 2) le_rfl
      (hX.of_le (by simp)) fun v ↦ (hψ.contMDiff v).of_le (by simp))
    (fun t ↦ ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ.isInvertible t))
    (fun t v ↦ ?_) P hP fun t ↦ by rw [hPΨ, Pi.zero_def]).symm
  · simp only [Set.Icc.coe_zero, linearizedFlowAlong_zero]
  · refine ((hψ.isInvertible t).toContinuousLinearEquiv_apply v).trans ((hΨv t v).symm.trans ?_)
    -- The two linearized flows are along `x` and along the loop of `x`, which agree pointwise.
    exact (linearizedFlowAlong_apply hX₁ hγ t (Ψ t v)).trans
      ((congrArg (fun y : M ↦ (mfderiv I I (timeDependentFlowOf
        (fun u ↦ ω.hamiltonianVectorField (-H u)) 0 t) y (Ψ t v) : E))
        (periodicSolutionLoop_coe _ 0).symm).trans (linearizedFlowAlong_apply
          (hX.of_le ENat.LEInfty.out) (hasMFDerivAt_periodicSolutionLoop_coe _) t _).symm)

end LoopCappedOrbit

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

variable (Φ : x.CylinderFrame i F)

namespace CylinderFrame

/-- **The index of the limit loop at `-∞`.** The Conley–Zehnder index, for `Im ⟪·, ·⟫`, of any
path of linear symplectic maps that agrees on `[0, 1]` with the propagator `dysonSeriesLeft T` of
the limit loop `T = Φ.limitLoopAtBot` is the Conley–Zehnder index of the orbit of the end `-∞`
read in the limit frame `Φ.limitFrameAtBot`. -/
theorem conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtBot {A B : F →L[ℝ] F}
    (P : Path A B)
    (hP : ∀ t u v, imInnerSymplecticForm F (P t u) (P t v) = imInnerSymplecticForm F u v)
    (hPT : ∀ t : unitInterval, P t = dysonSeriesLeft (fun r : ℝ ↦ Φ.limitLoopAtBot r) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex P hP =
      LoopCappedOrbit.frameConleyZehnderIndex (σ.contMDiff_hamiltonianVectorField_neg_vertexH _)
        hω (σ.contMDiff_vertexH _) (imInnerSymplecticForm F) (x.orbit i.castSucc).2
        ((Φ.isUnitaryLoopFrame_limitFrameAtBot.isSymplecticFrame.comp continuous_subtypeVal).congr
          fun _ ↦ periodicSolutionLoop_coe _ _) := by
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.castSucc).1 p.1) p.2⟩ :
        TangentBundle I M)) :=
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH _).of_le (by simp)
  have hγ := (mem_periodicSolutions.1 (x.orbit i.castSucc).2.property).1
  exact LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame _ hω _
    _ Φ.isUnitaryLoopFrame_limitFrameAtBot hX₁ hγ P hP fun t ↦ by
      rw [hPT, Φ.coe_limitLoopAtBot hX₁ hγ]

/-- **The index of the limit loop at `+∞`.** The Conley–Zehnder index, for `Im ⟪·, ·⟫`, of any
path of linear symplectic maps that agrees on `[0, 1]` with the propagator `dysonSeriesLeft T` of
the limit loop `T = Φ.limitLoopAtTop` is the Conley–Zehnder index of the orbit of the end `+∞`
read in the limit frame `Φ.limitFrameAtTop`. -/
theorem conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtTop {A B : F →L[ℝ] F}
    (P : Path A B)
    (hP : ∀ t u v, imInnerSymplecticForm F (P t u) (P t v) = imInnerSymplecticForm F u v)
    (hPT : ∀ t : unitInterval, P t = dysonSeriesLeft (fun r : ℝ ↦ Φ.limitLoopAtTop r) t) :
    (imInnerSymplecticForm F).conleyZehnderIndex P hP =
      LoopCappedOrbit.frameConleyZehnderIndex (σ.contMDiff_hamiltonianVectorField_neg_vertexH _)
        hω (σ.contMDiff_vertexH _) (imInnerSymplecticForm F) (x.orbit i.succ).2
        ((Φ.isUnitaryLoopFrame_limitFrameAtTop.isSymplecticFrame.comp continuous_subtypeVal).congr
          fun _ ↦ periodicSolutionLoop_coe _ _) := by
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1 (fun p : ℝ × M ↦
      (⟨p.2, ω.hamiltonianVectorField (-σ.vertexH (x.orbit i.succ).1 p.1) p.2⟩ :
        TangentBundle I M)) :=
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH _).of_le (by simp)
  have hγ := (mem_periodicSolutions.1 (x.orbit i.succ).2.property).1
  exact LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame _ hω _
    _ Φ.isUnitaryLoopFrame_limitFrameAtTop hX₁ hγ P hP fun t ↦ by
      rw [hPT, Φ.coe_limitLoopAtTop hX₁ hγ]

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

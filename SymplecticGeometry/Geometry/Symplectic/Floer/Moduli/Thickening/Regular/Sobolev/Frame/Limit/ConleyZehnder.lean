/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.LoopCappedOrbit
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop

/-!
# The Conley–Zehnder index of the limit loops of a frame along a cylinder

Let `Φ` be a frame along a cylinder of a thickened Floer trajectory, `ψ` its limit at one end, a
loop of unitary frames along the periodic orbit `γ` of that end, and `T` the limit loop of that
end (`CylinderFrame.limitLoopAtBot`, `CylinderFrame.limitLoopAtTop`). This file shows that the
Conley–Zehnder index, for `Im ⟪·, ·⟫`, of the propagator `t ↦ dysonSeriesLeft T t` on `[0, 1]` is
the index of the orbit `γ` read in the frame `ψ`,
`SymplecticGeometry.Floer.LoopCappedOrbit.frameConleyZehnderIndex`.

Writing `ψ t = Φ_γ(t) ∘ Ψ t` with the linearized flow `Φ_γ` of the orbit, the limit loop is the
trivialized coefficient of `Ψ` (`CylinderFrame.coe_limitLoopAtBot`,
`CylinderFrame.coe_limitLoopAtTop`). For any loop of unitary frames along a periodic solution, the
index of the propagator of that coefficient is the index of the solution read in the loop
(`LoopCappedOrbit.conleyZehnderIndex_eq_frameConleyZehnderIndex_of_isUnitaryLoopFrame`), so the
two theorems here apply that result to the limit frames.

The path is taken as any path of linear symplectic maps that agrees with the propagator on
`[0, 1]`, as in the hypotheses of Tau Ceti's
`TauCeti.Floer.index_jetOperator_comp_subtypeL_eq_conleyZehnderIndex_sub`, whose index formula
these theorems read in terms of the orbits.

## Main results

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

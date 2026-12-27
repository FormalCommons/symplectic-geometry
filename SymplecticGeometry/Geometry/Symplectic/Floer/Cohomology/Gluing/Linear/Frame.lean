/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.ConleyZehnder
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.CylinderGrading
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Homotopy
import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity

/-!
# The Conley–Zehnder indices of the limit loops of a cylinder frame and the gradings

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory,
`ā` a capped solution whose periodic solution is the orbit of the end `-∞` of the cylinder, and
`b̄` the capped solution of the orbit of the end `+∞` whose capping is that of `ā` followed by the
class `x.cylinderClass i` of the cylinder. This file shows that the Conley–Zehnder index, for
`Im ⟪·, ·⟫`, of the propagator `dysonSeriesLeft` of the limit loop `Φ.limitLoopAtTop` at `+∞`,
minus that of the limit loop `Φ.limitLoopAtBot` at `-∞`, is `gr ā - gr b̄`.

In the notation of the capped orbits `ā + β` of the Floer theory, `b̄` is `ā + βᵢ` with `βᵢ` the
class of the cylinder alone. With the grading `gr = n - μ`, `μ` Tau Ceti's Conley–Zehnder index
and `dim M = 2 n`, the formula says that the indices of the limit loops differ as the indices
`μ` of the capped orbits at the two ends.

## Main results

* `ThickenedTrajectory.CylinderFrame.conleyZehnderIndex_limitLoop_sub`: the index of the limit
  loop at `+∞` minus that at `-∞` is `gr ā - gr b̄`.

## Proof

The cylinder, closed up by its orbits, is the homotopy `x.cylinderHomotopy i` in the class
`x.cylinderClass i` (`PreTrajectory.mk_cylinderHomotopy`), and `Φ` gives a symplectic frame
`Φ.homotopyFrame e` along it that is periodic in `t` and equals the limit frames at the two ends
(`Sobolev/Frame/Homotopy.lean`). So the gradings of `ā` and `b̄` differ by the rounded
Conley–Zehnder indices of the two orbits read in the limit frames
(`LoopCappedOrbit.grading_sub_grading_of_homotopy`). These are the indices of the propagators of
the limit loops (`CylinderFrame.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtBot`
and its version at `+∞`), which are integers: each propagator starts at the identity and its
endpoint has no eigenvalue one, since the limit loops are nondegenerate
(`CylinderFrame.isNondegenerateDysonSeriesLeft_limitLoopAtTop`), so Tau Ceti's
`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one` applies and the rounding changes
nothing.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.2 (the grading of capped orbits)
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

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- A capped solution of a vertex Hamiltonian whose solution, with its vertex, is `o` is the pair of
`o` and a capping of the loop of `o.2`. -/
private theorem exists_eq_mk_of_sigmaSolution_eq
    {o : Σ v : Fin (n + 1), periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH v t)) 1}
    {a : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c} (ha : sigmaSolution σ a = o) :
    ∃ (hc : ZerothHomotopy.mk (periodicSolutionLoop o.2) = c)
      (β₀ : CylinderClass (R.point c) (periodicSolutionLoop o.2)),
      a = ⟨o.1, ⟨⟨o.2, hc⟩, β₀⟩⟩ := by
  obtain ⟨v, ⟨⟨s, hs⟩, β₀⟩⟩ := a
  rw [sigmaSolution_mk] at ha
  subst ha
  exact ⟨hs, β₀, rfl⟩

/-- A path of linear symplectic maps of `F` that agrees on `[0, 1]` with the propagator of a
nondegenerate loop `S` has an integer Conley–Zehnder index: it starts at the identity and its
endpoint has no eigenvalue one. -/
private theorem exists_int_conleyZehnderIndex_eq {S : ℝ → F →L[ℝ] F} {A B : F →L[ℝ] F}
    (P : Path A B)
    (hP : ∀ t u v, imInnerSymplecticForm F (P t u) (P t v) = imInnerSymplecticForm F u v)
    (hPS : ∀ t : unitInterval, P t = dysonSeriesLeft S t)
    (hS : IsNondegenerateDysonSeriesLeft S 1) :
    ∃ k : ℤ, (imInnerSymplecticForm F).conleyZehnderIndex P hP = k := by
  obtain rfl : A = 1 := by rw [← P.source, hPS, Set.Icc.coe_zero, dysonSeriesLeft_zero]
  obtain rfl : B = dysonSeriesLeft S 1 := by rw [← P.target, hPS, Set.Icc.coe_one]
  obtain ⟨k, hk, -⟩ := (imInnerSymplecticForm F).exists_int_conleyZehnderIndex_eq_of_one P hP
    hS.eigenspace_one_eq_bot
  exact ⟨k, hk⟩

namespace CylinderFrame

variable (Φ : x.CylinderFrame i F)

/-- **The Conley–Zehnder indices of the limit loops and the gradings.** Let `Φ` be a frame along
the cylinder `i` of a thickened Floer trajectory, `ā` a capped solution whose solution, with its
vertex, is the orbit `x.orbit i.castSucc` of the end `-∞`, and `b̄` one whose solution is the orbit
`x.orbit i.succ` of the end `+∞` and whose capping is that of `ā` followed by the class
`x.cylinderClass i` of the cylinder. Let `P₀`, `P₁` be paths of linear symplectic maps that agree
on `[0, 1]` with the propagators `dysonSeriesLeft` of the limit loops `Φ.limitLoopAtBot` and
`Φ.limitLoopAtTop`. Then the Conley–Zehnder index, for `Im ⟪·, ·⟫`, of `P₁` minus that of `P₀` is
the grading of `ā` minus that of `b̄`. -/
theorem conleyZehnderIndex_limitLoop_sub {A₀ B₀ A₁ B₁ : F →L[ℝ] F} (P₀ : Path A₀ B₀)
    (hP₀ : ∀ t u v, imInnerSymplecticForm F (P₀ t u) (P₀ t v) = imInnerSymplecticForm F u v)
    (hPT₀ : ∀ t : unitInterval, P₀ t = dysonSeriesLeft (fun r : ℝ ↦ Φ.limitLoopAtBot r) t)
    (P₁ : Path A₁ B₁)
    (hP₁ : ∀ t u v, imInnerSymplecticForm F (P₁ t u) (P₁ t v) = imInnerSymplecticForm F u v)
    (hPT₁ : ∀ t : unitInterval, P₁ t = dysonSeriesLeft (fun r : ℝ ↦ Φ.limitLoopAtTop r) t)
    {a b : Σ v : Fin (n + 1), LoopCappedOrbit R (σ.vertexH v) c}
    (ha : sigmaSolution σ a = x.orbit i.castSucc) (hb : sigmaSolution σ b = x.orbit i.succ)
    (hab : b.2.snd = a.2.snd.trans ((x.cylinderClass i).cast
      (x.loop_eq_periodicSolutionLoop ha) (x.loop_eq_periodicSolutionLoop hb))) :
    (imInnerSymplecticForm F).conleyZehnderIndex P₁ hP₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex P₀ hP₀ =
      ((LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH a.1) hω
          (σ.contMDiff_vertexH a.1) a.2 -
        LoopCappedOrbit.grading (σ.contMDiff_hamiltonianVectorField_neg_vertexH b.1) hω
          (σ.contMDiff_vertexH b.1) b.2 : ℤ) : ℝ) := by
  obtain ⟨hc₀, β₀, rfl⟩ := exists_eq_mk_of_sigmaSolution_eq ha
  obtain ⟨hc₁, β₁, rfl⟩ := exists_eq_mk_of_sigmaSolution_eq hb
  have hab' : β₁ =
      β₀.trans ((x.cylinderClass i).cast (x.loop_def i.castSucc) (x.loop_def i.succ)) := hab
  subst hab'
  have := Φ.finiteDimensional_complex
  set e := stdOrthonormalBasis ℂ F
  set w := (x.cylinderHomotopy i).cast (x.loop_def i.castSucc) (x.loop_def i.succ)
  have hχ : SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
      (fun z : unitInterval × unitInterval ↦ w (z.1, ((z.2 : ℝ) : AddCircle (1 : ℝ))))
      (Φ.homotopyFrame e) :=
    (Φ.isSymplecticFrame_homotopyFrame e).congr fun z ↦ ContinuousMap.Homotopy.cast_apply _ _ _ _
  have key := LoopCappedOrbit.grading_sub_grading_of_homotopy
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) hω (σ.contMDiff_vertexH _)
    (σ.contMDiff_hamiltonianVectorField_neg_vertexH _) (σ.contMDiff_vertexH _)
    ⟨_, hc₀⟩ ⟨_, hc₁⟩ β₀ w hχ (Φ.homotopyFrame_one_right e)
  rw [CylinderClass.mk_cast, PreTrajectory.mk_cylinderHomotopy] at key
  have h₀ := Φ.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtBot P₀ hP₀ hPT₀
  have h₁ := Φ.conleyZehnderIndex_eq_frameConleyZehnderIndex_limitFrameAtTop P₁ hP₁ hPT₁
  obtain ⟨k₀, hk₀⟩ := exists_int_conleyZehnderIndex_eq P₀ hP₀ hPT₀
    Φ.isNondegenerateDysonSeriesLeft_limitLoopAtBot
  obtain ⟨k₁, hk₁⟩ := exists_int_conleyZehnderIndex_eq P₁ hP₁ hPT₁
    Φ.isNondegenerateDysonSeriesLeft_limitLoopAtTop
  rw [hk₀] at h₀
  rw [hk₁] at h₁
  -- The frame indices do not depend on how the frame is written.
  have E : ∀ (j : Fin (n + 1))
      (γ : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH j t)) 1)
      {χ χ' : ∀ t : unitInterval, F ≃L[ℝ] TangentSpace I (periodicSolutionLoop γ (t : ℝ))}
      (hχ : SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
        (fun t : unitInterval ↦ periodicSolutionLoop γ (t : ℝ)) χ)
      (hχ' : SmoothTwoForm.IsSymplecticFrame ω (imInnerSymplecticForm F)
        (fun t : unitInterval ↦ periodicSolutionLoop γ (t : ℝ)) χ'),
      (∀ t v, χ t v = χ' t v) →
      LoopCappedOrbit.frameConleyZehnderIndex (σ.contMDiff_hamiltonianVectorField_neg_vertexH j)
          hω (σ.contMDiff_vertexH j) (imInnerSymplecticForm F) γ hχ =
        LoopCappedOrbit.frameConleyZehnderIndex (σ.contMDiff_hamiltonianVectorField_neg_vertexH j)
          hω (σ.contMDiff_vertexH j) (imInnerSymplecticForm F) γ hχ' := by
    intro j γ χ χ' hχ hχ' hχχ'
    obtain rfl : χ = χ' := funext fun t ↦ ContinuousLinearEquiv.ext (funext (hχχ' t))
    rfl
  rw [E _ _ _ ((Φ.isUnitaryLoopFrame_limitFrameAtTop.isSymplecticFrame.comp
      continuous_subtypeVal).congr fun _ ↦ periodicSolutionLoop_coe _ _) fun t v ↦
      (Φ.homotopyFrame_one_left e t v).trans
        ((Φ.isUnitaryLoopFrame_limitFrameAtTop.isInvertible t).toContinuousLinearEquiv_apply
          v).symm,
    E _ _ _ ((Φ.isUnitaryLoopFrame_limitFrameAtBot.isSymplecticFrame.comp
      continuous_subtypeVal).congr fun _ ↦ periodicSolutionLoop_coe _ _) fun t v ↦
      (Φ.homotopyFrame_zero_left e t v).trans
        ((Φ.isUnitaryLoopFrame_limitFrameAtBot.isInvertible t).toContinuousLinearEquiv_apply
          v).symm,
    ← h₀, ← h₁, round_intCast, round_intCast] at key
  rw [hk₀, hk₁]
  exact_mod_cast key.symm

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

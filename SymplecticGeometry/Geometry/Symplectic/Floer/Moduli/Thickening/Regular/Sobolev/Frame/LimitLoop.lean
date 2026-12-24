/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Basic
public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Symplectic.FrameTrivialization
import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow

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

The general statement is `IsUnitaryLoopFrame.exists_loop_eq_trivializedCoeff`, for a loop of
unitary frames along a nondegenerate one-periodic orbit of a periodic family of Hamiltonian vector
fields of a symplectic form. Its proof follows the proof of Tau Ceti's
`TauCeti.Floer.exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`:
`Ψ` is `C²` (`TauCeti.contDiff_linearizedFlowAlong_symm_comp`), carries `Im ⟪·, ·⟫` to `ω` at
`γ 0` since the linearized Hamiltonian flow preserves `ω` (Tau Ceti's
`TauCeti.SmoothTwoForm.eval₂_linearizedFlowAlong`), and satisfies `P ∘ Ψ (t + 1) = Ψ t` for the
derivative `P` of the return map (`TauCeti.linearizedFlowAlong_add_period_apply`), so that Tau
Ceti's `TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp` applies. The return map of
`T` is then computed by Tau Ceti's `TauCeti.dysonSeriesLeft_trivializedCoeff_apply`.

## Main definitions

* `CylinderFrame.limitLoopAtBot`, `CylinderFrame.limitLoopAtTop`: the limit loops of a frame at
  the two ends, loops on `AddCircle 1` of real-linear maps of `F`.

## Main results

* `IsUnitaryLoopFrame.exists_loop_eq_trivializedCoeff`: the trivialized coefficient of a loop of
  unitary frames along a nondegenerate periodic orbit, relative to the linearized flow, is a `C¹`
  loop on the circle, infinitesimally symplectic for `Im ⟪·, ·⟫`, whose return map is conjugate by
  the frame at time `0` to the derivative of the return map of the orbit.
* `CylinderFrame.coe_limitLoopAtBot`, `CylinderFrame.contDiff_limitLoopAtBot`,
  `CylinderFrame.im_inner_limitLoopAtBot_add_eq_zero`,
  `CylinderFrame.limitFrameAtBot_zero_dysonSeriesLeft_limitLoopAtBot` and
  `CylinderFrame.det_one_sub_dysonSeriesLeft_limitLoopAtBot_ne_zero`, and their versions at
  `+∞`: the limit loop is the trivialized coefficient, it is `C¹` and infinitesimally symplectic,
  its return map is conjugate to the derivative of the return map of the orbit, and so has no
  eigenvalue `1`. These are the hypotheses of Tau Ceti's
  `TauCeti.Floer.isInvertible_jetOperator_stationaryJetCoeff_comp_subtypeL`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator at a
  nondegenerate periodic orbit in a unitary trivialization).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
-/

public noncomputable section

open TauCeti Filter Function
open scoped Manifold

namespace SymplecticGeometry

namespace IsUnitaryLoopFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {X : ℝ → (x : M) → TangentSpace I x} {γ : ℝ → M} {ψ : ℝ → F →L[ℝ] E}

/-- **The trivialized loop of a loop of unitary frames along a nondegenerate orbit.** Let `ω` be
a symplectic form, `X_t` a one-periodic family of Hamiltonian vector fields of `ω`, smooth jointly
in the time and the point, of Hamiltonians `G_t` that are `C²`, and `γ` a one-periodic solution of
`X` whose starting point is a nondegenerate fixed point of the time-one map `φ_{0,1}`. Let `ψ` be
a loop of unitary frames along `γ`, written relative to the linearized flow
`Φ_γ(t) = dφ_{0,t}(γ 0)` as `ψ t = Φ_γ(t) ∘ Ψ t`. Then the trivialized coefficient
`T_t = -Ψ_t⁻¹ Ψ'_t` is a loop on the circle, `C¹` in `t`, infinitesimally symplectic for
`Im ⟪·, ·⟫`, whose return map, the Dyson series of `T` at time `1`, is conjugate by `ψ 0` to the
derivative `dφ_{0,1}(γ 0)` of the return map, and so has no eigenvalue `1`. -/
theorem exists_loop_eq_trivializedCoeff (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (hω : ω.IsSymplectic) {G : ℝ → M → ℝ} (hXG : ∀ t, ω.IsHamiltonianVectorField (G t) (X t))
    (hG : ∀ t, ContMDiff I 𝓘(ℝ) 2 (G t)) (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent (⊤ : ℕ∞)
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hnd : IsNondegenerateFixedPt I (timeDependentFlowOf X 0 1) (γ 0)) :
    ∃ T : C(AddCircle (1 : ℝ), F →L[ℝ] F),
      (fun t : ℝ ↦ T t) = trivializedCoeff (fun t ↦
        ((linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap ∘L ψ t : F →L[ℝ] E)) 0 ∧
      ContDiff ℝ 1 (fun t : ℝ ↦ T t) ∧
      (∀ θ v w, (inner ℂ (T θ v) w).im + (inner ℂ v (T θ w)).im = 0) ∧
      (∀ v, ψ 0 (dysonSeriesLeft (fun t : ℝ ↦ T t) 1 v) =
        mfderiv I I (timeDependentFlowOf X 0 1) (γ 0) (ψ 0 v)) ∧
      LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ T t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have : FiniteDimensional ℝ F :=
    (hψ.isInvertible 0).toContinuousLinearEquiv.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set Ψ : ℝ → F →L[ℝ] E :=
    fun t ↦ (linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap ∘L ψ t
  have hΨv (t : ℝ) (v : F) : linearizedFlowAlong hX hγ t (Ψ t v) = ψ t v :=
    (linearizedFlowAlong hX hγ t).apply_symm_apply (ψ t v)
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_linearizedFlowAlong_symm_comp hX hγ (m := 2) (n := ⊤)
    le_top hXs fun v ↦ (hψ.contMDiff v).of_le (by simp)
  have hΨi (t : ℝ) : (Ψ t).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ.isInvertible t)
  -- The derivative `P` of the return map, read on the model fibre `E = T_(γ 0) M`.
  let P : E →L[ℝ] E := mfderiv I I (timeDependentFlowOf X 0 1) (γ 0)
  -- `dφ_{0, t + 1}(γ 0) = dφ_{0, t}(γ 0) ∘ P` along the periodic orbit, and `ψ` is periodic.
  have hγ1 : γ 1 = γ 0 :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX hγ 0 1).symm.trans hnd.isFixedPt
  have hΨP (t : ℝ) : P ∘L Ψ (t + 1) = Ψ t := by
    ext v
    refine (linearizedFlowAlong hX hγ t).injective ?_
    exact (linearizedFlowAlong_add_period_apply hX hγ hper hγ1 t (Ψ (t + 1) v)).symm.trans
      ((hΨv (t + 1) v).trans
        ((congrArg (fun f : F →L[ℝ] E ↦ f v) (hψ.apply_add_one t)).trans (hΨv t v).symm))
  -- `Ψ` carries `Im ⟪·, ·⟫` to `ω` at `γ 0`, since the Hamiltonian flow preserves `ω`.
  let σ : SymplecticForm E := hω.isNondegenerate.symplecticFormAt (γ 0)
  have hσ (a b : E) : σ a b = SmoothBundleForm.eval₂ ω (γ 0) a b :=
    hω.isNondegenerate.symplecticFormAt_apply (γ 0) a b
  have hΨσ (t : ℝ) (v w : F) : σ (Ψ t v) (Ψ t w) = (inner ℂ v w).im := by
    have h := SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed hXG hG (hXs.of_le (by simp))
      hγ t (Ψ t v) (Ψ t w)
    rw [hΨv, hΨv] at h
    rw [hσ, ← h,
      ← imInnerSymplecticForm_apply, ← hψ.isSymplecticFrame.apply_apply t v w]
    exact congrArg₂ (SmoothBundleForm.eval₂ ω (γ t))
      ((hψ.isInvertible t).toContinuousLinearEquiv_apply v).symm
      ((hψ.isInvertible t).toContinuousLinearEquiv_apply w).symm
  -- The return map of the zero equation is the identity, so the condition on the return map is
  -- `det (1 - P) ≠ 0`, the nondegeneracy of the orbit.
  have hdet : LinearMap.det ((1 - P ∘L dysonSeriesLeft (fun _ : ℝ ↦ (0 : E →L[ℝ] E)) 1 :
      E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ 0 := by
    rw [dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.coe_id]
    have h := hnd.fixedPointDet_ne_zero
    rw [fixedPointDet_def] at h
    -- `h` is about `mfderiv … (γ 0)` with codomain `TangentSpace I (φ (γ 0))`, while `P` has
    -- codomain `E`; the two linear maps agree because `TangentSpace I y` is `E` by definition.
    exact h
  obtain ⟨T, hT, hT₁, hTω, hTdet⟩ := σ.exists_loop_eq_trivializedCoeff_of_comp hΨ hΨP hΨi hΨσ
    contDiff_const (S := fun _ ↦ 0)
    (fun _ ↦ by rw [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp])
    (fun _ _ _ ↦ by simp) hdet
  refine ⟨T, hT, hT₁, hTω, fun v ↦ ?_, hTdet⟩
  -- The return map of `T` is `Ψ_1⁻¹ ∘ Ψ_0`, and `ψ 0 = ψ 1 = Φ_γ(1) ∘ Ψ 1`, `Ψ 0 = ψ 0`.
  have hΨ0 : Ψ 0 v = ψ 0 v := (linearizedFlowAlong_zero hX hγ (Ψ 0 v)).symm.trans (hΨv 0 v)
  rw [hT, dysonSeriesLeft_trivializedCoeff_apply (hΨ.of_le (by norm_num)) hΨi continuous_const,
    dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]
  have h1 : ψ 0 ((Ψ 1).inverse (Ψ 0 v)) = ψ 1 ((Ψ 1).inverse (Ψ 0 v)) := by
    rw [← hψ.apply_add_one, zero_add]
  have h2 := hΨv 1 ((Ψ 1).inverse (Ψ 0 v))
  rw [(hΨi 1).self_apply_inverse] at h2
  rw [hΨ0] at h1 h2 ⊢
  exact h1.trans (h2.symm.trans (linearizedFlowAlong_apply hX hγ 1 (ψ 0 v)))

end IsUnitaryLoopFrame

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
      LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ T t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have hXs := σ.contMDiff_hamiltonianVectorField_neg_vertexH (x.orbit k).1
  have hγ := (mem_periodicSolutions.1 (x.orbit k).2.property).1
  have hnd := σ.nondegenerate (x.orbit k).1
  simp only [← JHSimplex.vertexH_def] at hnd
  obtain ⟨T, hT, hrest⟩ := hψ.exists_loop_eq_trivializedCoeff hω
    (X := fun u ↦ ω.hamiltonianVectorField (-σ.vertexH (x.orbit k).1 u))
    (fun t ↦ σ.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField _)
    (fun t ↦ (σ.contMDiff_vertexH _ t).neg)
    (fun t ↦ by simp only [σ.periodic, JHSimplex.vertexH_def])
    (hXs.of_le (by simp)) hXs hγ (hnd _ (x.orbit k).2.property)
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
theorem det_one_sub_dysonSeriesLeft_limitLoopAtBot_ne_zero :
    LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtBot t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtBot).choose_spec.2.2.2.2

/-- **The return map of the limit loop at `+∞` has no eigenvalue `1`**, since the orbit of that
end is nondegenerate. -/
theorem det_one_sub_dysonSeriesLeft_limitLoopAtTop_ne_zero :
    LinearMap.det ((1 - dysonSeriesLeft (fun t : ℝ ↦ Φ.limitLoopAtTop t) 1 : F →L[ℝ] F) :
      F →ₗ[ℝ] F) ≠ 0 :=
  (exists_loop_of_isUnitaryLoopFrame _ Φ.isUnitaryLoopFrame_limitFrameAtTop).choose_spec.2.2.2.2

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

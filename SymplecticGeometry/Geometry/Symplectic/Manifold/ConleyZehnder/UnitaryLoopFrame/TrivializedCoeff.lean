/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import SymplecticGeometry.Geometry.Symplectic.Manifold.ConleyZehnder.UnitaryLoopFrame.Basic
public import TauCeti.Analysis.ODE.FrameTrivialization
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Linearized
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Manifold.Flow.LinearizedFlowAlong
import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization.UnitaryFrame
import TauCeti.Geometry.Symplectic.FrameTrivialization
import TauCeti.Geometry.Symplectic.Hamiltonian.LinearizedFlow

/-!
# The trivialized coefficient of a loop of unitary frames

Let `ψ` be a loop of unitary frames along a one-periodic orbit `γ` of a periodic family of
Hamiltonian vector fields of a symplectic form, whose starting point is a nondegenerate fixed
point of the time-one map. Writing `ψ` relative to the linearized flow `Φ_γ(t) = dφ_{0,t}(γ 0)`
of the orbit, `ψ t = Φ_γ(t) ∘ Ψ t` with `Ψ t = Φ_γ(t)⁻¹ ∘ ψ t : F → T_(γ 0) M`, the trivialized
coefficient `T_t = -Ψ_t⁻¹ Ψ'_t` (`TauCeti.trivializedCoeff Ψ 0`) is the loop of the stationary
operator `∂ₛ + i (∂ₜ - T_t)` in the frame `ψ`. This file shows that it is a `C¹` loop on the
circle, infinitesimally symplectic for `Im ⟪·, ·⟫`, whose return map is conjugate to the
derivative of the return map of the orbit and so has no eigenvalue `1`.

The proof follows the proof of Tau Ceti's
`TauCeti.Floer.exists_loop_isInvertible_jetOperator_stationaryJetCoeff_of_isNondegenerateFixedPt`:
`Ψ` is `C²` (`TauCeti.contDiff_linearizedFlowAlong_symm_comp`), carries `Im ⟪·, ·⟫` to `ω` at
`γ 0` since the linearized Hamiltonian flow preserves `ω` (Tau Ceti's
`TauCeti.SmoothTwoForm.eval₂_linearizedFlowAlong`), and satisfies `P ∘ Ψ (t + 1) = Ψ t` for the
derivative `P` of the return map (`TauCeti.linearizedFlowAlong_add_period_apply`), so that Tau
Ceti's `TauCeti.SymplecticForm.exists_loop_eq_trivializedCoeff_of_comp` applies. The return map of
`T` is then computed by Tau Ceti's `TauCeti.dysonSeriesLeft_trivializedCoeff_apply`.

That `T` is the loop of the stationary operator is Tau Ceti's
`floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff` (in the
namespace `TauCeti.SmoothTwoForm`), applied to the constant maps into `F`: the covariant
linearization at the stationary cylinder over `γ`, applied to `(s, t) ↦ ψ t a`, is
`ψ t (-(i • T_t a))` (`IsUnitaryLoopFrame.floerLinearization_eq_trivializedCoeff`).

## Main results

* `SymplecticGeometry.IsUnitaryLoopFrame.exists_loop_eq_trivializedCoeff`: the trivialized
  coefficient of a loop of unitary frames along a nondegenerate periodic orbit, relative to the
  linearized flow, is a `C¹` loop on the circle, infinitesimally symplectic for `Im ⟪·, ·⟫`, whose
  return map is conjugate by the frame at time `0` to the derivative of the return map of the
  orbit, and so has no eigenvalue `1` (`SymplecticGeometry.IsNondegenerateDysonSeriesLeft`).
* `SymplecticGeometry.IsUnitaryLoopFrame.floerLinearization_eq_trivializedCoeff`: the covariant
  linearization at the stationary cylinder over the orbit, applied to the frame on a fixed vector
  `a`, is the frame applied to `-(i • T_t a)`, the term of order zero of `∂ₛ + i (∂ₜ - T_t)`.

The citation of Lecture 2 of Salamon's lectures [Salamon1999] was not checked: no copy of the
lectures that is legally free to read was found, so this file was not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator at a
  nondegenerate periodic orbit in a unitary trivialization).
-/

public noncomputable section

open TauCeti Function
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
a symplectic form, `X_t` a one-periodic family of Hamiltonian vector fields of `ω`, `C³` jointly
in the time and the point, of Hamiltonians `G_t` that are `C²`, and `γ` a one-periodic solution of
`X` whose starting point is a nondegenerate fixed point of the time-one map `φ_{0,1}`. Let `ψ` be
a loop of unitary frames along `γ`, written relative to the linearized flow
`Φ_γ(t) = dφ_{0,t}(γ 0)` as `ψ t = Φ_γ(t) ∘ Ψ t`. Then the trivialized coefficient
`T_t = -Ψ_t⁻¹ Ψ'_t` is a loop on the circle, `C¹` in `t`, infinitesimally symplectic for
`Im ⟪·, ·⟫`, whose return map, the Dyson series of `T` at time `1`, is conjugate by `ψ 0` to the
derivative `dφ_{0,1}(γ 0)` of the return map, and so has no eigenvalue `1`: `1` minus it is
invertible (`IsNondegenerateDysonSeriesLeft`). -/
theorem exists_loop_eq_trivializedCoeff (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (hω : ω.IsSymplectic) {G : ℝ → M → ℝ} (hXG : ∀ t, ω.IsHamiltonianVectorField (G t) (X t))
    (hG : ∀ t, ContMDiff I 𝓘(ℝ) 2 (G t)) (hper : Periodic X 1)
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 3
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
      IsNondegenerateDysonSeriesLeft (fun t : ℝ ↦ T t) 1 := by
  have : FiniteDimensional ℝ F :=
    (hψ.isInvertible 0).toContinuousLinearEquiv.symm.toLinearEquiv.finiteDimensional
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  set Ψ : ℝ → F →L[ℝ] E :=
    fun t ↦ (linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap ∘L ψ t
  have hΨv (t : ℝ) (v : F) : linearizedFlowAlong hX hγ t (Ψ t v) = ψ t v :=
    (linearizedFlowAlong hX hγ t).apply_symm_apply (ψ t v)
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_linearizedFlowAlong_symm_comp hX hγ (m := 2) (n := 3)
    le_rfl hXs fun v ↦ (hψ.contMDiff v).of_le (by simp)
  have hΨi (t : ℝ) : (Ψ t).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ.isInvertible t)
  -- The derivative `P` of the return map, read on the model fibre `E = T_(γ 0) M`.
  let P : E →L[ℝ] E := mfderiv I I (timeDependentFlowOf X 0 1) (γ 0)
  -- `dφ_{0, t + 1}(γ 0) = dφ_{0, t}(γ 0) ∘ P` along the periodic orbit, and `ψ` is periodic.
  have hγ1 : γ 1 = γ 0 :=
    (timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 1).symm.trans
      hnd.isFixedPt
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
    have h := SmoothTwoForm.eval₂_linearizedFlowAlong hω.isClosed hXG hG (hXs.of_le (by norm_num))
      hγ t (Ψ t v) (Ψ t w)
    rw [hΨv, hΨv] at h
    rw [hσ, ← h, ← imInnerSymplecticForm_apply, hψ.eval₂_apply_apply]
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
  refine ⟨T, hT, hT₁, hTω, fun v ↦ ?_,
    isNondegenerateDysonSeriesLeft_iff_det_ne_zero.2 hTdet⟩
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

/-- **The linearization at the stationary cylinder over an orbit, in a loop of unitary frames.**
Let `γ` be a solution of the Hamiltonian vector fields `X_{G_t}` of `ω`, jointly `C²` in the time
and the point, and `ψ` a loop of unitary frames along `γ` for `J`, written relative to the
linearized flow `Φ_γ(t) = dφ_{0,t}(γ 0)` as `ψ t = Φ_γ(t) ∘ Ψ t`. For a torsion-free connection,
the covariant linearization of the Floer operator for the structure `J`, `Ks = 0` and `Kt = G_t`,
at the stationary cylinder `(s, t) ↦ γ t`, applied to the field `(s, t) ↦ ψ t a`, is
`ψ t (-(i • T_t a))`, for the trivialized coefficient `T_t = -Ψ_t⁻¹ Ψ'_t`: the field `a` is
constant, so only the term of order zero of `∂ₛ + i (∂ₜ - T_t)` is left. -/
theorem floerLinearization_eq_trivializedCoeff (hψ : IsUnitaryLoopFrame ω J γ ψ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (htor : cov.IsTorsionFree)
    {G : ℝ → M → ℝ}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    (hXs : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 2
      (fun p : ℝ × M ↦ (⟨p.2, ω.hamiltonianVectorField (G p.1) p.2⟩ : TangentBundle I M)))
    (hγ : ∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) I γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ω.hamiltonianVectorField (G u) (γ u))))
    (z : ℝ × ℝ) (a : F) :
    ω.floerLinearization cov (fun _ y ↦ J.toEndomorphism y) (fun _ _ ↦ 0) (fun w ↦ G w.2)
        (fun w ↦ γ w.2) (fun w ↦ ψ w.2 a) z =
      ψ z.2 (-(Complex.I • trivializedCoeff (fun t ↦
        ((linearizedFlowAlong (X := fun u ↦ ω.hamiltonianVectorField (G u)) hX hγ
          t).symm.toContinuousLinearMap ∘L ψ t : F →L[ℝ] E)) 0 z.2 a)) := by
  have : FiniteDimensional ℝ F :=
    (hψ.isInvertible 0).toContinuousLinearEquiv.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  set Ψ : ℝ → F →L[ℝ] E :=
    fun t ↦ (linearizedFlowAlong hX hγ t).symm.toContinuousLinearMap ∘L ψ t
  have hΨv (t : ℝ) (v : F) : mfderiv I I
      (timeDependentFlowOf (fun u ↦ ω.hamiltonianVectorField (G u)) 0 t) (γ 0) (Ψ t v) = ψ t v := by
    rw [← linearizedFlowAlong_apply hX hγ t (Ψ t v)]
    exact (linearizedFlowAlong hX hγ t).apply_symm_apply (ψ t v)
  have hγt (t : ℝ) :
      timeDependentFlowOf (fun u ↦ ω.hamiltonianVectorField (G u)) 0 t (γ 0) = γ t :=
    timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt) hγ 0 t
  have hΨ : ContDiff ℝ 1 Ψ := contDiff_linearizedFlowAlong_symm_comp hX hγ (m := 1) (n := 2)
    le_rfl hXs fun v ↦ (hψ.contMDiff v).of_le (by simp)
  have hΨi (t : ℝ) : (Ψ t).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv_comp.2 (hψ.isInvertible t)
  have key :=
    SmoothTwoForm.floerLinearization_mfderiv_timeDependentFlowOf_comp_apply_eq_stationaryJetCoeff
      ω cov htor (fun _ y ↦ J.toEndomorphism y) hXs (s₀ := 0) (Ψ := Ψ) (ζ := fun _ ↦ a)
      (mem_timeDependentFlowDomain_of_forall_hasMFDerivAt hγ 0 z.2)
      (hΨ.differentiable one_ne_zero z.2) (hΨi z.2)
      (fun v ↦ by rw [hΨv, hΨv, hγt]; exact (hψ.apply_I_smul z.2 v).symm)
      (differentiableAt_const a) (differentiableAt_const a)
  have hu : (fun w : ℝ × ℝ ↦
      timeDependentFlowOf (fun u ↦ ω.hamiltonianVectorField (G u)) 0 w.2 (γ 0)) = fun w ↦ γ w.2 :=
    funext fun w ↦ hγt w.2
  simp only [hΨv, deriv_const, Floer.stationaryJetCoeff_apply,
    AlmostComplexStructure.ofComplexModule_apply, zero_add, zero_sub, smul_neg] at key
  rw [hu] at key
  rw [Pi.zero_def]
  exact key

end IsUnitaryLoopFrame

end SymplecticGeometry

end

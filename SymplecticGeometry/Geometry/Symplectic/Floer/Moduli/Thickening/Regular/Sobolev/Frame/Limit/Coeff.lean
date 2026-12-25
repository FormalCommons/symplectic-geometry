/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Loop
public import TauCeti.Geometry.Symplectic.Floer.CovariantLinearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Stationary
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import SymplecticGeometry.Geometry.Symplectic.Floer.CovariantLinearization.TendstoLoop
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.ChartRegularity
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Ends
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Stationary
import SymplecticGeometry.Topology.VectorBundle.Frame

/-!
# The limits of the coefficient field of a cylinder frame at the ends

Let `Φ : x.CylinderFrame i F` be a frame along the cylinder `i` of a thickened Floer trajectory
`x`, tending at `±∞` to the loops of unitary frames `ψ = Φ.limitFrameAtBot`,
`ψ = Φ.limitFrameAtTop` along the periodic orbits `γ` of the ends, with limit loops
`T = Φ.limitLoopAtBot`, `T = Φ.limitLoopAtTop`. This file shows that, for a continuous
torsion-free connection, the coefficient of order zero `CylinderFrame.zeroOrderCoeff Φ cov` tends
at each end, jointly as `s → ±∞` and `t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the
stationary operator `∂ₛ + i (∂ₜ - T_t)`, in the operator norm. So the coefficient field
`CylinderFrame.frameCoeffOf Φ cov` tends to Tau Ceti's stationary field
`TauCeti.Floer.stationaryJetCoeff` of the loop `T`, for multiplication by `i` on `F`.

## Main results

* `TauCeti.Floer.stationaryJetCoeff_ofComplexModule`: Tau Ceti's stationary field for
  multiplication by `i` is the field of `∂ₛ + i ∂ₜ - i • S_t`, the form of
  `CylinderFrame.frameCoeffOf`.
* `CylinderFrame.tendsto_toEquiv_symm_apply_atBot`,
  `CylinderFrame.tendsto_toEquiv_symm_apply_atTop`:
  a vector field along the cylinder that tends in `TM` to `ψ t₀ w` has coordinates in the frame
  that tend to `w`.
* `CylinderFrame.tendsto_zeroOrderCoeff_atBot`, `CylinderFrame.tendsto_zeroOrderCoeff_atTop`: the
  limits of the coefficient of order zero.
* `CylinderFrame.tendsto_frameCoeffOf_atBot`, `CylinderFrame.tendsto_frameCoeffOf_atTop`,
  `CylinderFrame.tendsto_frameCoeff_atBot`, `CylinderFrame.tendsto_frameCoeff_atTop`: the limits
  of the coefficient field.

## Proof

Fix `a : F`. Near the end, the coefficient of order zero applied to `a` is the reading in the
frame of the covariant linearization of the Floer operator for the data of the vertex of that
end, applied to `w ↦ Φ w a` (`CylinderFrame.eventually_zeroOrderCoeff_eq_atTop`). Since the
vectors `Φ z a` tend to `ψ t a` in `C¹` (`CylinderFrame.tendstoLoopC1_limitFrameAtTop`), that
covariant linearization tends in `TM` to the one at the stationary cylinder over `γ`, applied to
`(s, t) ↦ ψ t a` (`Floer.TendstoLoopC1.tendsto_floerLinearization`), which is
`ψ t₀ (-(i • T_t₀ a))` (`CylinderFrame.floerLinearization_limitFrameAtTop`). The frames `Φ z`
tend to the invertible `ψ t₀` on each vector, so the coordinates in `Φ z` of this convergent
family tend to `-(i • T_t₀ a)` (`Bundle.tendsto_continuousLinearEquiv_symm_apply`). Convergence on
each vector gives convergence in the operator norm, since `F` is finite-dimensional
(`ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10 and Appendix C.
* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 2 (the linearized operator
  of a Floer cylinder tends at its ends to that of the stationary cylinders over the orbits).
-/

public section

open CovariantDerivative Filter TauCeti
open scoped Manifold Topology

namespace TauCeti.Floer

/-- Tau Ceti's field of the stationary operator `∂ₛ + J (∂ₜ - S_t)` for multiplication by `i` on a
complex space, `J = i`, is the field of `∂ₛ + i ∂ₜ + C` for the term of order zero
`C = -(i • S_t)`. -/
theorem stationaryJetCoeff_ofComplexModule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] (S : ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) S z =
      firstOrderJetCoeff (Complex.I • ContinuousLinearMap.id ℝ F)
        (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L S z.2) := by
  have hJ : LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap =
      Complex.I • ContinuousLinearMap.id ℝ F := by
    ext v
    simp
  rw [stationaryJetCoeff_eq_firstOrderJetCoeff, hJ]

end TauCeti.Floer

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

/-! ### Coordinates in the frame near the ends -/

/-- **Coordinates in a frame near `-∞`.** If a vector field `V` along the cylinder tends in the
tangent bundle to `ψ t₀ w`, jointly as `s → -∞` and `t → t₀`, for the limit frame
`ψ = Φ.limitFrameAtBot`, then its coordinates `(Φ z)⁻¹ (V z)` in the frame tend to `w`. -/
theorem tendsto_toEquiv_symm_apply_atBot {V : ∀ z : ℝ × ℝ, TangentSpace I (x.cylinderMap i z)}
    {t₀ : ℝ} {w : F}
    (hV : Tendsto (fun z ↦ (⟨x.cylinderMap i z, V z⟩ : TangentBundle I M)) (atBot ×ˢ 𝓝 t₀)
      (𝓝 ⟨(x.orbit i.castSucc).2.val t₀, Φ.limitFrameAtBot t₀ w⟩)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atBot ×ˢ 𝓝 t₀) (𝓝 w) := by
  have := Φ.finiteDimensional
  have hψ := Φ.isUnitaryLoopFrame_limitFrameAtBot.isInvertible t₀
  have hA (v : F) : Tendsto (fun z ↦ (⟨x.cylinderMap i z, Φ.toEquiv z v⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝 t₀) (𝓝 ⟨(x.orbit i.castSucc).2.val t₀, hψ.toContinuousLinearEquiv v⟩) := by
    rw [hψ.toContinuousLinearEquiv_apply]
    -- `Φ.toEquiv z v` is `Φ z v`, with the fibre written `TangentSpace I _` rather than `E`.
    exact ((Φ.tendstoLoopC1_limitFrameAtBot v).tendsto
      (Φ.isUnitaryLoopFrame_limitFrameAtBot.continuous v).continuousAt).congr
      fun z ↦ congrArg (Bundle.TotalSpace.mk _) (Φ.toEquiv_apply z v).symm
  have h := Bundle.tendsto_continuousLinearEquiv_symm_apply hA hV
  rw [← hψ.toContinuousLinearEquiv_apply w] at h
  exact h.trans_eq (congrArg 𝓝 (hψ.toContinuousLinearEquiv.symm_apply_apply w))

/-- **Coordinates in a frame near `+∞`.** If a vector field `V` along the cylinder tends in the
tangent bundle to `ψ t₀ w`, jointly as `s → +∞` and `t → t₀`, for the limit frame
`ψ = Φ.limitFrameAtTop`, then its coordinates `(Φ z)⁻¹ (V z)` in the frame tend to `w`. -/
theorem tendsto_toEquiv_symm_apply_atTop {V : ∀ z : ℝ × ℝ, TangentSpace I (x.cylinderMap i z)}
    {t₀ : ℝ} {w : F}
    (hV : Tendsto (fun z ↦ (⟨x.cylinderMap i z, V z⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t₀)
      (𝓝 ⟨(x.orbit i.succ).2.val t₀, Φ.limitFrameAtTop t₀ w⟩)) :
    Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atTop ×ˢ 𝓝 t₀) (𝓝 w) := by
  have := Φ.finiteDimensional
  have hψ := Φ.isUnitaryLoopFrame_limitFrameAtTop.isInvertible t₀
  have hA (v : F) : Tendsto (fun z ↦ (⟨x.cylinderMap i z, Φ.toEquiv z v⟩ : TangentBundle I M))
      (atTop ×ˢ 𝓝 t₀) (𝓝 ⟨(x.orbit i.succ).2.val t₀, hψ.toContinuousLinearEquiv v⟩) := by
    rw [hψ.toContinuousLinearEquiv_apply]
    -- `Φ.toEquiv z v` is `Φ z v`, with the fibre written `TangentSpace I _` rather than `E`.
    exact ((Φ.tendstoLoopC1_limitFrameAtTop v).tendsto
      (Φ.isUnitaryLoopFrame_limitFrameAtTop.continuous v).continuousAt).congr
      fun z ↦ congrArg (Bundle.TotalSpace.mk _) (Φ.toEquiv_apply z v).symm
  have h := Bundle.tendsto_continuousLinearEquiv_symm_apply hA hV
  rw [← hψ.toContinuousLinearEquiv_apply w] at h
  exact h.trans_eq (congrArg 𝓝 (hψ.toContinuousLinearEquiv.symm_apply_apply w))

/-! ### The coefficient of order zero -/

variable (cov : CovariantDerivative I E (fun y : M ↦ TangentSpace I y))
  [ContMDiffCovariantDerivative cov 0]

/-- **The coefficient of order zero of a frame at `-∞`.** For a continuous torsion-free connection
`cov`, the coefficient of order zero of `Φ` tends, in the operator norm, jointly as `s → -∞` and
`t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtBot`. -/
theorem tendsto_zeroOrderCoeff_atBot (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.zeroOrderCoeff cov) (atBot ×ˢ 𝓝 t₀)
      (𝓝 (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtBot t₀)) := by
  have := Φ.finiteDimensional
  refine ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun a ↦ ?_
  have hξ := (Φ.contMDiff a).of_le (m := 1) (by simp)
  have hl := Φ.tendstoLoopC1_limitFrameAtBot a
  rw [PreTrajectory.cylinderMap_def] at hξ hl
  have hD := hl.tendsto_floerLinearization ω cov (t₀ := t₀)
    (J := fun _ y ↦ (σ.vertexJ (x.orbit i.castSucc).1).toEndomorphism y)
    (J' := fun _ y ↦ (σ.vertexJ (x.orbit i.castSucc).1).toEndomorphism y)
    (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0)
    (Kt := fun w ↦ -σ.vertexH (x.orbit i.castSucc).1 w.2)
    (Kt' := fun t ↦ -σ.vertexH (x.orbit i.castSucc).1 t) hξ
    ((Φ.isUnitaryLoopFrame_limitFrameAtBot.contMDiff a).of_le (by simp))
    (σ.contMDiff_toEndomorphism_vertexJ _)
    ((ω.contMDiff_hamiltonianVectorField_const 0).comp contMDiff_snd)
    ((σ.contMDiff_hamiltonianVectorField_neg_vertexH _).of_le (by simp))
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [Φ.floerLinearization_limitFrameAtBot cov htor] at hD
  -- The coordinates in the frame of the fields of `hD` lie over `x.cylinderMap i`, whose body this
  -- file does not see; generalizing the map moves the fields onto it.
  have hread : ∀ f : ℝ × ℝ → M, x.cylinderMap i = f → ∀ V : ∀ z, TangentSpace I (f z),
      Tendsto (fun z ↦ (⟨f z, V z⟩ : TangentBundle I M)) (atBot ×ˢ 𝓝 t₀)
        (𝓝 ⟨(x.orbit i.castSucc).2.val t₀,
          Φ.limitFrameAtBot t₀ (-(Complex.I • Φ.limitLoopAtBot t₀ a))⟩) →
        Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atBot ×ˢ 𝓝 t₀)
          (𝓝 (-(Complex.I • Φ.limitLoopAtBot t₀ a))) := by
    rintro f rfl V hV
    exact Φ.tendsto_toEquiv_symm_apply_atBot hV
  have he : (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtBot t₀) a =
      -(Complex.I • Φ.limitLoopAtBot t₀ a) := by
    simp
  rw [he]
  refine (hread _ (PreTrajectory.cylinderMap_def _ i) _ hD).congr' ?_
  filter_upwards [(Φ.eventually_zeroOrderCoeff_eq_atBot cov).prod_inl (𝓝 t₀)] with z hz
  exact (hz z.2 a).symm

/-- **The coefficient of order zero of a frame at `+∞`.** For a continuous torsion-free connection
`cov`, the coefficient of order zero of `Φ` tends, in the operator norm, jointly as `s → +∞` and
`t → t₀`, to the term of order zero `a ↦ -(i • T_t₀ a)` of the stationary operator
`∂ₛ + i (∂ₜ - T_t)` of the limit loop `T = Φ.limitLoopAtTop`. -/
theorem tendsto_zeroOrderCoeff_atTop (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.zeroOrderCoeff cov) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtTop t₀)) := by
  have := Φ.finiteDimensional
  refine ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun a ↦ ?_
  have hξ := (Φ.contMDiff a).of_le (m := 1) (by simp)
  have hl := Φ.tendstoLoopC1_limitFrameAtTop a
  rw [PreTrajectory.cylinderMap_def] at hξ hl
  have hD := hl.tendsto_floerLinearization ω cov (t₀ := t₀)
    (J := fun _ y ↦ (σ.vertexJ (x.orbit i.succ).1).toEndomorphism y)
    (J' := fun _ y ↦ (σ.vertexJ (x.orbit i.succ).1).toEndomorphism y)
    (Ks := fun _ _ ↦ 0) (Ks' := fun _ _ ↦ 0)
    (Kt := fun w ↦ -σ.vertexH (x.orbit i.succ).1 w.2)
    (Kt' := fun t ↦ -σ.vertexH (x.orbit i.succ).1 t) hξ
    ((Φ.isUnitaryLoopFrame_limitFrameAtTop.contMDiff a).of_le (by simp))
    (σ.contMDiff_toEndomorphism_vertexJ _)
    ((ω.contMDiff_hamiltonianVectorField_const 0).comp contMDiff_snd)
    ((σ.contMDiff_hamiltonianVectorField_neg_vertexH _).of_le (by simp))
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [Φ.floerLinearization_limitFrameAtTop cov htor] at hD
  -- The coordinates in the frame of the fields of `hD` lie over `x.cylinderMap i`, whose body this
  -- file does not see; generalizing the map moves the fields onto it.
  have hread : ∀ f : ℝ × ℝ → M, x.cylinderMap i = f → ∀ V : ∀ z, TangentSpace I (f z),
      Tendsto (fun z ↦ (⟨f z, V z⟩ : TangentBundle I M)) (atTop ×ˢ 𝓝 t₀)
        (𝓝 ⟨(x.orbit i.succ).2.val t₀,
          Φ.limitFrameAtTop t₀ (-(Complex.I • Φ.limitLoopAtTop t₀ a))⟩) →
        Tendsto (fun z ↦ (Φ.toEquiv z).symm (V z)) (atTop ×ˢ 𝓝 t₀)
          (𝓝 (-(Complex.I • Φ.limitLoopAtTop t₀ a))) := by
    rintro f rfl V hV
    exact Φ.tendsto_toEquiv_symm_apply_atTop hV
  have he : (-(Complex.I • ContinuousLinearMap.id ℝ F) ∘L Φ.limitLoopAtTop t₀) a =
      -(Complex.I • Φ.limitLoopAtTop t₀ a) := by
    simp
  rw [he]
  refine (hread _ (PreTrajectory.cylinderMap_def _ i) _ hD).congr' ?_
  filter_upwards [(Φ.eventually_zeroOrderCoeff_eq_atTop cov).prod_inl (𝓝 t₀)] with z hz
  exact (hz z.2 a).symm

/-! ### The coefficient field -/

/-- **The coefficient field of a frame at `-∞`.** For a continuous torsion-free connection `cov`,
the coefficient field of `Φ` tends, jointly as `s → -∞` and `t → t₀`, to Tau Ceti's field of the
stationary operator `∂ₛ + i (∂ₜ - T_t)` at time `t₀`, for multiplication by `i` on `F` and the
limit loop `T = Φ.limitLoopAtBot`. The instance `FiniteDimensional ℝ F`, which Tau Ceti's field
asks for, always holds (`CylinderFrame.finiteDimensional`). -/
theorem tendsto_frameCoeffOf_atBot [FiniteDimensional ℝ F] (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.frameCoeffOf cov) (atBot ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) (0, t₀))) := by
  rw [Floer.stationaryJetCoeff_ofComplexModule]
  simp only [funext (Φ.frameCoeffOf_def cov)]
  exact (continuousAt_firstOrderJetCoeff continuousAt_const continuousAt_id).tendsto.comp
    (Φ.tendsto_zeroOrderCoeff_atBot cov htor t₀)

/-- **The coefficient field of a frame at `-∞`**, for the connection that it is built on
(`CylinderFrame.tendsto_frameCoeffOf_atBot`). -/
theorem tendsto_frameCoeff_atBot [FiniteDimensional ℝ F] (t₀ : ℝ) :
    Tendsto Φ.frameCoeff (atBot ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtBot t) (0, t₀))) := by
  have : ContMDiffCovariantDerivative (torsionFreeConnection I M) 0 :=
    contMDiffCovariantDerivative_torsionFreeConnection.of_le (by simp)
  rw [frameCoeff_def]
  exact Φ.tendsto_frameCoeffOf_atBot _ isTorsionFree_torsionFreeConnection t₀

/-- **The coefficient field of a frame at `+∞`.** For a continuous torsion-free connection `cov`,
the coefficient field of `Φ` tends, jointly as `s → +∞` and `t → t₀`, to Tau Ceti's field of the
stationary operator `∂ₛ + i (∂ₜ - T_t)` at time `t₀`, for multiplication by `i` on `F` and the
limit loop `T = Φ.limitLoopAtTop`. The instance `FiniteDimensional ℝ F`, which Tau Ceti's field
asks for, always holds (`CylinderFrame.finiteDimensional`). -/
theorem tendsto_frameCoeffOf_atTop [FiniteDimensional ℝ F] (htor : cov.IsTorsionFree) (t₀ : ℝ) :
    Tendsto (Φ.frameCoeffOf cov) (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) (0, t₀))) := by
  rw [Floer.stationaryJetCoeff_ofComplexModule]
  simp only [funext (Φ.frameCoeffOf_def cov)]
  exact (continuousAt_firstOrderJetCoeff continuousAt_const continuousAt_id).tendsto.comp
    (Φ.tendsto_zeroOrderCoeff_atTop cov htor t₀)

/-- **The coefficient field of a frame at `+∞`**, for the connection that it is built on
(`CylinderFrame.tendsto_frameCoeffOf_atTop`). -/
theorem tendsto_frameCoeff_atTop [FiniteDimensional ℝ F] (t₀ : ℝ) :
    Tendsto Φ.frameCoeff (atTop ×ˢ 𝓝 t₀)
      (𝓝 (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ Φ.limitLoopAtTop t) (0, t₀))) := by
  have : ContMDiffCovariantDerivative (torsionFreeConnection I M) 0 :=
    contMDiffCovariantDerivative_torsionFreeConnection.of_le (by simp)
  rw [frameCoeff_def]
  exact Φ.tendsto_frameCoeffOf_atTop _ isTorsionFree_torsionFreeConnection t₀

end CylinderFrame

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Hermitian.CircleBundle
public import SymplecticGeometry.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
import TauCeti.Geometry.Manifold.FiberBundle.Principal.FundamentalVectorField

/-!
# The tautological unit vector along the fundamental vector field of the circle bundle

Let `V → B` be a smooth Hermitian line bundle and
`S = ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)` its smooth principal `Circle`-bundle of unitary
frames (`Geometry/Manifold/VectorBundle/Hermitian/CircleBundle.lean`). Along the projection
`p : S → B`, the frames carry the tautological vector `φ ↦ φ 1`. This file computes its covariant
derivative along `p`, for any covariant derivative on `V` (Tau Ceti's
`CovariantDerivative.alongMap`), in the direction of the fundamental vector field of the generator
`TauCeti.circleGroupLieAlgebraGenerator`: it is `i φ 1`
(`CovariantDerivative.alongMap_frame_one_rightFundamentalVectorField`).

The fundamental vector field is vertical (Tau Ceti's
`PrincipalBundle.mfderiv_proj_rightFundamentalVectorField`), so the connection does not enter;
along the orbit `z ↦ φ • z` the tautological vector is `z • φ 1`
(`TauCeti.OrthonormalFrameBundle.Fiber.frame_op_circle_smul_apply`), and the derivative of the
inclusion `Circle → ℂ` in the direction of the generator is `i` (Tau Ceti's
`mvfderiv_coe_mfderiv_circleExp`).

## Main results

* `CovariantDerivative.alongMap_frame_one_rightFundamentalVectorField`: the covariant derivative
  of `φ ↦ φ 1` along the projection, in the direction of the fundamental vector field of
  `TauCeti.circleGroupLieAlgebraGenerator`, is `i φ 1`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section A.
-/

public section

noncomputable section

open Bundle MulOpposite TauCeti TauCeti.Manifold OrthonormalFrameBundle SymplecticGeometry
open scoped Manifold VectorBundle.ComplexToReal Module.ComplexToReal

variable {EB HB B F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold I 1 B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [Fact (Module.finrank ℂ F = 1)]
  {V : B → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle 1 F V I] [IsContMDiffRiemannianBundle I 1 F V] [ContinuousFiberNorm F V]

attribute [local instance] finrank_real_complex_fact' Bundle.contMDiffFiberBundle_circleFiber

namespace CovariantDerivative

/-- For every covariant derivative `cov` on a smooth Hermitian line bundle `V`, the covariant
derivative of the tautological vector `φ ↦ φ 1` along the projection of the circle bundle of
unitary frames, at a frame `φ` in the direction of the fundamental vector field of
`TauCeti.circleGroupLieAlgebraGenerator`, is `i φ 1`. -/
theorem alongMap_frame_one_rightFundamentalVectorField (cov : CovariantDerivative I F V)
    (φ : ManifoldTotalSpace Circle (Fiber ℂ F V ℂ)) :
    cov.alongMap (I.prod (𝓡 1)) (ManifoldTotalSpace.proj _ _)
        (fun φ ↦ ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1) φ
        (rightFundamentalVectorField (I.prod (𝓡 1)) TauCeti.circleGroupLieAlgebraGenerator φ) =
      Complex.I • ((ManifoldTotalSpace.homeomorph _ _).symm φ).snd.frame 1 := by
  -- The field is vertical, so the Christoffel term vanishes.
  rw [CovariantDerivative.alongMap_apply,
    PrincipalBundle.mfderiv_proj_rightFundamentalVectorField, map_zero, add_zero]
  set h := ManifoldTotalSpace.homeomorph Circle (Fiber ℂ F V ℂ)
  set p := ManifoldTotalSpace.proj Circle (Fiber ℂ F V ℂ)
  set W : ∀ φ, V (p φ) := fun φ ↦ (h.symm φ).snd.frame 1
  set e := trivializationAt F V (p φ)
  have hc : MDifferentiableAt (I.prod (𝓡 1)) 𝓘(ℝ, F) (sectionCoord ℝ (F := F) p W (p φ)) φ :=
    mdifferentiableAt_sectionCoord _ _
      (Bundle.contMDiff_circleFiber_frame_one (n := 1) _ |>.mdifferentiableAt one_ne_zero)
      (mem_baseSet_trivializationAt _ _ _)
  -- Along the orbit `z ↦ φ • z`, the coordinate reading of `W` is `z ↦ e (φ 1 z)`.
  have horbit : sectionCoord ℝ (F := F) p W (p φ) ∘ (fun z : Circle ↦ op z • φ) =
      ((e.continuousLinearMapAt ℝ (p φ)).comp
        (((h.symm φ).snd.frame : ℂ →L[ℂ] V (p φ)).restrictScalars ℝ)) ∘
        (fun z : Circle ↦ (z : ℂ)) := by
    funext z
    -- The base point of `φ • z` is that of `φ` only propositionally, so move along the point of
    -- the total space, on which the reading does not depend in type.
    rw [Function.comp_apply, Function.comp_apply, sectionCoord_apply]
    refine (congrArg (fun ψ : TotalSpace Circle (Fiber ℂ F V ℂ) ↦
      e.continuousLinearMapAt ℝ ψ.proj (ψ.snd.frame 1))
      (ManifoldTotalSpace.homeomorph_symm_smul _ _)).trans ?_
    rw [Fiber.frame_op_circle_smul_apply, mul_one, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  have hI : mvfderiv (𝓡 1) (fun z : Circle ↦ (z :
      ℂ)) 1 circleGroupLieAlgebraGenerator = Complex.I := by
    rw [TauCeti.circleGroupLieAlgebraGenerator_eq_mfderiv]
    exact mvfderiv_coe_mfderiv_circleExp
  -- By the chain rule along the orbit, the derivative of the reading is `e (φ 1 i)`.
  have hd := mvfderiv_comp_apply_of_eq (1 : Circle) hc
    (PrincipalBundle.mdifferentiableAt_orbit (n := 1) (by simp) φ 1) (by simp)
    TauCeti.circleGroupLieAlgebraGenerator
  rw [horbit, ContinuousLinearMap.mvfderiv_comp_apply _ hcoe, hI,
    ← rightFundamentalVectorField_apply] at hd
  rw [← hd, ContinuousLinearMap.comp_apply,
    e.symmL_continuousLinearMapAt (mem_baseSet_trivializationAt _ _ _)]
  simp [← _root_.map_smul, h]

end CovariantDerivative

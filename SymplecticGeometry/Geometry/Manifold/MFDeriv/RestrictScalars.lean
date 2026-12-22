/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Conformal

/-!
# Derivatives under restriction of scalars

Let `A` be an algebra over the field `R`. Tau Ceti's
`MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply` says that, where a map
between manifolds modelled on the trivial models over `A` is differentiable over `A`, its
derivatives for the trivial models over `R` and over `A` agree. This file proves the same for a
map into a product `N × N'`, with the product of the trivial models as target model:
`MDifferentiableAt.mfderiv_modelWithCornersSelf_prod_restrictScalars_apply`. Its proof follows
that of Tau Ceti's lemma, from `MDifferentiableAt.mfderiv_restrictScalars`, using that
restriction of scalars commutes with products of models (`ModelWithCorners.restrictScalars_prod`)
and takes trivial models to trivial models (`modelWithCornersSelf_restrictScalars`).

For instance, the real derivative of a holomorphic map into a product of complex manifolds is
its complex derivative.

Conversely, a map from a manifold modelled on `ℂ` that is real differentiable at a point is
holomorphic there exactly when its real derivative commutes with multiplication by `i`
(`MDifferentiableAt.mdifferentiableAt_complex_iff`). This is the Cauchy–Riemann equation in the
charts, Mathlib's `differentiableAt_complex_iff_differentiableAt_real`, read through Tau Ceti's
`TauCeti.mdifferentiableAt_iff_restrictScalars` with Mathlib's `ContinuousLinearMap.complexOfReal`.
-/

public section

open scoped Manifold

namespace MDifferentiableAt

variable (R : Type*) {A : Type*} [NontriviallyNormedField R] [NontriviallyNormedField A]
  [Algebra R A] {E : Type*} [NormedAddCommGroup E] [NormedSpace A E] [NormedSpace R E]
  [IsScalarTower R A E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace A F] [NormedSpace R F] [IsScalarTower R A F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace A F'] [NormedSpace R F']
  [IsScalarTower R A F'] {N' : Type*} [TopologicalSpace N'] [ChartedSpace F' N']

/-- At a point where a map `f` into a product `N × N'` is differentiable over the larger field
`A`, for the trivial model on the source and the product of the trivial models on the target,
its derivatives for the corresponding models over `R` and over `A` agree on every vector of
`E`. This is the analogue for a product target of Tau Ceti's
`MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply`. -/
theorem mfderiv_modelWithCornersSelf_prod_restrictScalars_apply {f : M → N × N'} {x : M}
    (hf : MDifferentiableAt 𝓘(A, E) (𝓘(A, F).prod 𝓘(A, F')) f x) (v : E) :
    mfderiv 𝓘(R, E) (𝓘(R, F).prod 𝓘(R, F')) f x v =
      mfderiv 𝓘(A, E) (𝓘(A, F).prod 𝓘(A, F')) f x v := by
  have h := DFunLike.congr_fun (hf.mfderiv_restrictScalars R) v
  rw [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars,
    modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  exact h.trans (ContinuousLinearMap.restrictScalarsTangent_apply _ _)

end MDifferentiableAt

section CauchyRiemann

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F] {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- **The Cauchy–Riemann equation on a complex curve.** A map `f` from a manifold modelled on `ℂ`
to a manifold modelled on a complex normed space, real differentiable at `x`, is complex
differentiable at `x` exactly when its real derivative sends `I` to `I` times its value at `1`.
This is the manifold version of Mathlib's `differentiableAt_complex_iff_differentiableAt_real`. -/
theorem MDifferentiableAt.mdifferentiableAt_complex_iff {f : M → N} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, F) f x ↔
      -- The tangent spaces are `ℂ` and `F` by definition; `@id` reads the real derivative as a
      -- map `ℂ →L[ℝ] F`, on which multiplication by `I` is defined.
      @id (ℂ →L[ℝ] F) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f x) Complex.I =
        Complex.I • @id (ℂ →L[ℝ] F) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f x) 1 := by
  constructor
  · intro h
    have e1 := h.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ (1 : ℂ)
    have eI := h.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ Complex.I
    have hs := (mfderiv 𝓘(ℂ) 𝓘(ℂ, F) f x).map_smul Complex.I (1 : ℂ)
    have hI : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
    exact eI.trans ((congrArg (mfderiv 𝓘(ℂ) 𝓘(ℂ, F) f x) hI).trans (hs.trans (congrArg _ e1.symm)))
  · intro h1
    refine (TauCeti.mdifferentiableAt_iff_restrictScalars ℝ
      (by rwa [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars])).2
      ⟨@id (ℂ →L[ℂ] F) (ContinuousLinearMap.complexOfReal
        (@id (ℂ →L[ℝ] F) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f x)) h1), ?_⟩
    -- The two models over `ℝ` are equal, so the two real derivatives agree.
    have key : mfderiv (𝓘(ℂ).restrictScalars ℝ) (𝓘(ℂ, F).restrictScalars ℝ) f x =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) f x := by
      rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars]
    rw [key]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    exact (ContinuousLinearMap.restrictScalarsTangent_apply _ v).trans
      (congrFun (ContinuousLinearMap.coe_complexOfReal h1) v)

end CauchyRiemann

end

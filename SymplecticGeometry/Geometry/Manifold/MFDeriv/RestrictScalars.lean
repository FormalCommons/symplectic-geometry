/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import Mathlib.Analysis.RCLike.Extend

/-!
# Differentiability and derivatives under restriction of scalars to the trivial models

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

Tau Ceti's `MDifferentiable.restrictScalars` and its variants give differentiability for the
models `𝓘(A, E).restrictScalars R`, which equal `𝓘(R, E)` only propositionally. The lemmas
`MDifferentiableWithinAt.restrictScalars'`, `MDifferentiableAt.restrictScalars'`,
`MDifferentiableOn.restrictScalars'` and `MDifferentiable.restrictScalars'` state the result
directly for the trivial models over the smaller field, as the `ContMDiff` versions in
`SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars` do.

For a function `f : M → ℂ` holomorphic at `x`, Tau Ceti's lemma makes the real derivative of
`y ↦ Re (f y)` the real part of the complex derivative of `f` (`MDifferentiableAt.mfderiv_re`).
So the real part is critical at `x` exactly when `f` is
(`MDifferentiableAt.mfderiv_re_eq_zero_iff`), since taking the real part of a complex-linear
functional is the inverse of Mathlib's equivalence `StrongDual.extendRCLikeₗ`.
-/

public section

open scoped Manifold

section TrivialModels

variable (R : Type*) {A : Type*} [NontriviallyNormedField R] [NontriviallyNormedField A]
  [Algebra R A] {E : Type*} [NormedAddCommGroup E] [NormedSpace R E] [NormedSpace A E]
  [IsScalarTower R A E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace R E']
  [NormedSpace A E'] [IsScalarTower R A E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace E' N] {f : M → N} {s : Set M} {x : M}

/-- A map which is differentiable within a set at a point for the trivial models over `A` is
differentiable within that set at that point for the trivial models over the smaller field `R`. -/
theorem MDifferentiableWithinAt.restrictScalars'
    (h : MDifferentiableWithinAt 𝓘(A, E) 𝓘(A, E') f s x) :
    MDifferentiableWithinAt 𝓘(R, E) 𝓘(R, E') f s x := by
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars R

/-- A map which is differentiable at a point for the trivial models over `A` is differentiable at
that point for the trivial models over the smaller field `R`. -/
theorem MDifferentiableAt.restrictScalars' (h : MDifferentiableAt 𝓘(A, E) 𝓘(A, E') f x) :
    MDifferentiableAt 𝓘(R, E) 𝓘(R, E') f x := by
  simpa only [modelWithCornersSelf_restrictScalars] using h.restrictScalars R

/-- A map which is differentiable on a set for the trivial models over `A` is differentiable on
that set for the trivial models over the smaller field `R`. -/
theorem MDifferentiableOn.restrictScalars' (h : MDifferentiableOn 𝓘(A, E) 𝓘(A, E') f s) :
    MDifferentiableOn 𝓘(R, E) 𝓘(R, E') f s :=
  fun x hx ↦ (h x hx).restrictScalars' R

/-- A map which is differentiable for the trivial models over `A` is differentiable for the
trivial models over the smaller field `R`. For instance, a holomorphic map between complex
manifolds is differentiable for the underlying real manifolds. -/
theorem MDifferentiable.restrictScalars' (h : MDifferentiable 𝓘(A, E) 𝓘(A, E') f) :
    MDifferentiable 𝓘(R, E) 𝓘(R, E') f :=
  fun x ↦ (h x).restrictScalars' R

end TrivialModels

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

section RealPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {f : M → ℂ} {x : M}

/-- At a point where `f : M → ℂ` is holomorphic, the real derivative of its real part
`y ↦ Re (f y)`, for the trivial real models, is the real part of the complex derivative of `f`.
This is the Cauchy–Riemann content of the real differential of `Re ∘ f`. -/
theorem MDifferentiableAt.mfderiv_re (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ (f y).re) x =
      Complex.reCLM.comp ((mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x).restrictScalars ℝ) := by
  have hc := mfderiv_comp x Complex.reCLM.mdifferentiableAt (hf.restrictScalars' ℝ)
  rw [Complex.reCLM.mfderiv_eq] at hc
  ext v
  exact congr($hc v).trans
    (congrArg Complex.re (hf.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v))

/-- At a point where `f : M → ℂ` is holomorphic, its real part `y ↦ Re (f y)` is critical for
the trivial real model exactly when `f` is critical: the real derivative of the real part is the
real part of the complex derivative of `f` (`MDifferentiableAt.mfderiv_re`), and a
complex-linear functional vanishes exactly when its real part does. -/
theorem MDifferentiableAt.mfderiv_re_eq_zero_iff (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ) f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun y ↦ (f y).re) x = 0 ↔ mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f x = 0 := by
  rw [hf.mfderiv_re]
  -- The tangent spaces of `𝓘(ℂ, E)` and `𝓘(ℂ)` are `E` and `ℂ` by definition, and taking the
  -- real part is the inverse of `StrongDual.extendRCLikeₗ`.
  exact (StrongDual.extendRCLikeₗ (𝕜 := ℂ) (F := E)).symm.map_eq_zero_iff

end RealPart

end

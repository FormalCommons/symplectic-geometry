/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-!
# A covariant derivative from local ones, each taken at its centre

Both conditions of Mathlib's `IsCovariantDerivativeOn`, additivity and the Leibniz rule, are
conditions at a single point. So if `cov b` is a covariant derivative on a set `U b` that contains
`b`, for every point `b` of the base, the operator that takes at `x` the value of `cov x`,
`σ ↦ (x ↦ cov x σ x)`, is a covariant derivative on the whole base. No comparison of the local
operators on the overlaps of the sets `U b` is needed.

This complements Mathlib's `CovariantDerivative.ofIsCovariantDerivativeOnOfOpenCover`, which
glues one operator that is a covariant derivative on each set of a cover.

## Main definitions

* `CovariantDerivative.ofIsCovariantDerivativeOnOfMem`: the covariant derivative
  `σ x ↦ cov x σ x`, for local covariant derivatives `cov b` on sets `U b ∋ b`.

## Main results

* `CovariantDerivative.contMDiffCovariantDerivative_of_forall_mem_nhds`: a covariant derivative
  is of class `C^n` if, near each point, it agrees on sections differentiable at the point with
  an operator of class `C^n` there.
* `CovariantDerivative.contMDiffCovariantDerivative_ofIsCovariantDerivativeOnOfMem`: the glued
  covariant derivative is of class `C^n` when each `cov b` is of class `C^n` on an open set
  `U b`, on which it agrees with the glued one on sections differentiable at the point.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V]

/-- The covariant derivative that takes at each point `x` the value of a local covariant
derivative `cov x`, defined on a set `U x` that contains `x`: it sends a section `σ` to
`x ↦ cov x σ x`. -/
def ofIsCovariantDerivativeOnOfMem
    {cov : M → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {U : M → Set M}
    (hcov : ∀ b, IsCovariantDerivativeOn F (cov b) (U b)) (hU : ∀ b, b ∈ U b) :
    CovariantDerivative I F V where
  toFun σ x := cov x σ x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦ (hcov _).add hσ hσ' (hU _)
      leibniz := fun hσ hg _ ↦ (hcov _).leibniz hσ hg (hU _) }

/-- `ofIsCovariantDerivativeOnOfMem hcov hU` takes at `x` the value of `cov x`. -/
@[simp]
theorem ofIsCovariantDerivativeOnOfMem_apply
    {cov : M → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {U : M → Set M}
    (hcov : ∀ b, IsCovariantDerivativeOn F (cov b) (U b)) (hU : ∀ b, b ∈ U b)
    (σ : Π x : M, V x) (x : M) :
    ofIsCovariantDerivativeOnOfMem hcov hU σ x = cov x σ x :=
  (rfl)

/-- A covariant derivative `cov` is of class `C^n` if each point `b` has a neighbourhood `U b`
on which some operator `D b` is of class `C^n` and takes the value of `cov` on sections
differentiable at the point. -/
theorem contMDiffCovariantDerivative_of_forall_mem_nhds [IsManifold I 1 M] [VectorBundle 𝕜 F V]
    {n : ℕ∞ω} (cov : CovariantDerivative I F V)
    {D : M → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {U : M → Set M}
    (hU : ∀ b, U b ∈ 𝓝 b) (hsmooth : ∀ b, ContMDiffCovariantDerivativeOn F n (D b) (U b))
    (hagree : ∀ ⦃b x : M⦄, x ∈ U b → ∀ ⦃σ : Π x : M, V x⦄, MDiffAt (T% σ) x →
      cov σ x = D b σ x) :
    cov.ContMDiffCovariantDerivative n where
  contMDiff.contMDiff {σ} hσ x _ := by
    -- Near `x`, `cov` is `D x`, which is `C^n` on `U x`.
    have h := ((hsmooth x).contMDiff (hσ.mono (Set.subset_univ _)) x
      (mem_of_mem_nhds (hU x))).contMDiffAt (hU x)
    refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hU x] with y hy
    rw [hagree hy (((hσ y (Set.mem_univ y)).contMDiffAt Filter.univ_mem).mdifferentiableAt
      (by simp))]

/-- `ofIsCovariantDerivativeOnOfMem hcov hU` is of class `C^n` if each local covariant derivative
`cov b` is of class `C^n` on its set `U b`, the sets `U b` are open, and on `U b` the operator
`cov b` takes the value of the glued covariant derivative, that of `cov x` at `x`, on sections
differentiable at the point. -/
theorem contMDiffCovariantDerivative_ofIsCovariantDerivativeOnOfMem [IsManifold I 1 M]
    [VectorBundle 𝕜 F V] {n : ℕ∞ω}
    {cov : M → (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {U : M → Set M}
    (hcov : ∀ b, IsCovariantDerivativeOn F (cov b) (U b)) (hU : ∀ b, b ∈ U b)
    (hUo : ∀ b, IsOpen (U b)) (hsmooth : ∀ b, ContMDiffCovariantDerivativeOn F n (cov b) (U b))
    (hagree : ∀ ⦃b x : M⦄, x ∈ U b → ∀ ⦃σ : Π x : M, V x⦄, MDiffAt (T% σ) x →
      cov x σ x = cov b σ x) :
    (ofIsCovariantDerivativeOnOfMem hcov hU).ContMDiffCovariantDerivative n :=
  contMDiffCovariantDerivative_of_forall_mem_nhds _ (fun b ↦ (hUo b).mem_nhds (hU b)) hsmooth
    fun _ _ hx _ hσ ↦ by rw [ofIsCovariantDerivativeOnOfMem_apply, hagree hx hσ]

end CovariantDerivative

end

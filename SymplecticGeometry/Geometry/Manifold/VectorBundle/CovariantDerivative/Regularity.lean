/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Regularity of a covariant derivative on a set plus a one-form

Mathlib's `IsCovariantDerivativeOn.add_one_form` adds to an operator `cov` that is a covariant
derivative on a set `u` a one-form `A` with values in the endomorphisms of the bundle, and gets
the covariant derivative `σ ↦ (x ↦ cov σ x + A x (σ x))` on `u`. This file shows that the sum is
of class `C^n` on `u` when `cov` is of class `C^n` on `u`, in the sense of Mathlib's
`ContMDiffCovariantDerivativeOn`, and `A` is a `C^n` section over `u`.

This is the form on a set of Tau Ceti's `ContMDiffCovariantDerivative.addOneForm`, which treats
a covariant derivative on the whole manifold and a one-form smooth everywhere, and the proof is
that proof.

## Main results

* `ContMDiffCovariantDerivativeOn.add_one_form`: a `C^n` operator on `u` plus a one-form that is
  `C^n` on `u` is `C^n` on `u`.
-/

public section

open Bundle
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul 𝕜 (V x)]
  [FiberBundle F V] [IsManifold I 1 M] [VectorBundle 𝕜 F V]

/-- An operator from sections of `V` to `V`-valued one-forms that is of class `C^n` on a set `u`,
plus a one-form `A` with values in the endomorphisms of `V` that is of class `C^n` on `u`, is of
class `C^n` on `u`. -/
theorem ContMDiffCovariantDerivativeOn.add_one_form {n : ℕ∞ω}
    {cov : (Π x : M, V x) → (Π x : M, TangentSpace I x →L[𝕜] V x)} {u : Set M}
    (hcov : ContMDiffCovariantDerivativeOn F n cov u)
    {A : Π x : M, V x →L[𝕜] TangentSpace I x →L[𝕜] V x}
    (hA : ContMDiffOn I (I.prod 𝓘(𝕜, F →L[𝕜] E →L[𝕜] F)) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] E →L[𝕜] F)
        (E := fun y ↦ V y →L[𝕜] TangentSpace I y →L[𝕜] V y) x (A x)) u) :
    ContMDiffCovariantDerivativeOn F n (fun σ x ↦ cov σ x + A x (σ x)) u where
  contMDiff hσ := (hcov.contMDiff hσ).add_section (hA.clm_bundle_apply (hσ.of_le le_self_add))

end

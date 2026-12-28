/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexLinear

/-!
# The covariant derivative of a change of phase

Let `V` be a complex vector bundle, seen as a real one, and `cov` a real covariant derivative on
it over a set `u` (Mathlib's `IsCovariantDerivativeOn`) that is complex linear, in the form of
Tau Ceti's `TauCeti.IsComplexLinearOperator`. For a real function `θ`, the section
`exp (i θ) • σ` has covariant derivative `exp (i θ x) • (cov σ x + i • dθ_x ⊗ σ x)`
(`IsCovariantDerivativeOn.exp_mul_I_smul`): Tau Ceti's Leibniz rule for complex functions,
`IsCovariantDerivativeOn.leibniz_complex`, applied to `exp (i θ)`.

## Main results

* `IsCovariantDerivativeOn.exp_mul_I_smul`: for a real function `θ`, the covariant derivative of
  `exp (i θ) • σ`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open Bundle TauCeti
open scoped Manifold

namespace IsCovariantDerivativeOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [VectorBundle ℝ F V]
  [VectorBundle ℂ F V]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x} {u : Set M}

/-- **The covariant derivative of a change of phase.** For a real covariant derivative `cov`
over `u` on a complex vector bundle that is complex linear, a real function `θ` and a section
`σ`, both differentiable at a point `x` of `u`, the section `y ↦ exp (i θ y) • σ y` has
covariant derivative `exp (i θ x) • (cov σ x + i • dθ_x ⊗ σ x)` at `x`. This is Tau Ceti's
`IsCovariantDerivativeOn.leibniz_complex` with `d (exp (i θ))_x = i exp (i θ x) dθ_x`. -/
theorem exp_mul_I_smul (hcov : IsCovariantDerivativeOn F cov u)
    (hℂ : IsComplexLinearOperator F cov) {σ : Π x, V x} {θ : M → ℝ} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hθ : MDifferentiableAt I 𝓘(ℝ) θ x) (hx : x ∈ u := by trivial) :
    cov (fun y ↦ Complex.exp (θ y * Complex.I) • σ y) x =
      Complex.exp (θ x * Complex.I) •
        (cov σ x + Complex.I • (mvfderiv I θ x).smulRight (σ x)) := by
  have hφ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ Complex.exp (t * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  have hg : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y ↦ Complex.exp (θ y * Complex.I)) x :=
    (hφ (θ x)).differentiableAt.comp_mdifferentiableAt hθ
  have hdg (v : TangentSpace I x) : mvfderiv I (fun y ↦ Complex.exp (θ y * Complex.I)) x v =
      mvfderiv I θ x v • (Complex.exp (θ x * Complex.I) * Complex.I) := by
    rw [← Function.comp_def (fun t : ℝ ↦ Complex.exp (t * Complex.I)) θ,
      mvfderiv_comp_apply_of_differentiableAt (hφ (θ x)).differentiableAt hθ,
      (hφ (θ x)).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply]
  have h := hcov.leibniz_complex hσ hg (hℂ.complex_I_smul hσ) hx
  rw [Pi.smul_def'] at h
  ext v
  rw [h, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdg, smul_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, smul_assoc, mul_smul,
    smul_comm (mvfderiv I θ x v), smul_comm (mvfderiv I θ x v)]

end IsCovariantDerivativeOn

end

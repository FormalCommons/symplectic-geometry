/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# The Leibniz rule for complex functions

Let `V` be a complex vector bundle, seen as a real one, and `cov` a real covariant derivative on
it over a set `u` (Mathlib's `IsCovariantDerivativeOn`). Its Leibniz rule is for real functions.
If `cov` is moreover complex linear, in the form of Tau Ceti's `TauCeti.IsComplexLinearOperator`
(it commutes with multiplication by `i` on differentiable sections), then the Leibniz rule holds
for complex functions too: `cov (g • σ) x = g x • cov σ x + dg_x ⊗ σ x`
(`IsCovariantDerivativeOn.leibniz_complex`). Write `g = a + i b` with `a`, `b` real; then
`g • σ = a • σ + b • (i • σ)`, and the real Leibniz rule and the complex linearity give the
formula.

The proof follows that of Tau Ceti's `TauCeti.IsRealCauchyRiemannOperator.leibniz_complex`, the
same rule for a real Cauchy–Riemann operator, where the term `dg_x ⊗ σ x` is replaced by its
`(0,1)`-part.

## Main results

* `MDifferentiableAt.complex_smul_section`: the product of a complex function and a section,
  both differentiable at a point, is differentiable there.
* `IsCovariantDerivativeOn.leibniz_complex`: the Leibniz rule of a complex linear covariant
  derivative for complex functions.
* `IsCovariantDerivativeOn.exp_mul_I_smul`: for a real function `θ`, the covariant derivative of
  `exp (i θ) • σ`, the case `g = exp (i θ)` of the Leibniz rule.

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

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] in
/-- For a complex function `g` and a section `σ` of a complex vector bundle, both differentiable
at `x`, the section `y ↦ g y • σ y` is differentiable at `x`. -/
theorem _root_.MDifferentiableAt.complex_smul_section {σ : Π x : M, V x} {g : M → ℂ} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (g y • σ y)) x := by
  -- `g • σ = re g • σ + im g • (i • σ)`, a combination with real coefficients.
  have hsplit (y : M) : g y • σ y = (g y).re • σ y + (g y).im • (Complex.I • σ y) := by
    conv_lhs => rw [← Complex.re_add_im (g y)]
    rw [add_smul, mul_smul, ← Complex.coe_algebraMap, algebraMap_smul, algebraMap_smul]
  simp_rw [hsplit]
  exact mdifferentiableAt_fun_add_section
    ((Complex.reCLM.differentiableAt.comp_mdifferentiableAt hg).fun_smul_section hσ)
    ((Complex.imCLM.differentiableAt.comp_mdifferentiableAt hg).fun_smul_section
      (hσ.const_smul_section Complex.I))

/-- **Leibniz rule for complex functions.** For a real covariant derivative `cov` over `u` on a
complex vector bundle that is complex linear, a complex function `g` and a section `σ`, both
differentiable at a point `x` of `u`, `cov (g • σ) x = g x • cov σ x + dg_x ⊗ σ x`. -/
theorem leibniz_complex (hcov : IsCovariantDerivativeOn F cov u)
    (hℂ : IsComplexLinearOperator F cov) {σ : Π x : M, V x} {g : M → ℂ} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hx : x ∈ u := by trivial) :
    cov (g • σ) x = g x • cov σ x + (mvfderiv I g x).smulRight (σ x) := by
  set a : M → ℝ := Complex.reCLM ∘ g
  set b : M → ℝ := Complex.imCLM ∘ g
  have ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x :=
    Complex.reCLM.differentiableAt.comp_mdifferentiableAt hg
  have hb : MDifferentiableAt I 𝓘(ℝ, ℝ) b x :=
    Complex.imCLM.differentiableAt.comp_mdifferentiableAt hg
  have hda (v : TangentSpace I x) : mvfderiv I a x v = (mvfderiv I g x v).re :=
    Complex.reCLM.mvfderiv_comp_apply hg v
  have hdb (v : TangentSpace I x) : mvfderiv I b x v = (mvfderiv I g x v).im :=
    Complex.imCLM.mvfderiv_comp_apply hg v
  have hIσ := hσ.const_smul_section Complex.I
  have hsplit : g • σ = a • σ + b • (Complex.I • σ) := by
    ext y
    simp only [Pi.smul_apply', Pi.add_apply, Pi.smul_apply, a, b, Function.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply]
    conv_lhs => rw [← Complex.re_add_im (g y)]
    rw [add_smul, mul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ) (g y).im]
    rfl
  ext v
  rw [hsplit, hcov.add (ha.smul_section hσ) (hb.smul_section hIσ) hx, add_apply,
    hcov.leibniz_apply hσ ha v hx, hcov.leibniz_apply hIσ hb v hx, hℂ.complex_I_smul hσ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hda, hdb, Pi.smul_apply]
  conv_rhs => rw [← Complex.re_add_im (g x), ← Complex.re_add_im (mvfderiv I g x v)]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := V x), a, b, Function.comp_apply,
    Complex.reCLM_apply, Complex.imCLM_apply]
  module

/-- **The covariant derivative of a change of phase.** For a real covariant derivative `cov`
over `u` on a complex vector bundle that is complex linear, a real function `θ` and a section
`σ`, both differentiable at a point `x` of `u`, the section `y ↦ exp (i θ y) • σ y` has
covariant derivative `exp (i θ x) • (cov σ x + i • dθ_x ⊗ σ x)` at `x`. This is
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
  have h := hcov.leibniz_complex hℂ hσ hg hx
  rw [Pi.smul_def'] at h
  ext v
  rw [h, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hdg, smul_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, smul_assoc, mul_smul,
    smul_comm (mvfderiv I θ x v), smul_comm (mvfderiv I θ x v)]

end IsCovariantDerivativeOn

end

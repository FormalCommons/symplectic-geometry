/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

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

* `IsCovariantDerivativeOn.leibniz_complex`: the Leibniz rule of a complex linear covariant
  derivative for complex functions.
* `IsCovariantDerivativeOn.complex_smul_const`: its case of a constant function, in which
  complex constants come out of `cov`.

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

/-- A complex linear real covariant derivative `cov` over `u` commutes with multiplication by a
complex constant `c` on sections differentiable at a point `x` of `u`:
`cov (c • σ) x = c • cov σ x`. -/
theorem complex_smul_const (hcov : IsCovariantDerivativeOn F cov u)
    (hℂ : IsComplexLinearOperator F cov) (c : ℂ) {σ : Π x : M, V x} {x : M}
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (σ y)) x)
    (hx : x ∈ u := by trivial) :
    cov (c • σ) x = c • cov σ x := by
  have h := hcov.leibniz_complex hℂ hσ (mdifferentiableAt_const (c := c)) hx
  rwa [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at h

end IsCovariantDerivativeOn

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.ComplexDerivation
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions

/-!
# Complexified vector field derivations as directional derivatives

For a smooth vector field `X` on a real manifold, Tau Ceti's `Derivation.complexify` extends the
derivation `vectorFieldDerivation X` of real smooth functions to complex-valued ones, acting on
real and imaginary parts. This file identifies the result with the directional derivative:
`Derivation.complexify (vectorFieldDerivation X) u x = du_x(X x)`
(`TauCeti.complexify_vectorFieldDerivation_apply`). It follows from Tau Ceti's
`ContMDiffMap.mvfderiv_re` and `ContMDiffMap.mvfderiv_im`, which differentiate the real and
imaginary parts.

## Main results

* `TauCeti.complexify_vectorFieldDerivation_apply`: the complexified derivation of `X` is the
  derivative along `X`.
-/

public section

open Complex
open scoped ContDiff Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The complexified derivation of a smooth vector field `X` differentiates a complex-valued
smooth function `u` along `X`: its value at `x` is `du_x(X x)`. -/
theorem complexify_vectorFieldDerivation_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯) (x : M) :
    Derivation.complexify (vectorFieldDerivation X) u x = mvfderiv I u x (X x) := by
  have h : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply Complex.ext
  · simp only [Derivation.complexify_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.ofReal_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.mvfderiv_re u h, ContinuousLinearMap.comp_apply,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.mvfderiv_im u h, add_re, ofReal_re, mul_re,
      I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero]
    exact reCLM_apply _
  · simp only [Derivation.complexify_apply, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.ofReal_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
      ContMDiffMap.mvfderiv_re u h, ContinuousLinearMap.comp_apply,
      ContMDiffMap.complex_smul_apply, ContMDiffMap.mvfderiv_im u h, add_im, ofReal_im, mul_im,
      I_re, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    exact imCLM_apply _

end TauCeti

end

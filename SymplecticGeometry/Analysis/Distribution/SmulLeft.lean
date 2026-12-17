/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.ContDiff.Comp
public import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# The Leibniz rule for products of distributions with smooth functions

For a smooth function `g : E → ℝ`, a vector `v` and a test function or a distribution `T` on an
open set `Ω`, the derivative along `v` of the product `g T` (Mathlib's `TestFunction.smulLeftCLM`
and `Distribution.smulLeftCLM`) is `(∂_v g) T + g ∂_v T`:

* `TestFunction.lineDerivOp_smulLeftCLM`: the Leibniz rule for test functions;
* `Distribution.lineDerivOp_smulLeftCLM`: the Leibniz rule for distributions, its transpose.

The file also computes the derivative of `z ↦ ψ (L z) • v` for a real test function `ψ` and a
continuous linear map `L` (`TestFunction.fderiv_comp_smul_const_apply`).

The statements follow Tau Ceti's `SchwartzMap.lineDerivOp_smulLeftCLM` and
`TemperedDistribution.lineDerivOp_smulLeftCLM`, the Leibniz rules for Schwartz functions and
tempered distributions. The proof for test functions evaluates both sides at a point and applies
Tau Ceti's pointwise product rule `TestFunction.lineDeriv_fun_smul_of_differentiableOn`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §3.1.
-/

public section

open TopologicalSpace
open scoped Distributions ContDiff LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {g : E → ℝ}

namespace TestFunction

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The Leibniz rule for test functions**: `∂_v (g φ) = (∂_v g) φ + g ∂_v φ`. -/
theorem lineDerivOp_smulLeftCLM (hg : ContDiff ℝ ∞ g) (φ : 𝓓(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g φ) =
      smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ g x v) φ + smulLeftCLM Ω F ⊤ g (∂_{v} φ) := by
  ext x
  simp only [lineDerivOp_apply, add_apply,
    smulLeftCLM_apply_apply (hg.fderiv_apply_const (m := ∞) le_rfl v), smulLeftCLM_apply_apply hg]
  rw [smulLeftCLM_apply hg, lineDeriv_fun_smul_of_differentiableOn
    (hg.differentiable (by simp)).differentiableOn φ (by simp)]
  exact add_comm _ _

/-- The derivative along `u` of `z ↦ ψ (L z) • v`, for a real test function `ψ` and a continuous
linear map `L`, is `(∂_{L u} ψ) (L y) • v`. -/
theorem fderiv_comp_smul_const_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {Ω' : Opens E'} (L : E →L[ℝ] E') (ψ : 𝓓(Ω', ℝ)) (v : F) (y u : E) :
    fderiv ℝ (fun z ↦ ψ (L z) • v) y u = ∂_{L u} ψ (L y) • v := by
  have hψ : DifferentiableAt ℝ ψ (L y) := ψ.contDiff.differentiable (by simp) _
  have hd : HasFDerivAt (fun z ↦ ψ (L z) • v) _ y :=
    (hψ.hasFDerivAt.comp y L.hasFDerivAt).smul_const v
  rw [hd.fderiv, lineDerivOp_apply_eq_fderiv]
  simp

end TestFunction

namespace Distribution

variable [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]

/-- **The Leibniz rule for distributions**: `∂_v (g T) = (∂_v g) T + g ∂_v T`. -/
theorem lineDerivOp_smulLeftCLM (hg : ContDiff ℝ ∞ g) (T : 𝓓'(Ω, F)) (v : E) :
    ∂_{v} (smulLeftCLM Ω F ⊤ g T) =
      smulLeftCLM Ω F ⊤ (fun x ↦ fderiv ℝ g x v) T + smulLeftCLM Ω F ⊤ g (∂_{v} T) := by
  ext φ
  simp only [lineDerivOp_apply_apply, smulLeftCLM_apply_apply, add_apply,
    map_neg, TestFunction.lineDerivOp_smulLeftCLM hg, map_add]
  abel

end Distribution

end

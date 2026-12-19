/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Analysis.Calculus.Morse.Index
import TauCeti.Analysis.Calculus.FDeriv.QuadraticMap
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# A translated quadratic form as a model of a nondegenerate critical point

Let `Q` be a quadratic form on a finite-dimensional real normed space `E`, `a : ℝ` and `z₀ : E`.
The function `z ↦ a + Q (z - z₀)` has the same second derivative at every point, namely the
polar form of `Q`, which is also the derivative `fderiv ℝ Q`. If the bilinear form associated to
`Q` is nondegenerate, `z₀` is a nondegenerate critical point of this function, of Morse index the
negative index `sigNeg Q`.

## Main results

* `QuadraticMap.fderiv_const_add_comp_sub_self`: `z₀` is a critical point.
* `QuadraticMap.fderiv_fderiv_const_add_comp_sub_apply`: the second derivative.
* `QuadraticMap.isNondegenerateCriticalPoint_const_add_comp_sub`: the nondegenerate critical
  point.
* `QuadraticMap.morseIndex_const_add_comp_sub`: its Morse index.
* `TauCeti.fderiv_hessianQuadraticForm_apply`: for `f` of class `C²` at `x`, the derivative of
  the Hessian quadratic form of `f` at `x` is twice the second derivative of `f` at `x`.
* `TauCeti.fderiv_inv_two_smul_hessianQuadraticForm_apply`,
  `TauCeti.IsNondegenerateCriticalPoint.associated_inv_two_smul_hessianQuadraticForm_nondegenerate`,
  `TauCeti.sigNeg_inv_two_smul_hessianQuadraticForm`: conversely, half the Hessian quadratic form
  of `f` at a nondegenerate critical point `x` is such a model of `f` at `x`: its derivative is the
  second derivative of `f` at `x`, its associated bilinear form is nondegenerate, and its negative
  index is the Morse index of `f` at `x`.
-/

public section

open TauCeti

namespace QuadraticMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The second derivative of `z ↦ a + Q (z - z₀)` at any point, applied to `v`, is the derivative
of `Q` at `v`, that is, `polar Q v`. -/
theorem fderiv_fderiv_const_add_comp_sub_apply (Q : QuadraticForm ℝ E) (a : ℝ) (z₀ z v : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ a + Q (y - z₀)) z v = fderiv ℝ Q v := by
  have h : fderiv ℝ (fun y ↦ a + Q (y - z₀)) = fun y ↦ fderiv ℝ Q (y - z₀) := by
    funext y
    rw [fderiv_const_add, fderiv_comp_sub]
  ext w
  rw [h, fderiv_comp_sub, Q.fderiv_fderiv_apply, Q.fderiv_apply]

/-- The function `z ↦ a + Q (z - z₀)` has a critical point at `z₀`. -/
theorem fderiv_const_add_comp_sub_self (Q : QuadraticForm ℝ E) (a : ℝ) (z₀ : E) :
    fderiv ℝ (fun z ↦ a + Q (z - z₀)) z₀ = 0 := by
  rw [fderiv_const_add, fderiv_comp_sub, sub_self, Q.fderiv_at_zero]

/-- If the bilinear form associated to `Q` is nondegenerate, then `z ↦ a + Q (z - z₀)` has a
nondegenerate critical point at `z₀`. -/
theorem isNondegenerateCriticalPoint_const_add_comp_sub {Q : QuadraticForm ℝ E}
    (hQ : (associated Q).Nondegenerate) (a : ℝ) (z₀ : E) :
    IsNondegenerateCriticalPoint (fun z ↦ a + Q (z - z₀)) z₀ := by
  refine isNondegenerateCriticalPoint_iff_separatingLeft.2 ⟨?_, ?_, fun v hv ↦ ?_⟩
  · exact (contDiff_const.add (Q.contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt
  · exact Q.fderiv_const_add_comp_sub_self a z₀
  · refine (nondegenerate_polar_iff.2 (nondegenerate_associated_iff.1 hQ)).1 v fun w ↦ ?_
    simpa [fderiv_fderiv_const_add_comp_sub_apply, Q.fderiv_apply] using hv w

/-- The Morse index of `z ↦ a + Q (z - z₀)` at `z₀` is the negative index of `Q`. -/
theorem morseIndex_const_add_comp_sub (Q : QuadraticForm ℝ E) (a : ℝ) (z₀ : E) :
    morseIndex (fun z ↦ a + Q (z - z₀)) z₀ = sigNeg Q := by
  have h : hessianQuadraticForm (fun z ↦ a + Q (z - z₀)) z₀ = (2 : ℝ) • Q := by
    ext v
    rw [hessianQuadraticForm_apply, fderiv_fderiv_const_add_comp_sub_apply, Q.fderiv_apply,
      polar_self, smul_apply, two_nsmul, two_smul]
  rw [morseIndex_def, h, QuadraticForm.sigNeg_smul_of_pos _ two_pos]

end QuadraticMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

/-- For `f` of class `C²` at `x`, the derivative at `z` of the Hessian quadratic form of `f` at
`x` is twice the second derivative `D²f(x) z`. -/
theorem fderiv_hessianQuadraticForm_apply [FiniteDimensional ℝ E] (hf : ContDiffAt ℝ 2 f x)
    (z : E) :
    fderiv ℝ (hessianQuadraticForm f x) z = (2 : ℝ) • fderiv ℝ (fderiv ℝ f) x z := by
  ext w
  have hsymm := hf.isSymmSndFDerivAt (by simp) w z
  simp [QuadraticMap.fderiv_apply, QuadraticMap.polar, hessianQuadraticForm_apply, hsymm]
  ring

/-- For `f` of class `C²` at `x`, the derivative at `z` of half the Hessian quadratic form of `f`
at `x` is the second derivative `D²f(x) z`. -/
theorem fderiv_inv_two_smul_hessianQuadraticForm_apply [FiniteDimensional ℝ E]
    (hf : ContDiffAt ℝ 2 f x) (z : E) :
    fderiv ℝ ((2⁻¹ : ℝ) • hessianQuadraticForm f x) z = fderiv ℝ (fderiv ℝ f) x z := by
  ext w
  rw [QuadraticMap.fderiv_apply, FunLike.coe_smul, QuadraticMap.polar_smul,
    ← QuadraticMap.fderiv_apply, fderiv_hessianQuadraticForm_apply hf]
  simp

/-- At a nondegenerate critical point, the bilinear form associated to half the Hessian quadratic
form is nondegenerate. -/
theorem IsNondegenerateCriticalPoint.associated_inv_two_smul_hessianQuadraticForm_nondegenerate
    (h : IsNondegenerateCriticalPoint f x) :
    (QuadraticMap.associated ((2⁻¹ : ℝ) • hessianQuadraticForm f x)).Nondegenerate :=
  QuadraticMap.nondegenerate_associated_iff.2
    ((QuadraticMap.nondegenerate_smul_iff (by norm_num) _).2 h.hessianQuadraticForm_nondegenerate)

/-- The negative index of half the Hessian quadratic form of `f` at `x` is the Morse index of `f`
at `x`. -/
theorem sigNeg_inv_two_smul_hessianQuadraticForm :
    sigNeg ((2⁻¹ : ℝ) • hessianQuadraticForm f x) = morseIndex f x := by
  rw [QuadraticForm.sigNeg_smul_of_pos _ (by norm_num), morseIndex_def]

end TauCeti

end

/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.QuadraticLeviForm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Analysis.Calculus.FDeriv.LogNormSq

/-!
# Nondegeneracy of holomorphic quadratic models

For a continuous complex bilinear form `q` on a finite-dimensional complex normed space `V`,
this file shows that the origin is a nondegenerate critical point of `z ↦ Re (q z z)` as soon as
the polarization `q.flip + q` is injective. It complements Tau Ceti's
`ContinuousLinearMap.morseIndex_re_apply_self_of_ker_eq_bot`, which computes the Morse index of
that critical point, and its proof uses Tau Ceti's
`ContinuousLinearMap.radical_hessianQuadraticForm_re_apply_self`.

On a complex inner product space, adding a real multiple of the squared norm changes the radical
of the Hessian: for `z ↦ a ‖z‖ ^ 2 + Re (q z z)` it consists of the `v` whose functional
`(q.flip + q) v` is `-2 a ⟪v, ·⟫`. The same computation, with the Hessian
`v ↦ 2 c ‖v‖ ^ 2 - 2 Re (q v v / w)` at the origin, decides when the origin is a nondegenerate
critical point of `z ↦ -log ‖w + q z z‖ + c ‖z‖ ^ 2` for `w ≠ 0`. That Hessian comes from the
second derivative of `log ‖F‖²` (`SymplecticGeometry.fderiv_fderiv_log_norm_sq_apply`), since
`z ↦ w + q z z` is critical at the origin; the radical is computed as in
`ContinuousLinearMap.radical_hessianQuadraticForm_re_apply_self`, testing against `u` and `I • u`.

## Main results

* `ContinuousLinearMap.isNondegenerateCriticalPoint_re_apply_self_of_ker_eq_bot`: if
  `q.flip + q` is injective, then `0` is a nondegenerate critical point of `z ↦ Re (q z z)`.
* `ContinuousLinearMap.mem_radical_hessianQuadraticForm_mul_norm_sq_add_re_apply_self_iff`: the
  radical of the Hessian of `z ↦ a ‖z‖ ^ 2 + Re (q z z)`.
* `ContinuousLinearMap.hessianQuadraticForm_neg_log_norm_add_apply_self_add_mul_norm_sq`: the
  Hessian of `z ↦ -log ‖w + q z z‖ + c ‖z‖ ^ 2` at the origin.
* `isNondegenerateCriticalPoint_neg_log_norm_add_apply_self_add_mul_norm_sq_iff`, also in
  `ContinuousLinearMap`: the origin is a nondegenerate critical point of that function exactly
  when no `v ≠ 0` has `(q.flip + q) v = 2 c w ⟪v, ·⟫`.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Complex TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- If the polarization `q.flip + q` of a continuous complex bilinear form `q` on a
finite-dimensional complex space is injective, then the origin is a nondegenerate critical point
of the real part `z ↦ Re (q z z)` of the holomorphic quadratic form. -/
theorem isNondegenerateCriticalPoint_re_apply_self_of_ker_eq_bot (q : V →L[ℂ] V →L[ℂ] ℂ)
    (hq : LinearMap.ker (q.flip + q).toLinearMap = ⊥) :
    IsNondegenerateCriticalPoint (fun z ↦ (q z z).re) 0 := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate.2
    ⟨(Complex.reCLM.contDiff.comp (q.contDiff_apply_self.restrict_scalars ℝ)).contDiffAt, ?_, ?_⟩
  · have h := Complex.reCLM.hasFDerivAt.comp (0 : V)
      ((q.hasFDerivAt_apply_self 0).restrictScalars ℝ)
    simpa [Function.comp_def] using h.fderiv
  · rw [QuadraticMap.nondegenerate_iff_radical_eq_bot,
      q.radical_hessianQuadraticForm_re_apply_self, hq, Submodule.restrictScalars_bot]

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `w ≠ 0`, the function `z ↦ -log ‖w + q z z‖` is `C²` at the origin. -/
theorem contDiffAt_neg_log_norm_add_apply_self (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (fun z ↦ -Real.log ‖w + q z z‖) 0 := by
  have hF : ContDiffAt ℝ 2 (fun z : E ↦ w + q z z) 0 :=
    contDiffAt_const.add (q.contDiff_apply_self.restrict_scalars ℝ).contDiffAt
  have hF0 : w + q 0 0 ≠ 0 := by simpa using hw
  exact (ContDiffAt.log (hF.norm ℝ hF0) (norm_ne_zero_iff.2 hF0)).neg

/-- For `w ≠ 0`, the origin is a critical point of `z ↦ -log ‖w + q z z‖`. -/
theorem fderiv_neg_log_norm_add_apply_self (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ} (hw : w ≠ 0) :
    fderiv ℝ (fun z ↦ -Real.log ‖w + q z z‖) 0 = 0 := by
  have hF : HasFDerivAt (fun z : E ↦ w + q z z) (0 : E →L[ℝ] ℂ) 0 := by
    simpa using ((q.hasFDerivAt_apply_self 0).restrictScalars ℝ).const_add w
  have hF0 : w + q 0 0 ≠ 0 := by simpa using hw
  have hg : DifferentiableAt ℝ (fun y : ℂ ↦ -Real.log ‖y‖) (w + q 0 0) :=
    (ContDiffAt.log (contDiffAt_id.norm ℝ hF0) (norm_ne_zero_iff.2 hF0)).neg.differentiableAt
      one_ne_zero
  simpa [Function.comp_def] using (hg.hasFDerivAt.comp (0 : E) hF).fderiv

/-- For `w ≠ 0`, the Hessian at the origin of `z ↦ -log ‖w + q z z‖` is
`v ↦ -2 Re (q v v / w)`. -/
theorem hessianQuadraticForm_neg_log_norm_add_apply_self (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ}
    (hw : w ≠ 0) (v : E) :
    hessianQuadraticForm (fun z ↦ -Real.log ‖w + q z z‖) 0 v = -2 * (q v v / w).re := by
  set qR := q.bilinearRestrictScalars ℝ ℝ
  set F : E → ℂ := fun z ↦ w + qR z z
  have hF : ContDiffAt ℝ 2 F 0 := (contDiffAt_const.add qR.contDiff_apply_self.contDiffAt)
  have hF0 : F 0 ≠ 0 := by simpa [F] using hw
  have hdF : fderiv ℝ F 0 = 0 := by simp [F, qR.fderiv_apply_self]
  have hd2F : fderiv ℝ (fderiv ℝ F) 0 = qR.flip + qR := by
    rw [show fderiv ℝ F = fderiv ℝ fun z ↦ qR z z from funext fun z ↦ fderiv_const_add w,
      qR.fderiv_fderiv_apply_self]
  have heq : (fun z ↦ -Real.log ‖w + q z z‖) =
      (-(1 / 2) : ℝ) • fun z ↦ Real.log (‖F z‖ ^ 2) := by
    funext z
    simp [F, qR, Real.log_pow]
  rw [heq, hessianQuadraticForm_smul, smul_apply, hessianQuadraticForm_apply,
    SymplecticGeometry.fderiv_fderiv_log_norm_sq_apply hF hF0, hdF, hd2F]
  simp only [F, qR, zero_apply, inner_zero_left, mul_zero, zero_mul, zero_div, add_zero,
    sub_zero, map_zero, smul_eq_mul, add_apply, flip_apply, bilinearRestrictScalars_apply,
    ContinuousLinearMap.coe_restrictScalars',
    Complex.inner, div_re, Complex.sq_norm, mul_re, conj_re, conj_im, add_re, add_im, zero_re]
  ring

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A vector `v` lies in the radical of the Hessian of `z ↦ a ‖z‖ ^ 2 + Re (q z z)` exactly when
the complex linear functional `(q.flip + q) v` is `-2 a` times the inner product with `v`. -/
theorem mem_radical_hessianQuadraticForm_mul_norm_sq_add_re_apply_self_iff
    (q : E →L[ℂ] E →L[ℂ] ℂ) (a : ℝ) (x v : E) :
    v ∈ (hessianQuadraticForm (fun z ↦ a * ‖z‖ ^ 2 + (q z z).re) x).radical ↔
      ∀ u, (q.flip + q) v u = -(2 * a) * ⟪v, u⟫_ℂ := by
  have hpolar (u : E) :
      QuadraticMap.polar (hessianQuadraticForm (fun z ↦ a * ‖z‖ ^ 2 + (q z z).re) x) v u =
        2 * (2 * a * (⟪v, u⟫_ℂ).re + ((q.flip + q) v u).re) := by
    simp only [QuadraticMap.polar, q.hessianQuadraticForm_mul_norm_sq_add_re_apply_self,
      norm_add_sq (𝕜 := ℂ), map_add, add_apply, flip_apply, add_re, RCLike.re_to_complex]
    ring
  rw [QuadraticMap.radical_eq_ker_polarBilin, LinearMap.mem_ker, LinearMap.ext_iff]
  simp only [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply, hpolar]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have h1 := h u
    have h2 := h (I • u)
    simp only [map_smul, inner_smul_right, smul_eq_mul, mul_re, I_re, I_im] at h1 h2
    generalize (q.flip + q) v u = p at h1 h2
    apply Complex.ext <;> simp <;> linarith
  · rw [h u]
    simp

/-- For `w ≠ 0` and real `c`, the origin is a critical point of
`z ↦ -log ‖w + q z z‖ + c ‖z‖ ^ 2`. -/
theorem fderiv_neg_log_norm_add_apply_self_add_mul_norm_sq (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ}
    (hw : w ≠ 0) (c : ℝ) :
    fderiv ℝ (fun z ↦ -Real.log ‖w + q z z‖ + c * ‖z‖ ^ 2) 0 = 0 := by
  have hn : DifferentiableAt ℝ (fun z : E ↦ c * ‖z‖ ^ 2) 0 :=
    (contDiffAt_const.mul (contDiff_norm_sq ℂ).contDiffAt).differentiableAt two_ne_zero
  rw [fderiv_fun_add ((contDiffAt_neg_log_norm_add_apply_self q hw).differentiableAt
    two_ne_zero) hn, fderiv_neg_log_norm_add_apply_self q hw, zero_add]
  -- The real inner product of `E` is not a global instance; it is only needed to take this
  -- derivative.
  let := InnerProductSpace.complexToReal (G := E)
  simpa using ((hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt.const_mul c).fderiv

/-- For `w ≠ 0` and a continuous complex bilinear form `q`, the Hessian at the origin of
`z ↦ -log ‖w + q z z‖ + c ‖z‖ ^ 2` is `v ↦ 2 c ‖v‖ ^ 2 - 2 Re (q v v / w)`. -/
theorem hessianQuadraticForm_neg_log_norm_add_apply_self_add_mul_norm_sq
    (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ} (hw : w ≠ 0) (c : ℝ) (v : E) :
    hessianQuadraticForm (fun z ↦ -Real.log ‖w + q z z‖ + c * ‖z‖ ^ 2) 0 v =
      2 * c * ‖v‖ ^ 2 - 2 * (q v v / w).re := by
  have hf := contDiffAt_neg_log_norm_add_apply_self q hw
  have hn : ContDiffAt ℝ 2 (c • fun z : E ↦ ‖z‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℂ).const_smul c).contDiffAt
  have h := congr($(hessianQuadraticForm_add hf hn) v)
  simp only [Pi.add_def, Pi.smul_apply, smul_eq_mul] at h
  rw [h, _root_.add_apply, hessianQuadraticForm_neg_log_norm_add_apply_self q hw,
    hessianQuadraticForm_smul, _root_.smul_apply, hessianQuadraticForm_norm_sq_complex, smul_eq_mul]
  ring

/-- **Nondegeneracy of a logarithmic quadratic model.** On a finite-dimensional complex inner
product space, let `q` be a continuous complex bilinear form, `w ≠ 0` and `c` real. The origin is a
nondegenerate critical point of `z ↦ -log ‖w + q z z‖ + c ‖z‖ ^ 2` if and only if the only `v` with
`(q.flip + q) v u = 2 c w ⟪v, u⟫` for all `u` is `v = 0`.

On `EuclideanSpace ℂ ι`, with `q z z = Q(z, z) / 2` for a symmetric matrix `Q`, this condition
says that the real linear map `v ↦ Q v - 2 c w conj v` is injective. -/
theorem isNondegenerateCriticalPoint_neg_log_norm_add_apply_self_add_mul_norm_sq_iff
    [FiniteDimensional ℂ E] (q : E →L[ℂ] E →L[ℂ] ℂ) {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    IsNondegenerateCriticalPoint (fun z ↦ -Real.log ‖w + q z z‖ + c * ‖z‖ ^ 2) 0 ↔
      ∀ v, (∀ u, (q.flip + q) v u = 2 * c * w * ⟪v, u⟫_ℂ) → v = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hf := contDiffAt_neg_log_norm_add_apply_self q hw
  have hn : ContDiffAt ℝ 2 (fun z : E ↦ c * ‖z‖ ^ 2) 0 :=
    (contDiffAt_const.mul (contDiff_norm_sq ℂ).contDiffAt)
  have hH : hessianQuadraticForm (fun z ↦ -Real.log ‖w + q z z‖ + c * ‖z‖ ^ 2) 0 =
      hessianQuadraticForm (fun z ↦ c * ‖z‖ ^ 2 + (((-w⁻¹) • q) z z).re) 0 := by
    ext v
    rw [hessianQuadraticForm_neg_log_norm_add_apply_self_add_mul_norm_sq q hw,
      ((-w⁻¹) • q).hessianQuadraticForm_mul_norm_sq_add_re_apply_self]
    simp [div_eq_inv_mul]
    ring
  rw [isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate, hH,
    QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
  simp only [mem_radical_hessianQuadraticForm_mul_norm_sq_add_re_apply_self_iff]
  have hq (v u : E) : (((-w⁻¹) • q).flip + (-w⁻¹) • q) v u = -(2 * c) * ⟪v, u⟫_ℂ ↔
      (q.flip + q) v u = 2 * c * w * ⟪v, u⟫_ℂ := by
    simp only [add_apply, flip_apply, smul_apply, smul_eq_mul]
    rw [← mul_add, neg_mul, neg_mul, neg_inj, inv_mul_eq_iff_eq_mul₀ hw]
    constructor <;> intro h <;> linear_combination h
  simp only [hq, and_iff_right (hf.add hn),
    and_iff_right (fderiv_neg_log_norm_add_apply_self_add_mul_norm_sq q hw c)]

end ContinuousLinearMap

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# The Levi form of `log (‖z‖² + C)` on a complex inner product space

This file is a part of Tau Ceti's file `TauCeti/Analysis/Complex/LogOneAddNormSq.lean`, as of the
commit `9009b90c7d5b84145cd092ea155903bc3996c454` of Tau Ceti's main branch. The version of Tau
Ceti that this library is pinned to, `cfcbe3fbcc2f79cbc65825f61a23f7f969c61212`, has that file but
not these two declarations. It contains:

* `TauCeti.leviForm_log_norm_sq_add_apply`: the Levi form of `log (‖z‖² + C)` on a complex inner
  product space, in closed form, at a point `x` with `‖x‖² + C ≠ 0`;
* `TauCeti.re_leviForm_log_norm_sq_add_nonneg`: for `C ≥ 0` the diagonal of that Levi form has
  nonnegative real part, so the function is plurisubharmonic where it is smooth.

Both are stated under their Tau Ceti names and namespace, with Tau Ceti's statements, proofs and
docstrings. The changes are these: the rest of Tau Ceti's file, which the library takes from Tau
Ceti, is left out, with the paragraphs of its module docstring about it and its imports and
`open` line, which these declarations do not need. Tau Ceti's file has no `## References`
section.
-/

public section

namespace TauCeti

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **The Levi form of `log (‖z‖² + C)`** on a complex inner product space, at a point `x` with
`‖x‖² + C ≠ 0`: `L_x(v, w) = ⟪v, w⟫ / (‖x‖² + C) - ⟪v, x⟫ ⟪x, w⟫ / (‖x‖² + C)²`. -/
theorem leviForm_log_norm_sq_add_apply {C : ℝ} {x : E} (hx : ‖x‖ ^ 2 + C ≠ 0) (v w : E) :
    leviForm (fun z : E ↦ Real.log (‖z‖ ^ 2 + C)) x v w =
      inner ℂ v w / (‖x‖ ^ 2 + C : ℂ) - inner ℂ v x * inner ℂ x w / (‖x‖ ^ 2 + C : ℂ) ^ 2 := by
  have h := leviForm_scalar_comp_apply (f := fun z : E ↦ ‖z‖ ^ 2) (x := x)
    (φ := fun t ↦ Real.log (t + C)) ((contDiffAt_id.add contDiffAt_const).log hx)
    (contDiff_norm_sq ℂ).contDiffAt v w
  simp only [Function.comp_def] at h
  rw [h, leviForm_norm_sq]
  simp only [deriv_comp_add_const, Real.deriv_log, iteratedDeriv_comp_add_const,
    Real.iteratedDeriv_log one_le_two]
  simp [extendRCLike_fderiv_norm_sq, inner_conj_symm, map_ofNat]
  ring

/-- For `C ≥ 0`, the function `log (‖z‖² + C)` on a complex inner product space is plurisubharmonic
where it is smooth: the diagonal of its Levi form is nonnegative at every `x` with
`‖x‖² + C ≠ 0`. -/
theorem re_leviForm_log_norm_sq_add_nonneg {C : ℝ} (hC : 0 ≤ C) {x : E} (hx : ‖x‖ ^ 2 + C ≠ 0)
    (v : E) :
    0 ≤ (leviForm (fun z : E ↦ Real.log (‖z‖ ^ 2 + C)) x v v).re := by
  have hval : (leviForm (fun z : E ↦ Real.log (‖z‖ ^ 2 + C)) x v v).re =
      (‖v‖ ^ 2 * (‖x‖ ^ 2 + C) - ‖(inner ℂ x v : ℂ)‖ ^ 2) / (‖x‖ ^ 2 + C) ^ 2 := by
    have hvx : (inner ℂ v x * inner ℂ x v : ℂ) = ((‖(inner ℂ x v : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm v x, Complex.conj_mul', Complex.ofReal_pow]
    have hvv : (inner ℂ v v : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp
    rw [leviForm_log_norm_sq_add_apply hx, hvx, hvv]
    norm_cast
    field_simp
  rw [hval]
  have hcs : ‖(inner ℂ x v : ℂ)‖ ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x v) 2
  exact div_nonneg (by nlinarith [mul_nonneg (sq_nonneg ‖v‖) hC]) (by positivity)

end InnerProductSpace

end TauCeti

end

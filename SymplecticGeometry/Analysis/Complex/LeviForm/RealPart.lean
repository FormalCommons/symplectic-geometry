/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic

/-!
# The real part of the Levi form as a continuous bilinear form

Tau Ceti records the imaginary part of the Levi form as a continuous real bilinear form, through
`ContinuousLinearMap.imLeviFormL` and `TauCeti.imLeviFormCLM`. This file does the same for the
real part.

* `ContinuousLinearMap.reLeviFormL V`: the continuous linear map sending a continuous real
  bilinear form `B` on a complex normed space `V` to `(v, w) ↦ (B v w + B (I • v) (I • w)) / 4`,
  `Re` of the Levi form `L_B` of `B` (`ContinuousLinearMap.reLeviFormL_apply`). Its value has
  norm at most `‖B‖ / 2` (`ContinuousLinearMap.norm_reLeviFormL_apply_le`).
* `TauCeti.reLeviFormCLM f x`: `Re L_f(x)`, for `f : V → ℝ`, as a
  continuous real bilinear form (`TauCeti.reLeviFormCLM_apply`). On an open set where `f` is of
  class `C^(n+2)`, it is of class `Cⁿ` in the point (`TauCeti.contDiffOn_reLeviFormCLM`), and its
  change between two points is at most half that of the second derivative
  (`TauCeti.norm_reLeviFormCLM_sub_le`).

The definitions and the continuity argument follow Tau Ceti's `ContinuousLinearMap.imLeviFormL`
and `TauCeti.imLeviFormCLM`, and the smoothness that of `TauCeti.continuousOn_imLeviFormCLM`.
-/

public section

open Complex

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (V) in
/-- `Re L_B`, for a continuous real bilinear form `B`, as a continuous linear
map of `B`: it sends `B` to `(v, w) ↦ (B v w + B (I • v) (I • w)) / 4`. -/
noncomputable def _root_.ContinuousLinearMap.reLeviFormL :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ where
  toFun B := (4 : ℝ)⁻¹ • (B + ((B.comp (ContinuousLinearMap.lsmul ℝ ℂ I)).flip.comp
    (ContinuousLinearMap.lsmul ℝ ℂ I)).flip)
  map_add' B C := by
    ext v w
    simp
    ring
  map_smul' r B := by
    ext v w
    simp
    ring
  cont := by
    have hflip := (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous
    exact (continuous_id.add (hflip.comp ((hflip.comp (continuous_id.clm_comp
      continuous_const)).clm_comp continuous_const))).const_smul (4 : ℝ)⁻¹

/-- `Re L_B` in terms of composition with `I • ·` in both
arguments. -/
theorem _root_.ContinuousLinearMap.reLeviFormL_def (B : V →L[ℝ] V →L[ℝ] ℝ) :
    ContinuousLinearMap.reLeviFormL V B =
      (4 : ℝ)⁻¹ • (B + ((B.comp (ContinuousLinearMap.lsmul ℝ ℂ I)).flip.comp
        (ContinuousLinearMap.lsmul ℝ ℂ I)).flip) :=
  (rfl)

/-- The bilinear form `ContinuousLinearMap.reLeviFormL V B` is `Re L_B`, with `L_B` the Levi
form of `B`. -/
@[simp]
theorem _root_.ContinuousLinearMap.reLeviFormL_apply (B : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) :
    ContinuousLinearMap.reLeviFormL V B v w = (B.toBilinForm.leviForm v w).re := by
  rw [ContinuousLinearMap.reLeviFormL_def]
  simp [div_eq_inv_mul]
  ring

/-- `Re L_B` has norm at most `‖B‖ / 2`, since `I • ·` is an
isometry. -/
theorem _root_.ContinuousLinearMap.norm_reLeviFormL_apply_le (B : V →L[ℝ] V →L[ℝ] ℝ) :
    ‖ContinuousLinearMap.reLeviFormL V B‖ ≤ ‖B‖ / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  rw [ContinuousLinearMap.reLeviFormL_apply, LinearMap.BilinForm.re_leviForm_apply]
  have h₁ := B.le_opNorm₂ v w
  have h₂ := B.le_opNorm₂ (I • v) (I • w)
  simp only [ContinuousLinearMap.toBilinForm_apply, norm_smul, norm_I, one_mul] at h₁ h₂ ⊢
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc |B v w + B (I • v) (I • w)| / 4 ≤ (|B v w| + |B (I • v) (I • w)|) / 4 := by
        gcongr; exact abs_add_le _ _
    _ ≤ ‖B‖ / 2 * ‖v‖ * ‖w‖ := by
        rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
        linarith

/-- The real part `(v, w) ↦ Re L_f(x)(v, w)` of the Levi form of `f : V → ℝ` at `x`, as a
continuous real bilinear form: `(D²f(v, w) + D²f(I • v, I • w)) / 4`. -/
noncomputable def reLeviFormCLM (f : V → ℝ) (x : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  ContinuousLinearMap.reLeviFormL V (fderiv ℝ (fderiv ℝ f) x)

/-- `TauCeti.reLeviFormCLM f x` is `ContinuousLinearMap.reLeviFormL` of the second derivative. -/
theorem reLeviFormCLM_def (f : V → ℝ) (x : V) :
    reLeviFormCLM f x = ContinuousLinearMap.reLeviFormL V (fderiv ℝ (fderiv ℝ f) x) :=
  (rfl)

/-- The bilinear form `TauCeti.reLeviFormCLM f x` is the real part of the Levi form. -/
@[simp]
theorem reLeviFormCLM_apply (f : V → ℝ) (x v w : V) :
    reLeviFormCLM f x v w = (leviForm f x v w).re := by
  rw [reLeviFormCLM_def, ContinuousLinearMap.reLeviFormL_apply, leviForm_def]

/-- On an open set where `f` is of class `C^(n+2)`, the real part of its Levi form is of class
`Cⁿ` as a function of the point. -/
theorem contDiffOn_reLeviFormCLM {f : V → ℝ} {s : Set V} (hs : IsOpen s) {n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ (n + 2) f s) : ContDiffOn ℝ n (reLeviFormCLM f) s := by
  have h₁ : ContDiffOn ℝ (n + 1) (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (by rw [add_assoc]; norm_num)
  -- `reLeviFormL V` is passed as `g`: its module instances unify with those of
  -- `ContinuousLinearMap.contDiff` only in this form.
  exact ContDiff.comp_contDiffOn (g := ContinuousLinearMap.reLeviFormL V)
    (ContinuousLinearMap.contDiff _) (h₁.fderiv_of_isOpen hs le_rfl)

/-- `Re L_f` changes between two points by at most half the change
of the second derivative of `f`. -/
theorem norm_reLeviFormCLM_sub_le (f : V → ℝ) (x y : V) :
    ‖reLeviFormCLM f x - reLeviFormCLM f y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ / 2 := by
  rw [reLeviFormCLM_def, reLeviFormCLM_def, ← map_sub (ContinuousLinearMap.reLeviFormL V)]
  exact ContinuousLinearMap.norm_reLeviFormL_apply_le _

end TauCeti

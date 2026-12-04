/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# The derivative of the normalization

In a real inner product space, `NormedSpace.normalize y = ‖y‖⁻¹ • y` sends each `y ≠ 0` to the
unit sphere. Its derivative `dn` at `x ≠ 0` vanishes on no nonzero vector orthogonal to `x`;
more precisely, a vector `v ⊥ x` with `dn v` a multiple of `x` is zero
(`NormedSpace.eq_zero_of_hasFDerivAt_normalize_of_inner_eq_zero_of_mem_span_singleton`). Since
`‖normalize y‖` is constant near `x`, `dn v` is orthogonal to `normalize x` (Tau Ceti's
`IsLocalExtr.inner_fderiv_eq_zero`), hence zero when it is a multiple of `x`; and
differentiating `‖y‖ • normalize y = y` shows that `v` is then a multiple of `x`.
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Let `dn` be the derivative of `normalize` at `x ≠ 0`. A vector `v` orthogonal to `x` with
`dn v` in the line `ℝ ∙ x` is zero. -/
theorem eq_zero_of_hasFDerivAt_normalize_of_inner_eq_zero_of_mem_span_singleton {x : F}
    (hx : x ≠ 0) {dn : F →L[ℝ] F} (hnD : HasFDerivAt normalize dn x) {v : F}
    (hv : ⟪x, v⟫_ℝ = 0) (hdn : dn v ∈ ℝ ∙ x) : v = 0 := by
  -- `normalize` takes values in the unit sphere, so `dn v ⊥ normalize x`, hence `dn v = 0`.
  have hperp : ⟪normalize x, dn v⟫_ℝ = 0 :=
    hnD.fderiv ▸ IsLocalExtr.inner_fderiv_eq_zero ((isLocalExtr_const (b := (1 : ℝ))).congr
      (Filter.mem_of_superset (isOpen_ne.mem_nhds hx) fun _ hy ↦ (norm_normalize hy).symm)) v
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hdn
  have hdn0 : dn v = 0 := by
    rw [← ht, real_inner_smul_right, normalize, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hperp
    have ht0 : t = 0 := by simpa [hx] using hperp
    rw [← ht, ht0, zero_smul]
  -- `‖y‖ • normalize y = y`, so `v` is a multiple of `x`, and `v ⊥ x` gives `v = 0`.
  have hid : (fun y : F ↦ ‖y‖ • normalize y) = id := funext norm_smul_normalize
  have hT := congrArg (fun T : F →L[ℝ] F ↦ T v)
    ((((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero).hasFDerivAt.smul hnD).unique
      (hid ▸ hasFDerivAt_id x))
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, hdn0, smul_zero, zero_add] at hT
  refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
  calc ⟪v, v⟫_ℝ = ⟪fderiv ℝ (‖·‖) x v • normalize x, v⟫_ℝ := by rw [hT]
    _ = fderiv ℝ (‖·‖) x v * (‖x‖⁻¹ * ⟪x, v⟫_ℝ) := by
      rw [real_inner_smul_left, normalize, real_inner_smul_left]
    _ = 0 := by rw [hv, mul_zero, mul_zero]

end NormedSpace

end

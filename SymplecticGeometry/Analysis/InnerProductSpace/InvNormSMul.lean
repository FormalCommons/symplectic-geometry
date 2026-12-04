/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
import SymplecticGeometry.Analysis.Normed.Module.InvNormSMul

/-!
# The derivative of the projection to a sphere

In a real inner product space, the map `n y = ρ • ‖y‖⁻¹ • y`, for `0 < ρ`, sends each `y ≠ 0`
to the sphere of radius `ρ`. Its derivative `dn` at `x ≠ 0` vanishes on no nonzero vector
orthogonal to `x`; more precisely, a vector `v ⊥ x` with `dn v` a multiple of `x` is zero
(`HasFDerivAt.eq_zero_of_inner_eq_zero_of_mem_span_singleton`). Since `‖n y‖ ^ 2` is constant,
`dn v` is orthogonal to `n x`, hence zero when it is a multiple of `x`; and differentiating
`‖y‖ • n y = ρ • y` shows that `ρ • v` is then a multiple of `x`.
-/

public section

open Filter
open scoped InnerProductSpace Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Let `dn` be the derivative at `x ≠ 0` of `y ↦ ρ • ‖y‖⁻¹ • y`, with `0 < ρ`. A vector `v`
orthogonal to `x` with `dn v` in the line `ℝ ∙ x` is zero. -/
theorem HasFDerivAt.eq_zero_of_inner_eq_zero_of_mem_span_singleton {ρ : ℝ} (hρ : 0 < ρ)
    {x : F} (hx : x ≠ 0) {dn : F →L[ℝ] F}
    (hnD : HasFDerivAt (fun y : F ↦ ρ • ‖y‖⁻¹ • y) dn x) {v : F} (hv : ⟪x, v⟫_ℝ = 0)
    (hdn : dn v ∈ ℝ ∙ x) : v = 0 := by
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  -- The map takes values in the sphere of radius `ρ`, so `dn v ⊥ x`, hence `dn v = 0`.
  have hperp : ⟪x, dn v⟫_ℝ = 0 := by
    have hconst : (fun y : F ↦ ‖ρ • ‖y‖⁻¹ • y‖ ^ 2) =ᶠ[𝓝 x] fun _ ↦ ρ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [mem_sphere_zero_iff_norm.1 (smul_inv_norm_smul_mem_sphere hρ.le hy)]
    have h := congrArg (fun T ↦ T v)
      (hnD.norm_sq.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hconst))
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, zero_apply, nsmul_eq_mul, Nat.cast_ofNat,
      real_inner_smul_left] at h
    have : 2 * (ρ * (‖x‖⁻¹ * ⟪x, dn v⟫_ℝ)) = 0 := h
    simpa [hρ.ne', hx0] using this
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hdn
  have hdn0 : dn v = 0 := by
    rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq] at hperp
    rw [← ht, (mul_eq_zero.1 hperp).resolve_right (pow_ne_zero 2 hx0), zero_smul]
  -- `‖y‖ • n y = ρ • y`, so `ρ • v` is a multiple of `x`, and `v ⊥ x` gives `v = 0`.
  have hrad : (fun y : F ↦ ‖y‖ • ρ • ‖y‖⁻¹ • y) =ᶠ[𝓝 x] fun y ↦ ρ • y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [smul_comm, smul_smul ‖y‖, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy), one_smul]
  have hT := congrArg (fun T : F →L[ℝ] F ↦ T v)
    (((((contDiffAt_norm ℝ hx).differentiableAt one_ne_zero).hasFDerivAt.smul
      hnD).congr_of_eventuallyEq hrad.symm).unique ((hasFDerivAt_id x).const_smul ρ))
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hdn0, smul_zero,
    zero_add, smul_smul] at hT
  have h3 : ρ * ⟪v, v⟫_ℝ = 0 := by
    rw [← real_inner_smul_left, ← hT, real_inner_smul_left, hv, mul_zero]
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hρ.ne')

end

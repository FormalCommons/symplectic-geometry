/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# The Cauchy–Schwarz inequality against a weight

For a weight `e ≥ 0` and real functions `g`, `h` with `g √e` and `h √e` square-integrable,

`∫ g h e ≤ (∫ g² e)^{1/2} (∫ h² e)^{1/2}`

(`MeasureTheory.integral_mul_mul_le_sqrt_mul_sqrt`). This is the Cauchy–Schwarz inequality in
`L²(e μ)`, written with integrals against `μ`, as weighted `L²` estimates use it. It follows from
`TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq` applied to `g √e` and `h √e`.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The Cauchy–Schwarz inequality against a weight.** If `0 ≤ e` almost everywhere, and
`g √e`, `h √e` are in `L²(μ)`, then `∫ g h e ≤ (∫ g² e)^{1/2} (∫ h² e)^{1/2}`. -/
theorem integral_mul_mul_le_sqrt_mul_sqrt {g h e : α → ℝ} (he : 0 ≤ᵐ[μ] e)
    (hg : MemLp (fun x ↦ g x * √(e x)) 2 μ) (hh : MemLp (fun x ↦ h x * √(e x)) 2 μ) :
    ∫ x, g x * h x * e x ∂μ ≤ √(∫ x, g x ^ 2 * e x ∂μ) * √(∫ x, h x ^ 2 * e x ∂μ) := by
  have hs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hg hh
  have h1 : ∫ x, g x * √(e x) * (h x * √(e x)) ∂μ = ∫ x, g x * h x * e x ∂μ :=
    integral_congr_ae <| by
      filter_upwards [he] with x hx
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hx, mul_assoc]
  have h2 {u : α → ℝ} : ∫ x, (u x * √(e x)) ^ 2 ∂μ = ∫ x, u x ^ 2 * e x ∂μ :=
    integral_congr_ae <| by
      filter_upwards [he] with x hx
      rw [mul_pow, Real.sq_sqrt hx]
  rw [h1, h2, h2] at hs
  have hg0 : 0 ≤ ∫ x, g x ^ 2 * e x ∂μ :=
    integral_nonneg_of_ae <| by
      filter_upwards [he] with x hx
      exact mul_nonneg (sq_nonneg _) hx
  rw [← Real.sqrt_mul hg0]
  exact (le_abs_self _).trans (Real.abs_le_sqrt hs)

end MeasureTheory

end

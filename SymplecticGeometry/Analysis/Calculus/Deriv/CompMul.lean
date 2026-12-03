/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The derivative of the rescaling `x ↦ c f (x / c)`

`deriv_const_mul_comp_div_const`: for `c ≠ 0`, the rescaling `x ↦ c f (x / c)` of a function
`f : 𝕜 → 𝕜` has at `x` the derivative of `f` at `x / c`, for every `f`, differentiable or not.
It follows from Mathlib's `deriv_comp_mul_left` and `deriv_const_mul_field`.

`deriv_const_mul_comp_sub_div_const`: the same for the shifted rescaling
`x ↦ c f ((x - a) / c)`, whose derivative at `x` is that of `f` at `(x - a) / c`, by Mathlib's
`deriv_comp_sub_const`.

`iteratedDeriv_two_const_mul_comp_div_const` and `iteratedDeriv_two_const_mul_comp_sub_div_const`:
the second derivatives of these rescalings at `x` are those of `f` at `x / c` and at
`(x - a) / c`, divided by `c`, by the first two lemmas applied twice. These hold for every `c`:
for `c = 0` both sides are `0`, the rescaling being constant and `/ 0` being `0`.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The derivative at `x` of the rescaling `x ↦ c f (x / c)` of `f` by `c ≠ 0` is the derivative
of `f` at `x / c`, with no differentiability assumption on `f`. -/
theorem deriv_const_mul_comp_div_const {c : 𝕜} (hc : c ≠ 0) (f : 𝕜 → 𝕜) (x : 𝕜) :
    deriv (fun x ↦ c * f (x / c)) x = deriv f (x / c) := by
  simp only [div_eq_inv_mul]
  rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, mul_inv_cancel_left₀ hc]

/-- The derivative at `x` of the shifted rescaling `x ↦ c f ((x - a) / c)` of `f` by `c ≠ 0` is
the derivative of `f` at `(x - a) / c`, with no differentiability assumption on `f`. -/
theorem deriv_const_mul_comp_sub_div_const {c : 𝕜} (hc : c ≠ 0) (f : 𝕜 → 𝕜) (a x : 𝕜) :
    deriv (fun x ↦ c * f ((x - a) / c)) x = deriv f ((x - a) / c) :=
  (deriv_comp_sub_const (f := fun x ↦ c * f (x / c)) a x).trans
    (deriv_const_mul_comp_div_const hc _ _)

/-- The second derivative at `x` of the shifted rescaling `x ↦ c f ((x - a) / c)` of `f` by `c`
is the second derivative of `f` at `(x - a) / c` divided by `c`, for every `c` (both sides are
`0` for `c = 0`), with no differentiability assumption on `f`. -/
theorem iteratedDeriv_two_const_mul_comp_sub_div_const (c : 𝕜) (f : 𝕜 → 𝕜) (a x : 𝕜) :
    iteratedDeriv 2 (fun x ↦ c * f ((x - a) / c)) x = iteratedDeriv 2 f ((x - a) / c) / c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h : deriv (fun x ↦ c * f ((x - a) / c)) =
      fun x ↦ c * (c⁻¹ * deriv f ((x - a) / c)) := by
    ext x
    rw [deriv_const_mul_comp_sub_div_const hc, mul_inv_cancel_left₀ hc]
  rw [iteratedDeriv_succ, iteratedDeriv_one, h,
    deriv_const_mul_comp_sub_div_const hc (fun y ↦ c⁻¹ * deriv f y),
    deriv_const_mul_field', iteratedDeriv_succ, iteratedDeriv_one]
  exact inv_mul_eq_div _ _

/-- The second derivative at `x` of the rescaling `x ↦ c f (x / c)` of `f` by `c` is the second
derivative of `f` at `x / c` divided by `c`, for every `c` (both sides are `0` for `c = 0`), with
no differentiability assumption on `f`. -/
theorem iteratedDeriv_two_const_mul_comp_div_const (c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    iteratedDeriv 2 (fun x ↦ c * f (x / c)) x = iteratedDeriv 2 f (x / c) / c := by
  simpa using iteratedDeriv_two_const_mul_comp_sub_div_const c f 0 x

end

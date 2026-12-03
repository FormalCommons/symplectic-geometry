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
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Calculus.Deriv.Second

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
`(x - a) / c`, divided by `c`. The unshifted one follows from Mathlib's
`iteratedDeriv_const_mul_field` and Tau Ceti's `TauCeti.iteratedDeriv_comp_mul_left`, which
needs no differentiability of `f`, and the shifted one from it by Mathlib's
`iteratedDeriv_comp_sub_const`. These hold for every `c`: for `c = 0` both sides are `0`, the
rescaling being constant and `/ 0` being `0`.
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

/-- The second derivative at `x` of the rescaling `x ↦ c f (x / c)` of `f` by `c` is the second
derivative of `f` at `x / c` divided by `c`, for every `c` (both sides are `0` for `c = 0`), with
no differentiability assumption on `f`. -/
theorem iteratedDeriv_two_const_mul_comp_div_const (c : 𝕜) (f : 𝕜 → 𝕜) (x : 𝕜) :
    iteratedDeriv 2 (fun x ↦ c * f (x / c)) x = iteratedDeriv 2 f (x / c) / c := by
  simp only [div_eq_inv_mul, iteratedDeriv_const_mul_field,
    congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 c⁻¹ f), smul_eq_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · field_simp

/-- The second derivative at `x` of the shifted rescaling `x ↦ c f ((x - a) / c)` of `f` by `c`
is the second derivative of `f` at `(x - a) / c` divided by `c`, for every `c` (both sides are
`0` for `c = 0`), with no differentiability assumption on `f`. -/
theorem iteratedDeriv_two_const_mul_comp_sub_div_const (c : 𝕜) (f : 𝕜 → 𝕜) (a x : 𝕜) :
    iteratedDeriv 2 (fun x ↦ c * f ((x - a) / c)) x = iteratedDeriv 2 f ((x - a) / c) / c := by
  rw [congrFun (iteratedDeriv_comp_sub_const (n := 2) (f := fun y ↦ c * f (y / c)) (s := a)) x,
    iteratedDeriv_two_const_mul_comp_div_const]

end

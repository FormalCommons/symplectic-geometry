/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.LeviForm.Basic

import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp

/-!
# Lower bounds for the Levi form of `φ ∘ f`

For a real function `f` on a complex normed space `V`, `C²` at `x`, and a function `φ` of one
real variable, `C²` at `f x`, write `φ₁ = φ'(f x)`, `φ₂ = φ''(f x)` and
`Q v = Df(x)(v)² + Df(x)(I • v)²`. Tau Ceti's chain rule `TauCeti.leviForm_scalar_comp_apply`
gives, on the diagonal,

`Re L(φ ∘ f)(v, v) = φ₁ Re L f(v, v) + φ₂ / 4 · Q v`

(`TauCeti.re_leviForm_scalar_comp_apply_self`), computed, as in the proof of Tau Ceti's
`TauCeti.le_re_leviForm_scalar_comp_apply_self`, from `TauCeti.re_leviForm_apply` and
`TauCeti.fderiv_fderiv_scalar_comp_apply`. This file reads lower bounds for the Levi form of
`φ ∘ f` off bounds on `f` and `φ`:

* `TauCeti.mul_add_le_re_leviForm_scalar_comp_apply_self`: if `K φ₁ ≤ φ₂`, then
  `φ₁ (Re L f(v, v) + K / 4 · Q v) ≤ Re L(φ ∘ f)(v, v)`. For `K = 0` this is Tau Ceti's
  `TauCeti.le_re_leviForm_scalar_comp_apply_self`.
* `TauCeti.mul_mul_norm_sq_le_re_leviForm_scalar_comp`: if moreover `0 ≤ φ₁` and
  `μ ‖v‖² ≤ Re L f(v, v) + K / 4 · Q v` for all `v`, then `φ₁ μ ‖v‖² ≤ Re L(φ ∘ f)(v, v)`.
* `TauCeti.div_mul_max_norm_le_re_leviForm_scalar_comp`: if also `0 ≤ μ` and `|φ₂| ≤ K' φ₁`,
  the same margin relative to the size of the first two derivatives of `φ ∘ f`:
  `μ / B · max ‖D²(φ ∘ f)(x)‖ ‖D(φ ∘ f)(x)‖ · ‖v‖² ≤ Re L(φ ∘ f)(v, v)`, with
  `B = ‖D²f(x)‖ + K' ‖Df(x)‖² + ‖Df(x)‖`. The maximum is at most `φ₁ B`, by
  `SymplecticGeometry.max_norm_fderiv_fderiv_norm_fderiv_scalar_comp_le`.

Together they are a quantitative form of the statement that a function with positive Levi form
off the complex tangencies of its level becomes strictly plurisubharmonic after composition with
a sufficiently convex increasing function ([CieliebakEliashberg2012], Proposition 3.38).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 3.38.
-/

public section

open Complex

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : ℝ → ℝ} {f : V → ℝ} {x : V}

/-- **The real part of the Levi form of `φ ∘ f` on the diagonal.** For `f` of class `C²` at `x`
and `φ : ℝ → ℝ` of class `C²` at `f x`, the real part of the Levi form of `φ ∘ f` at `x` on `(v, v)`
is `φ'(f x)` times that of `f`, plus `φ''(f x) / 4` times `Df(x)(v)² + Df(x)(I • v)²`. -/
theorem re_leviForm_scalar_comp_apply_self (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) (v : V) :
    (leviForm (φ ∘ f) x v v).re = deriv φ (f x) * (leviForm f x v v).re +
      iteratedDeriv 2 φ (f x) / 4 * (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (I • v) ^ 2) := by
  simp only [re_leviForm_apply, fderiv_fderiv_scalar_comp_apply hφ hf, smul_eq_mul]
  ring

/-- **Post-composition with a function that is convex relative to its slope.** If
`K φ'(f x) ≤ φ''(f x)`, then the real part of the Levi form of `φ ∘ f` at `x` on `(v, v)` is at
least `φ'(f x)` times `Re L f(v, v) + K / 4 · (Df(x)(v)² + Df(x)(I • v)²)`. -/
theorem mul_add_le_re_leviForm_scalar_comp_apply_self (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) {K : ℝ} (hK : K * deriv φ (f x) ≤ iteratedDeriv 2 φ (f x))
    (v : V) :
    deriv φ (f x) * ((leviForm f x v v).re +
        K / 4 * (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (I • v) ^ 2)) ≤
      (leviForm (φ ∘ f) x v v).re := by
  rw [re_leviForm_scalar_comp_apply_self hφ hf]
  have hQ : 0 ≤ fderiv ℝ f x v ^ 2 + fderiv ℝ f x (I • v) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK hQ]

/-- **A margin for the Levi form of `φ ∘ f`.** Let `φ'(f x) ≥ 0` and `K φ'(f x) ≤ φ''(f x)`, and
suppose that `μ ‖v‖² ≤ Re L f(v, v) + K / 4 · (Df(x)(v)² + Df(x)(I • v)²)` for every `v`. Then
`φ'(f x) μ ‖v‖² ≤ Re L(φ ∘ f)(v, v)` for every `v`. -/
theorem mul_mul_norm_sq_le_re_leviForm_scalar_comp (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) {K μ : ℝ} (hφ₁ : 0 ≤ deriv φ (f x))
    (hK : K * deriv φ (f x) ≤ iteratedDeriv 2 φ (f x))
    (hμ : ∀ v : V, μ * ‖v‖ ^ 2 ≤
      (leviForm f x v v).re + K / 4 * (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (I • v) ^ 2))
    (v : V) :
    deriv φ (f x) * μ * ‖v‖ ^ 2 ≤ (leviForm (φ ∘ f) x v v).re := by
  refine le_trans ?_ (mul_add_le_re_leviForm_scalar_comp_apply_self hφ hf hK v)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hμ v) hφ₁

/-- **A margin for the Levi form of `φ ∘ f`, relative to the derivatives of `φ ∘ f`.** Under the
hypotheses of `TauCeti.mul_mul_norm_sq_le_re_leviForm_scalar_comp`, together with `0 ≤ μ` and
`|φ''(f x)| ≤ K' φ'(f x)`, for every `v`,
`μ / B · max ‖D²(φ ∘ f)(x)‖ ‖D(φ ∘ f)(x)‖ · ‖v‖² ≤ Re L(φ ∘ f)(v, v)`, where
`B = ‖D²f(x)‖ + K' ‖Df(x)‖² + ‖Df(x)‖`. When `B ≤ 0` the left side is at most `0`. -/
theorem div_mul_max_norm_le_re_leviForm_scalar_comp (hφ : ContDiffAt ℝ 2 φ (f x))
    (hf : ContDiffAt ℝ 2 f x) {K K' μ : ℝ} (hφ₁ : 0 ≤ deriv φ (f x))
    (hK : K * deriv φ (f x) ≤ iteratedDeriv 2 φ (f x))
    (hμ : ∀ v : V, μ * ‖v‖ ^ 2 ≤
      (leviForm f x v v).re + K / 4 * (fderiv ℝ f x v ^ 2 + fderiv ℝ f x (I • v) ^ 2))
    (hμ₀ : 0 ≤ μ) (hK' : |iteratedDeriv 2 φ (f x)| ≤ K' * deriv φ (f x)) (v : V) :
    μ / (‖fderiv ℝ (fderiv ℝ f) x‖ + K' * ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ f x‖) *
        max ‖fderiv ℝ (fderiv ℝ (φ ∘ f)) x‖ ‖fderiv ℝ (φ ∘ f) x‖ * ‖v‖ ^ 2 ≤
      (leviForm (φ ∘ f) x v v).re := by
  set B := ‖fderiv ℝ (fderiv ℝ f) x‖ + K' * ‖fderiv ℝ f x‖ ^ 2 + ‖fderiv ℝ f x‖
  set m := max ‖fderiv ℝ (fderiv ℝ (φ ∘ f)) x‖ ‖fderiv ℝ (φ ∘ f) x‖
  have hm : m ≤ deriv φ (f x) * B :=
    (SymplecticGeometry.max_norm_fderiv_fderiv_norm_fderiv_scalar_comp_le hφ hf
      (Real.norm_of_nonneg hφ₁).le (b := K' * deriv φ (f x))
      (by rwa [Real.norm_eq_abs])).trans_eq (by ring)
  have hm₀ : 0 ≤ m := by positivity
  refine le_trans ?_ (mul_mul_norm_sq_le_re_leviForm_scalar_comp hφ hf hφ₁ hK hμ v)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rcases le_or_gt B 0 with hB | hB
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hμ₀ hB) hm₀).trans
      (by positivity)
  · calc μ / B * m ≤ μ / B * (deriv φ (f x) * B) := by gcongr
      _ = deriv φ (f x) * μ := by field_simp

end TauCeti

end

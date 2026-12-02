/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The derivative of the smooth transition function

Mathlib's `Real.smoothTransition` is `0` on `(-∞, 0]`, `1` on `[1, ∞)`, and the quotient
`f x / (f x + f (1 - x))` in between, with `f = expNegInvGlue`. Tau Ceti shows that its derivative
vanishes outside `[0, 1]`. By the quotient rule, with `τ = Real.smoothTransition`, this file
shows `τ' = τ (1 - τ) (x⁻² + (1 - x)⁻²)` (`Real.smoothTransition.deriv_eq_mul_one_sub_mul`).
Hence the derivative is positive on the open interval `(0, 1)` (`Real.smoothTransition.deriv_pos`),
and that of the rescaled transition `x ↦ τ((x - p) / (q - p))` on `(p, q)`
(`Real.smoothTransition.deriv_comp_sub_div_pos`),
and `8 τ (1 - τ) ≤ τ'`, since `x⁻² + (1 - x)⁻² ≥ 8` on `(0, 1)`
(`Real.smoothTransition.eight_mul_mul_one_sub_le_deriv`). In the other direction `τ' ≤ 2`, with
equality at `1 / 2` (`Real.smoothTransition.deriv_le_two`): on `(0, 1)` the two values of
`expNegInvGlue` in `τ` are `m e^d` and `m e^{-d}`, with `d = ((1 - x)⁻¹ - x⁻¹) / 2`, so that
`τ (1 - τ) = 1 / (4 cosh² d)`, and `cosh² d = 1 + sinh² d ≥ 1 + d²` (`Real.sq_le_sinh_sq`).
Hence `τ x ≤ 2 x` for `x ≥ 0` (`Real.smoothTransition.le_two_mul`), and the reflected rescaled
transition `x ↦ τ((a - x) / L)` has derivative at most `2 / |L|` in absolute value
(`Real.smoothTransition.abs_deriv_comp_const_sub_div_le`).
Since `τ'` vanishes outside `[0, 1]`,
also `|x τ'(x)| ≤ τ'(x)` (`Real.smoothTransition.abs_mul_deriv_le_deriv`), and `x τ''(x)` is bounded
(`Real.smoothTransition.exists_forall_norm_mul_deriv_deriv_le`). Finally, the quantities
`τ'((x - a) / L) / L` and `x τ''((x - a) / L) / L²`, which by the chain rule are the first
derivative and `x` times the second derivative of the cutoff `x ↦ τ ((x - a) / L)` of width `L`,
are small once `L` is large compared with these bounds
(`Real.smoothTransition.abs_deriv_sub_div_le`), so that for every `a` and `0 < ε` both are at most
`ε` everywhere for all large enough `L` (`Real.smoothTransition.eventually_abs_deriv_sub_div_le`).
-/

public section

namespace Real.smoothTransition

/-- The derivative of the smooth transition function `τ` is
`τ(x) (1 - τ(x)) (x⁻² + (1 - x)⁻²)`: on `(0, 1)` this says that the derivative of the logit
`log (τ / (1 - τ))` of `τ` is `x⁻² + (1 - x)⁻²`, and outside `(0, 1)` both sides vanish. -/
theorem deriv_eq_mul_one_sub_mul (x : ℝ) :
    deriv smoothTransition x =
      smoothTransition x * (1 - smoothTransition x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
  have hD := (pos_denom x).ne'
  have hd₂ : HasDerivAt (fun y ↦ expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (expNegInvGlue.hasDerivAt (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hd := (expNegInvGlue.hasDerivAt x).div ((expNegInvGlue.hasDerivAt x).add hd₂) hD
  -- `smoothTransition` is, by definition, the quotient that `hd` differentiates.
  have hτ : smoothTransition = expNegInvGlue / (expNegInvGlue + fun y ↦ expNegInvGlue (1 - y)) :=
    rfl
  rw [hτ, hd.deriv]
  simp only [Pi.div_apply, Pi.add_apply]
  -- Treat the four values as independent, so that `field_simp` clears only the denominator.
  generalize x⁻¹ = u, (1 - x)⁻¹ = v, expNegInvGlue x = a, expNegInvGlue (1 - x) = b at *
  field_simp
  ring

/-- The smooth transition function has positive derivative on the open interval `(0, 1)`. -/
theorem deriv_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) : 0 < deriv smoothTransition x := by
  have := sub_pos.2 (lt_one_of_lt_one h₁)
  have := pos_of_pos h₀
  rw [deriv_eq_mul_one_sub_mul]
  positivity

/-- For `p < q`, the rescaled smooth transition `x ↦ smoothTransition ((x - p) / (q - p))`, which
is `0` on `(-∞, p]` and `1` on `[q, ∞)`, has positive derivative on `(p, q)`. -/
theorem deriv_comp_sub_div_pos {p q x : ℝ} (hx : x ∈ Set.Ioo p q) :
    0 < deriv (fun y ↦ smoothTransition ((y - p) / (q - p))) x := by
  have hpq : 0 < q - p := sub_pos.2 (hx.1.trans hx.2)
  rw [(((hasDerivAt_id' x).sub_const p).div_const (q - p)).smoothTransition.deriv]
  refine mul_pos (deriv_pos (div_pos (sub_pos.2 hx.1) hpq) ?_) (div_pos one_pos hpq)
  exact (div_lt_one hpq).2 (by linarith [hx.2])

/-- The derivative of the smooth transition function `τ` is at least `8 τ (1 - τ)`, since
`x⁻² + (1 - x)⁻² ≥ 8` on `(0, 1)` and `τ (1 - τ)` vanishes outside it. -/
theorem eight_mul_mul_one_sub_le_deriv (x : ℝ) :
    8 * (smoothTransition x * (1 - smoothTransition x)) ≤ deriv smoothTransition x := by
  rw [deriv_eq_mul_one_sub_mul]
  rcases le_or_gt x 0 with hx | hx
  · simp [zero_of_nonpos hx]
  rcases le_or_gt 1 x with hx' | hx'
  · simp [one_of_one_le hx']
  have hp : 0 < x * (1 - x) := mul_pos hx (sub_pos.2 hx')
  have hp' : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * x - 1)]
  have h8 : 8 ≤ x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
    have : x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 - 8 =
        (1 - 4 * (x * (1 - x))) * (1 + 2 * (x * (1 - x))) / (x * (1 - x)) ^ 2 := by
      field_simp [hx.ne', (sub_pos.2 hx').ne']
      ring
    have : 0 ≤ x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 - 8 := by
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    linarith
  rw [mul_comm 8]
  exact mul_le_mul_of_nonneg_left h8
    (mul_nonneg (smoothTransition.nonneg x) (sub_nonneg.2 (smoothTransition.le_one x)))

/-- The square of a real number is at most the square of its hyperbolic sine. -/
theorem _root_.Real.sq_le_sinh_sq (x : ℝ) : x ^ 2 ≤ sinh x ^ 2 := by
  rw [← sq_abs, ← sq_abs (sinh x), abs_sinh]
  exact pow_le_pow_left₀ (abs_nonneg x) (self_le_sinh_iff.2 (abs_nonneg x)) 2

/-- The derivative of the smooth transition function is at most `2`. The bound is sharp: the
derivative is `2` at `1 / 2`. -/
theorem deriv_le_two (x : ℝ) : deriv smoothTransition x ≤ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [deriv_of_nonpos hx]; norm_num
  rcases le_or_gt 1 x with hx' | hx'
  · rw [deriv_of_one_le hx']; norm_num
  have h1x : 0 < 1 - x := sub_pos.2 hx'
  have hP : 4 ≤ x⁻¹ * (1 - x)⁻¹ := by
    rw [← mul_inv, le_inv_comm₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (2 * x - 1)]
  have hsum : x⁻¹ + (1 - x)⁻¹ = x⁻¹ * (1 - x)⁻¹ := by field_simp; ring
  -- `smoothTransition x` is, by definition, this quotient of values of `expNegInvGlue`.
  have hτ : smoothTransition x =
      expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) := rfl
  have ha : expNegInvGlue x = exp (-x⁻¹) := by simp [expNegInvGlue, hx.not_ge]
  have hb : expNegInvGlue (1 - x) = exp (-(1 - x)⁻¹) := by simp [expNegInvGlue, h1x.not_ge]
  rw [deriv_eq_mul_one_sub_mul, hτ, ha, hb]
  generalize x⁻¹ = u, (1 - x)⁻¹ = v at *
  -- Write the two exponentials as `m e^d` and `m e^{-d}`.
  obtain ⟨d, hd⟩ : ∃ d, d = (v - u) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = exp (-(u + v) / 2) := ⟨_, rfl⟩
  have e₁ : exp (-u) = m * exp d := by rw [hm, ← exp_add, hd]; ring_nf
  have e₂ : exp (-v) = m * exp (-d) := by rw [hm, ← exp_add, hd]; ring_nf
  have hm0 : 0 < m := hm ▸ exp_pos _
  have := cosh_pos d
  have hed : exp d * exp (-d) = 1 := by rw [← exp_add]; simp
  have hden : m * exp d + m * exp (-d) = 2 * m * cosh d := by rw [cosh_eq]; ring
  have key : m * exp d / (2 * m * cosh d) * (1 - m * exp d / (2 * m * cosh d)) =
      1 / (4 * cosh d ^ 2) := by
    have h1 : 1 - m * exp d / (2 * m * cosh d) = m * exp (-d) / (2 * m * cosh d) := by
      have hc : exp d + exp (-d) = 2 * cosh d := by rw [cosh_eq]; ring
      field_simp; linarith [hc]
    rw [h1]; field_simp; linear_combination 4 * hed
  rw [e₁, e₂, hden, key, one_div_mul_eq_div, div_le_iff₀ (by positivity), cosh_sq d]
  have hsd2 : ((v - u) / 2) ^ 2 ≤ sinh d ^ 2 := by rw [← hd]; exact sq_le_sinh_sq d
  have hsq : (u + v) ^ 2 = (u * v) ^ 2 := by rw [hsum]
  have h2 := mul_nonneg (sub_nonneg.2 hP) (by linarith : (0 : ℝ) ≤ u * v - 2)
  nlinarith [h2, hsd2, hsq]

/-- The reflected rescaled transition `x ↦ τ((a - x) / L)`, for the smooth transition function
`τ`, has derivative at most `2 / |L|` in absolute value. -/
theorem abs_deriv_comp_const_sub_div_le (a L x : ℝ) :
    |deriv (fun x ↦ smoothTransition ((a - x) / L)) x| ≤ 2 / |L| := by
  have hd : HasDerivAt (fun x ↦ smoothTransition ((a - x) / L))
      (deriv smoothTransition ((a - x) / L) * (-1 / L)) x :=
    ((smoothTransition.contDiff (n := 1)).differentiable_one _).hasDerivAt.comp x
      (((hasDerivAt_id x).const_sub a).div_const L)
  rw [hd.deriv, abs_mul, abs_div, abs_neg, abs_one, abs_of_nonneg (deriv_nonneg _), mul_one_div]
  exact div_le_div_of_nonneg_right (deriv_le_two _) (abs_nonneg L)

/-- On `[0, ∞)` the smooth transition function is at most `2 x`. -/
theorem le_two_mul {x : ℝ} (hx : 0 ≤ x) : smoothTransition x ≤ 2 * x := by
  simpa using image_sub_le_mul_sub_of_deriv_le
    ((smoothTransition.contDiff (n := 1)).differentiable_one) smoothTransition.deriv_le_two hx

/-- The product `x τ'(x)` of the argument and the derivative of the smooth transition function
`τ` is at most `τ'(x)` in absolute value, since `τ'` vanishes outside `[0, 1]`. -/
theorem abs_mul_deriv_le_deriv (x : ℝ) :
    |x * deriv smoothTransition x| ≤ deriv smoothTransition x := by
  rw [abs_of_nonneg (mul_deriv_nonneg x)]
  exact mul_deriv_le_deriv x

/-- The product `x τ''(x)` of the argument and the second derivative of the smooth transition
function `τ` is bounded, since `τ''` is continuous with compact support. -/
theorem exists_forall_norm_mul_deriv_deriv_le :
    ∃ M : ℝ, ∀ x, ‖x * deriv (deriv smoothTransition) x‖ ≤ M :=
  (continuous_id.mul (smoothTransition.contDiff.iterate_deriv 2).continuous
    ).bounded_above_of_compact_support hasCompactSupport_deriv.deriv.mul_left

/-- Let `A`, `B` and `M` bound `|τ'|`, `|τ''|` and `|x τ''(x)|`, for the smooth transition
function `τ`, and let `1 ≤ L` and `A + |a| B + M ≤ ε L`. Then, at every `x`, both
`τ'((x - a) / L) / L` and `x τ''((x - a) / L) / L²` are at most `ε` in absolute value. By the chain
rule these are the first derivative of the cutoff `x ↦ τ ((x - a) / L)` and `x` times its second
derivative; the statement bounds these expressions, not `deriv` of the cutoff. -/
theorem abs_deriv_sub_div_le {A B M L a ε : ℝ} (hA : ∀ x, |deriv smoothTransition x| ≤ A)
    (hB : ∀ x, |deriv (deriv smoothTransition) x| ≤ B)
    (hM : ∀ x, |x * deriv (deriv smoothTransition) x| ≤ M) (hL₁ : 1 ≤ L)
    (hL : A + |a| * B + M ≤ ε * L) (x : ℝ) :
    |deriv smoothTransition ((x - a) / L) / L| ≤ ε ∧
      |x * (deriv (deriv smoothTransition) ((x - a) / L) / L ^ 2)| ≤ ε := by
  have hL₀ : 0 < L := by linarith
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set y := (x - a) / L with hy
  have hxy : x = a + L * y := by rw [hy]; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos hL₀, div_le_iff₀ hL₀]
    nlinarith [hA y, mul_nonneg (abs_nonneg a) hB₀]
  · set s := deriv (deriv smoothTransition) y
    have e : x * (s / L ^ 2) = (a * s + L * (y * s)) / L ^ 2 := by
      rw [hxy]
      field_simp
    rw [e, abs_div, abs_of_pos (pow_pos hL₀ 2), div_le_iff₀ (pow_pos hL₀ 2)]
    have h1 := abs_add_le (a * s) (L * (y * s))
    rw [abs_mul, abs_mul, abs_of_pos hL₀] at h1
    have h2 : |a| * |s| ≤ |a| * B := mul_le_mul_of_nonneg_left (hB y) (abs_nonneg a)
    have h3 := hM y
    have h4 : |a| * B ≤ |a| * B * L := le_mul_of_one_le_right (mul_nonneg (abs_nonneg a) hB₀) hL₁
    have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA 0)
    refine h1.trans ?_
    nlinarith

/-- For every `a` and `0 < ε`, for all large enough `L`, both `τ'((x - a) / L) / L` and
`x τ''((x - a) / L) / L²` are at most `ε` in absolute value at every `x`, for the smooth transition
function `τ`. -/
theorem eventually_abs_deriv_sub_div_le {a ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in Filter.atTop, ∀ x, |deriv smoothTransition ((x - a) / L) / L| ≤ ε ∧
      |x * (deriv (deriv smoothTransition) ((x - a) / L) / L ^ 2)| ≤ ε := by
  obtain ⟨A, hA⟩ := exists_forall_norm_deriv_le
  obtain ⟨B, hB⟩ := exists_forall_norm_deriv_deriv_le
  obtain ⟨M, hM⟩ := exists_forall_norm_mul_deriv_deriv_le
  simp only [Real.norm_eq_abs] at hA hB hM
  filter_upwards [Filter.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop ((A + |a| * B + M) / ε)] with L hL₁ hL
  exact abs_deriv_sub_div_le hA hB hM hL₁ ((div_le_iff₀ hε).1 hL |>.trans_eq (mul_comm L ε))

end Real.smoothTransition

end

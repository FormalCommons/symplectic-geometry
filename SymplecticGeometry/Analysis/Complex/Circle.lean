/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The unit circle: nontriviality, actions, smoothness of the exponential, rational charts

The unit circle is a nontrivial group (`Circle.instNontrivial`, from `Circle.exp_pi_ne_one`).
The exponential `t ↦ exp (t i)`, read in `ℂ`, is smooth (`Circle.contDiff_coe_exp`).
`Circle.lsmul` is its action on `ℂ` by multiplication, as a monoid homomorphism into the real
continuous linear endomorphisms of `ℂ` (`Circle.lsmul_apply`: `Circle.lsmul z w = z * w`).

Two rational charts cover the unit circle in `ℂ`: a unit complex number `μ` is
`s ((1 - t²) + 2 t i) / (1 + t²)` with `s = ±1` and `|t| ≤ 1`
(`Complex.exists_eq_mul_one_sub_sq_add_two_mul_I_div`), with `s = 1` when `0 ≤ re μ`
(`Complex.exists_abs_le_one_eq_one_sub_sq_add_two_mul_I_div`); in particular `conj z / z` for
`z ≠ 0` (`Complex.exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div`). For every unit
`μ ≠ -1`, the stereographic projection `t = im μ / (1 + re μ)` from `-1` is a parameter with
`s = 1` (`Complex.eq_one_sub_sq_add_two_mul_I_div_im_div_one_add_re`), and `|t| ≤ 1` when
`0 ≤ re μ` (`Complex.abs_im_div_one_add_re_le_one`). The real and imaginary parts of the chart
are `(1 - t²) / (1 + t²)` and `2 t / (1 + t²)`
(`Complex.re_one_sub_sq_add_two_mul_I_div`, `Complex.im_one_sub_sq_add_two_mul_I_div`), and
its values have norm one (`Complex.norm_one_sub_sq_add_two_mul_I_div`,
`Complex.norm_mul_one_sub_sq_add_two_mul_I_div`).
-/

public section

namespace Circle

/-- The unit circle has an element other than `1`, namely `Circle.exp π`. -/
instance instNontrivial : Nontrivial Circle :=
  ⟨⟨_, _, exp_pi_ne_one⟩⟩

/-- The action of the unit circle on `ℂ` by multiplication: `z` acts as the real linear map
`w ↦ z * w`. -/
noncomputable def lsmul : Circle →* (ℂ →L[ℝ] ℂ) where
  toFun z := ContinuousLinearMap.lsmul ℝ ℂ (z : ℂ)
  map_one' := by ext; simp
  map_mul' z w := by ext; simp [mul_assoc]

/-- The exponential `t ↦ exp (t i)` of the unit circle, read in `ℂ`, is smooth. -/
theorem contDiff_coe_exp {n : WithTop ℕ∞} : ContDiff ℝ n fun t : ℝ ↦ (exp t : ℂ) := by
  simp_rw [coe_exp]
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem lsmul_def (z : Circle) : lsmul z = ContinuousLinearMap.lsmul ℝ ℂ (z : ℂ) :=
  (rfl)

@[simp]
theorem lsmul_apply (z : Circle) (w : ℂ) : lsmul z w = z * w :=
  (rfl)

end Circle

namespace Complex

open ComplexConjugate

/-- The real part of `((1 - t²) + 2 t i) / (1 + t²)` is `(1 - t²) / (1 + t²)`. -/
theorem re_one_sub_sq_add_two_mul_I_div (t : ℝ) :
    ((1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2) : ℂ).re = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [show (1 + t ^ 2 : ℂ) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
  simp [← ofReal_pow]

/-- The imaginary part of `((1 - t²) + 2 t i) / (1 + t²)` is `2 t / (1 + t²)`. -/
theorem im_one_sub_sq_add_two_mul_I_div (t : ℝ) :
    ((1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2) : ℂ).im = 2 * t / (1 + t ^ 2) := by
  rw [show (1 + t ^ 2 : ℂ) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]
  simp [← ofReal_pow]

/-- The rational chart of the unit circle takes its values on the unit circle:
`‖((1 - t²) + 2 t i) / (1 + t²)‖ = 1`. -/
theorem norm_one_sub_sq_add_two_mul_I_div (t : ℝ) :
    ‖(1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2 : ℂ)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [← normSq_eq_norm_sq, normSq_apply, re_one_sub_sq_add_two_mul_I_div,
    im_one_sub_sq_add_two_mul_I_div]
  field_simp
  ring

/-- Multiplying by a value of the rational chart of the unit circle does not change the norm:
`‖s ((1 - t²) + 2 t i) / (1 + t²)‖ = ‖s‖`. -/
theorem norm_mul_one_sub_sq_add_two_mul_I_div (s : ℂ) (t : ℝ) :
    ‖s * (1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2)‖ = ‖s‖ := by
  rw [mul_div_assoc, norm_mul, norm_one_sub_sq_add_two_mul_I_div, mul_one]

/-- The stereographic projection from `-1` inverts the rational chart of the unit circle: a unit
complex number `μ ≠ -1` is `((1 - t²) + 2 t i) / (1 + t²)` for `t = im μ / (1 + re μ)`. -/
theorem eq_one_sub_sq_add_two_mul_I_div_im_div_one_add_re {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hμ₁ : μ ≠ -1) :
    μ = (1 - ((μ.im / (1 + μ.re) : ℝ) : ℂ) ^ 2 + 2 * ((μ.im / (1 + μ.re) : ℝ) : ℂ) * I) /
      (1 + ((μ.im / (1 + μ.re) : ℝ) : ℂ) ^ 2) := by
  have h2 : μ.re ^ 2 + μ.im ^ 2 = 1 := by
    have h := sq_norm_sub_sq_re μ
    rw [hμ] at h
    linear_combination -h
  have hpos : 0 < 1 + μ.re := by
    have hle : -1 ≤ μ.re := neg_le_of_abs_le (hμ ▸ abs_re_le_norm μ)
    refine lt_of_le_of_ne (by linarith) fun h ↦ hμ₁ (Complex.ext ?_ ?_)
    · simp only [neg_re, one_re]
      linarith
    · have him : μ.im ^ 2 = 0 := by nlinarith
      simpa using him
  apply Complex.ext
  · rw [re_one_sub_sq_add_two_mul_I_div]
    field_simp
    linear_combination (1 + μ.re) * h2
  · rw [im_one_sub_sq_add_two_mul_I_div]
    field_simp
    linear_combination μ.im * h2

/-- On the closed right half of the unit disc, the stereographic parameter `im μ / (1 + re μ)`
has absolute value at most one. -/
theorem abs_im_div_one_add_re_le_one {μ : ℂ} (hμ : ‖μ‖ ≤ 1) (hre : 0 ≤ μ.re) :
    |μ.im / (1 + μ.re)| ≤ 1 := by
  have hpos : 0 < 1 + μ.re := by linarith
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  linarith [abs_im_le_norm μ]

/-- The rational chart of the closed right half of the unit circle: a unit complex number `μ`
with `0 ≤ re μ` is `((1 - t²) + 2 t i) / (1 + t²)` for a real `t` with `|t| ≤ 1`
(`eq_one_sub_sq_add_two_mul_I_div_im_div_one_add_re` gives one). -/
theorem exists_abs_le_one_eq_one_sub_sq_add_two_mul_I_div {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hre : 0 ≤ μ.re) :
    ∃ t : ℝ, |t| ≤ 1 ∧ μ = (1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2) :=
  ⟨_, abs_im_div_one_add_re_le_one hμ.le hre,
    eq_one_sub_sq_add_two_mul_I_div_im_div_one_add_re hμ fun h ↦ by
      have := congrArg re h
      simp only [neg_re, one_re] at this
      linarith⟩

/-- Two rational charts cover the unit circle: every unit complex number `μ` is
`s ((1 - t²) + 2 t i) / (1 + t²)` for a sign `s = ±1` and a real `t` with `|t| ≤ 1`. -/
theorem exists_eq_mul_one_sub_sq_add_two_mul_I_div {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t : ℝ, |t| ≤ 1 ∧
      μ = s * (1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2) := by
  rcases le_or_gt 0 μ.re with hre | hre
  · obtain ⟨t, ht, h⟩ := exists_abs_le_one_eq_one_sub_sq_add_two_mul_I_div hμ hre
    exact ⟨1, .inl rfl, t, ht, by rw [one_mul, h]⟩
  · obtain ⟨t, ht, h⟩ := exists_abs_le_one_eq_one_sub_sq_add_two_mul_I_div (μ := -μ)
      (by rw [norm_neg, hμ]) (by rw [neg_re]; linarith)
    exact ⟨-1, .inr rfl, t, ht, by rw [mul_div_assoc, ← h]; ring⟩

/-- For `z ≠ 0`, the unit complex number `conj z / z` is `s ((1 - t²) + 2 t i) / (1 + t²)` for a
sign `s = ±1` and a real `t` with `|t| ≤ 1`. -/
theorem exists_conj_div_self_eq_mul_one_sub_sq_add_two_mul_I_div {z : ℂ} (hz : z ≠ 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t : ℝ, |t| ≤ 1 ∧
      conj z / z = s * (1 - t ^ 2 + 2 * t * I) / (1 + t ^ 2) :=
  exists_eq_mul_one_sub_sq_add_two_mul_I_div <| by
    rw [norm_div, norm_conj, div_self (norm_ne_zero_iff.2 hz)]

end Complex

end

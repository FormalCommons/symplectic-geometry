/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrating a pointwise bound against a weight

Weighted `L²` estimates often bound a nonnegative function `G` pointwise by `a R + b S` on a set
`s`, typically the support of a form, where `G` vanishes off `s`, and then integrate this bound
against a weight `w ≥ 0`. This file states that step once
(`MeasureTheory.setIntegral_mul_le_add_of_le`): for `a, b ≥ 0` and `R, S ≥ 0`,
`∫_Ω G w ≤ a ∫_Ω R w + b ∫_Ω S w`, as soon as `R w` and `S w` are integrable on `Ω`.
-/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Integrating a bound against a weight.** Let `w ≥ 0`, `a, b ≥ 0` and `R, S ≥ 0`, with
`R w` and `S w` integrable on `Ω`. If `0 ≤ G ≤ a R + b S` on a set `s` and `G = 0` off `s`, then
`∫_Ω G w ≤ a ∫_Ω R w + b ∫_Ω S w`. -/
theorem setIntegral_mul_le_add_of_le {s Ω : Set α} {G R S w : α → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw : ∀ x, 0 ≤ w x) (hR0 : ∀ x, 0 ≤ R x) (hS0 : ∀ x, 0 ≤ S x)
    (hRi : IntegrableOn (fun x ↦ R x * w x) Ω μ) (hSi : IntegrableOn (fun x ↦ S x * w x) Ω μ)
    (hG0 : ∀ x ∈ s, 0 ≤ G x) (hG : ∀ x ∈ s, G x ≤ a * R x + b * S x)
    (hG' : ∀ x ∉ s, G x = 0) :
    ∫ x in Ω, G x * w x ∂μ ≤ a * ∫ x in Ω, R x * w x ∂μ + b * ∫ x in Ω, S x * w x ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hRi.const_mul a)
    (hSi.const_mul b)]
  have hG0' (x : α) : 0 ≤ G x := by
    by_cases hx : x ∈ s
    · exact hG0 x hx
    · exact (hG' x hx).ge
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ mul_nonneg (hG0' x) (hw x))
    ((hRi.const_mul a).add (hSi.const_mul b)) (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ s
  · have := mul_le_mul_of_nonneg_right (hG x hx) (hw x)
    linarith
  · rw [hG' x hx, zero_mul]
    exact add_nonneg (mul_nonneg ha (mul_nonneg (hR0 x) (hw x)))
      (mul_nonneg hb (mul_nonneg (hS0 x) (hw x)))

end MeasureTheory

end

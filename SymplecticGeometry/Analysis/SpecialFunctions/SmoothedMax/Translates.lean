/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue

/-!
# The smoothed minimum of two opposite translates of a V-shaped function

Let `κ : ℝ → ℝ` be differentiable with slope `-δ` on `(-∞, -R₀]` and slope `δ` on `[R₀, ∞)`,
the end slopes that `IsAdmissibleWeight` asks of a weight, and assume moreover `|κ'| ≤ δ`
everywhere: `IsAdmissibleWeight` does not give that bound. For a length `R`, this file
studies the function `s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))` of smoothed minima of width `ε`
of the translate of `κ` by `-R` and that by `R`. This is the weight on a neck of length `2 R`
that glues the weight of the piece on the left, read in the coordinate `s + R`, to that of the
piece on the right, read in `s - R`.

For `R₀ ≤ R` the difference `κ (s - R) - κ (s + R)` is antitone in `s`, and on the neck, where
both translates are affine, it is `2 δ (s₀ - s)` with `s₀ = (κ (-R₀) - κ R₀) / (2 δ)`, which does
not depend on `R`. So the smoothed minimum is exactly the left translate for
`s ≤ s₀ - ε / δ` and exactly the right translate for `s₀ + ε / δ ≤ s`, once `R` is large: with
no offset that depends on `R`.

## Main results

* `contDiff_smoothedMin_comp_add_comp_sub`: the glued function is as smooth as `κ`.
* `abs_deriv_smoothedMin_comp_add_comp_sub_le`: its derivative is bounded by `δ` when that of
  `κ` is.
* `antitone_comp_sub_sub_comp_add` and `comp_sub_sub_comp_add_eq`: the difference of the two
  translates is antitone, and affine on the neck; so for large `R` it is at least `2 ε` for
  `s ≤ s₀ - ε / δ` and at most `-2 ε` for `s₀ + ε / δ ≤ s` (`two_mul_le_comp_sub_sub_comp_add`,
  `comp_sub_sub_comp_add_le_neg_two_mul`).
* `smoothedMin_comp_add_comp_sub_eventuallyEq_left`,
  `smoothedMin_comp_add_comp_sub_eventuallyEq_right`: the glued function agrees with the left
  translate near every `s ≤ s₀ - ε / δ`, and with the right one near every `s₀ + ε / δ ≤ s`.
* `deriv_smoothedMin_comp_add_comp_sub_eq_of_le`,
  `deriv_smoothedMin_comp_add_comp_sub_eq_neg_of_le`: so its derivative is `δ` between `R₀ - R`
  and `s₀ - ε / δ`, and `-δ` between `s₀ + ε / δ` and `R - R₀`.
* `abs_deriv_smoothedMin_comp_add_comp_sub_sub_ite_le`: its derivative differs from the sharp
  splice of the derivatives of the two translates at `s₀` by `0` off
  `[s₀ - ε / δ, s₀ + ε / δ]`, and by at most `2 δ` on it.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C: weights on the necks.
-/

public section

noncomputable section

open Set Filter Topology

namespace SymplecticGeometry

variable {κ : ℝ → ℝ} {δ ε R₀ R : ℝ}

/-- The smoothed minimum of the translates of a `Cⁿ` function `κ` by `-R` and by `R` is `Cⁿ`. -/
theorem contDiff_smoothedMin_comp_add_comp_sub {n : ℕ∞} (hκ : ContDiff ℝ n κ) (ε R : ℝ) :
    ContDiff ℝ n fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R)) :=
  (hκ.comp (contDiff_id.add contDiff_const)).smoothedMin
    (hκ.comp (contDiff_id.sub contDiff_const)) ε

/-- If the derivative of a differentiable `κ` is bounded by `δ`, so is that of the smoothed
minimum of its translates by `-R` and by `R`. -/
theorem abs_deriv_smoothedMin_comp_add_comp_sub_le (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (ε R s : ℝ) :
    |deriv (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) s| ≤ δ := by
  have h₁ : DifferentiableAt ℝ (fun s ↦ κ (s + R)) s :=
    (hκ _).comp s (differentiableAt_id.add_const R)
  have h₂ : DifferentiableAt ℝ (fun s ↦ κ (s - R)) s :=
    (hκ _).comp s (differentiableAt_id.sub_const R)
  have h := abs_deriv_smoothedMin_sub_le (δ := ε) h₁ h₂ 0
  simp only [sub_zero] at h
  refine h.trans ?_
  rw [deriv_comp_add_const, deriv_comp_sub_const]
  exact max_le (hκδ _) (hκδ _)

/-- If `|κ'| ≤ δ`, with `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on `[R₀, ∞)`, then for `R₀ ≤ R`
the difference `κ (s - R) - κ (s + R)` of the translates of `κ` by `R` and by `-R` is antitone
in `s`. -/
theorem antitone_comp_sub_sub_comp_add (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ)
    (hbot : ∀ s ≤ -R₀, deriv κ s = -δ) (htop : ∀ s, R₀ ≤ s → deriv κ s = δ) (hR : R₀ ≤ R) :
    Antitone fun s ↦ κ (s - R) - κ (s + R) := by
  refine antitone_of_deriv_nonpos ((hκ.comp (differentiable_id.sub_const R)).sub
    (hκ.comp (differentiable_id.add_const R))) fun s ↦ ?_
  have h₁ : DifferentiableAt ℝ (fun s ↦ κ (s - R)) s :=
    (hκ _).comp s (differentiableAt_id.sub_const R)
  have h₂ : DifferentiableAt ℝ (fun s ↦ κ (s + R)) s :=
    (hκ _).comp s (differentiableAt_id.add_const R)
  rw [deriv_fun_sub h₁ h₂, deriv_comp_sub_const, deriv_comp_add_const, sub_nonpos]
  rcases le_total s (R - R₀) with hs | hs
  · rw [hbot (s - R) (by linarith)]
    exact (abs_le.1 (hκδ _)).1
  · rw [htop (s + R) (by linarith)]
    exact (abs_le.1 (hκδ _)).2

/-- If `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on `[R₀, ∞)`, then on the neck `|s| ≤ R - R₀`, where
both translates are affine, `κ (s - R) - κ (s + R) = κ (-R₀) - κ R₀ - 2 δ s`. -/
theorem comp_sub_sub_comp_add_eq (hκ : Differentiable ℝ κ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ) {s : ℝ} (hs : |s| ≤ R - R₀) :
    κ (s - R) - κ (s + R) = κ (-R₀) - κ R₀ - 2 * δ * s := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  have h₁ := eq_add_mul_sub_of_deriv_eq_Ioi (f := fun x ↦ κ (-x)) (a := R₀) (C := δ)
    (x := R - s) (hκ.comp differentiable_neg).continuous.continuousOn
    (hκ.comp differentiable_neg).differentiableOn
    (fun y hy ↦ by rw [deriv_comp_neg, hbot _ (by linarith [mem_Ioi.1 hy]), neg_neg])
    (by linarith)
  have h₂ := eq_add_mul_sub_of_deriv_eq_Ioi (a := R₀) (x := s + R) hκ.continuous.continuousOn
    hκ.differentiableOn (fun y hy ↦ htop y (mem_Ioi.1 hy).le) (by linarith)
  simp only [neg_sub] at h₁
  linarith

/-- Under the hypotheses of `antitone_comp_sub_sub_comp_add`, with `0 < δ` and `0 ≤ ε`, put
`s₀ = (κ (-R₀) - κ R₀) / (2 δ)` and `T = ε / δ`. For `R₀ + |s₀| + T ≤ R`, the translate of `κ` by
`R` exceeds that by `-R` by at least `2 ε` at every `s ≤ s₀ - T`. -/
theorem two_mul_le_comp_sub_sub_comp_add (hδ : 0 < δ) (hε : 0 ≤ ε) (hκ : Differentiable ℝ κ)
    (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    2 * ε ≤ κ (s - R) - κ (s + R) := by
  set s₀ := (κ (-R₀) - κ R₀) / (2 * δ)
  have hs₀ : 2 * δ * s₀ = κ (-R₀) - κ R₀ := by
    simp only [s₀]
    field_simp
  have hT : 2 * δ * (ε / δ) = 2 * ε := by field_simp
  have hεδ : 0 ≤ ε / δ := div_nonneg hε hδ.le
  have hanti := antitone_comp_sub_sub_comp_add hκ hκδ hbot htop
    (by linarith [abs_nonneg s₀] : R₀ ≤ R)
  have := comp_sub_sub_comp_add_eq hκ hbot htop (R := R) (s := s₀ - ε / δ)
    (abs_le.2 ⟨by linarith [neg_abs_le s₀], by linarith [le_abs_self s₀]⟩)
  linarith [hanti hs]

/-- Under the hypotheses of `antitone_comp_sub_sub_comp_add`, with `0 < δ` and `0 ≤ ε`, put
`s₀ = (κ (-R₀) - κ R₀) / (2 δ)` and `T = ε / δ`. For `R₀ + |s₀| + T ≤ R`, the translate of `κ` by
`-R` exceeds that by `R` by at least `2 ε` at every `s₀ + T ≤ s`. -/
theorem comp_sub_sub_comp_add_le_neg_two_mul (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) :
    κ (s - R) - κ (s + R) ≤ -(2 * ε) := by
  set s₀ := (κ (-R₀) - κ R₀) / (2 * δ)
  have hs₀ : 2 * δ * s₀ = κ (-R₀) - κ R₀ := by
    simp only [s₀]
    field_simp
  have hT : 2 * δ * (ε / δ) = 2 * ε := by field_simp
  have hεδ : 0 ≤ ε / δ := div_nonneg hε hδ.le
  have hanti := antitone_comp_sub_sub_comp_add hκ hκδ hbot htop
    (by linarith [abs_nonneg s₀] : R₀ ≤ R)
  have := comp_sub_sub_comp_add_eq hκ hbot htop (R := R) (s := s₀ + ε / δ)
    (abs_le.2 ⟨by linarith [neg_abs_le s₀], by linarith [le_abs_self s₀]⟩)
  linarith [hanti hs]

/-- **The glued weight is the left translate on the left of the neck.** Let `κ` be
differentiable with `|κ'| ≤ δ`, `κ' = -δ` on `(-∞, -R₀]` and `κ' = δ` on `[R₀, ∞)`, and let
`0 < δ`, `0 < ε`. Put `s₀ = (κ (-R₀) - κ R₀) / (2 δ)` and `T = ε / δ`, which do not depend on `R`.
For `R₀ + |s₀| + T ≤ R`, the smoothed minimum of width `ε` of the translates `κ (· + R)` and
`κ (· - R)` agrees with `κ (· + R)` near every `s ≤ s₀ - T`. -/
theorem smoothedMin_comp_add_comp_sub_eventuallyEq_left (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) =ᶠ[𝓝 s] fun s ↦ κ (s + R) := by
  have := two_mul_le_comp_sub_sub_comp_add hδ hε.le hκ hκδ hbot htop hR hs
  exact smoothedMin_eventuallyEq_left_of_continuousAt hε
    (hκ.continuous.comp (continuous_id.add continuous_const)).continuousAt
    (hκ.continuous.comp (continuous_id.sub continuous_const)).continuousAt (by linarith)

/-- **The glued weight is the right translate on the right of the neck.** Under the hypotheses of
`smoothedMin_comp_add_comp_sub_eventuallyEq_left`, the smoothed minimum of width `ε` of the
translates `κ (· + R)` and `κ (· - R)` agrees with `κ (· - R)` near every `s₀ + T ≤ s`. -/
theorem smoothedMin_comp_add_comp_sub_eventuallyEq_right (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) :
    (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) =ᶠ[𝓝 s] fun s ↦ κ (s - R) := by
  have := comp_sub_sub_comp_add_le_neg_two_mul hδ hε.le hκ hκδ hbot htop hR hs
  exact smoothedMin_eventuallyEq_right_of_continuousAt hε
    (hκ.continuous.comp (continuous_id.add continuous_const)).continuousAt
    (hκ.continuous.comp (continuous_id.sub continuous_const)).continuousAt (by linarith)

/-- **The slope of the glued weight on the left of the neck.** Under the hypotheses of
`smoothedMin_comp_add_comp_sub_eventuallyEq_left`, the derivative of the smoothed minimum of the
translates `κ (· + R)` and `κ (· - R)` is `δ` at every `s` with `R₀ - R ≤ s ≤ s₀ - T`. -/
theorem deriv_smoothedMin_comp_add_comp_sub_eq_of_le (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ} (hs₁ : R₀ - R ≤ s)
    (hs₂ : s ≤ (κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) :
    deriv (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) s = δ := by
  rw [(smoothedMin_comp_add_comp_sub_eventuallyEq_left hδ hε hκ hκδ hbot htop hR hs₂).deriv_eq,
    deriv_comp_add_const]
  exact htop _ (by linarith)

/-- **The slope of the glued weight on the right of the neck.** Under the hypotheses of
`smoothedMin_comp_add_comp_sub_eventuallyEq_left`, the derivative of the smoothed minimum of the
translates `κ (· + R)` and `κ (· - R)` is `-δ` at every `s` with `s₀ + T ≤ s ≤ R - R₀`. -/
theorem deriv_smoothedMin_comp_add_comp_sub_eq_neg_of_le (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) {s : ℝ}
    (hs₁ : (κ (-R₀) - κ R₀) / (2 * δ) + ε / δ ≤ s) (hs₂ : s ≤ R - R₀) :
    deriv (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) s = -δ := by
  rw [(smoothedMin_comp_add_comp_sub_eventuallyEq_right hδ hε hκ hκδ hbot htop hR hs₁).deriv_eq,
    deriv_comp_sub_const]
  exact hbot _ (by linarith)

/-- **The weight term of the glued weight against the sharp splice.** Under the hypotheses of
`smoothedMin_comp_add_comp_sub_eventuallyEq_left`, the derivative of the smoothed minimum of the
translates `κ (· + R)` and `κ (· - R)` differs from the splice at `s₀` of their derivatives,
`κ' (s + R)` for `s ≤ s₀` and `κ' (s - R)` for `s₀ < s`, by `0` off `[s₀ - T, s₀ + T]`, and by at
most `2 δ` on it. -/
theorem abs_deriv_smoothedMin_comp_add_comp_sub_sub_ite_le (hδ : 0 < δ) (hε : 0 < ε)
    (hκ : Differentiable ℝ κ) (hκδ : ∀ s, |deriv κ s| ≤ δ) (hbot : ∀ s ≤ -R₀, deriv κ s = -δ)
    (htop : ∀ s, R₀ ≤ s → deriv κ s = δ)
    (hR : R₀ + |(κ (-R₀) - κ R₀) / (2 * δ)| + ε / δ ≤ R) (s : ℝ) :
    |deriv (fun s ↦ smoothedMin ε (κ (s + R)) (κ (s - R))) s -
        if s ≤ (κ (-R₀) - κ R₀) / (2 * δ) then deriv κ (s + R) else deriv κ (s - R)| ≤
      (Icc ((κ (-R₀) - κ R₀) / (2 * δ) - ε / δ) ((κ (-R₀) - κ R₀) / (2 * δ) + ε / δ)).indicator
        (fun _ ↦ 2 * δ) s := by
  set s₀ := (κ (-R₀) - κ R₀) / (2 * δ)
  have hεδ : 0 < ε / δ := div_pos hε hδ
  by_cases hmem : s ∈ Icc (s₀ - ε / δ) (s₀ + ε / δ)
  · rw [indicator_of_mem hmem, two_mul]
    refine (abs_sub _ _).trans (add_le_add
      (abs_deriv_smoothedMin_comp_add_comp_sub_le hκ hκδ ε R s) ?_)
    split_ifs
    · exact hκδ _
    · exact hκδ _
  · rw [indicator_of_notMem hmem]
    rcases not_and_or.1 hmem with hs | hs
    · have hs : s ≤ s₀ - ε / δ := by linarith [not_le.1 hs]
      rw [(smoothedMin_comp_add_comp_sub_eventuallyEq_left hδ hε hκ hκδ hbot htop hR
        hs).deriv_eq, deriv_comp_add_const]
      simp [show s ≤ s₀ by linarith]
    · have hs : s₀ + ε / δ ≤ s := by linarith [not_le.1 hs]
      rw [(smoothedMin_comp_add_comp_sub_eventuallyEq_right hδ hε hκ hκδ hbot htop hR
        hs).deriv_eq, deriv_comp_sub_const]
      simp [show ¬s ≤ s₀ by linarith]

end SymplecticGeometry

end

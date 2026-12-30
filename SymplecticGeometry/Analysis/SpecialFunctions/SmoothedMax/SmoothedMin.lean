/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic

/-!
# A smoothed minimum of two real numbers

`SymplecticGeometry.smoothedMin δ a b = -smoothedMax δ (-a) (-b)` is the smoothed minimum that
the smoothed maximum of `SmoothedMax/Basic.lean` gives.

## Main declarations

* `SymplecticGeometry.smoothedMin`: the smoothed minimum, with
  `smoothedMin_def`, its smoothness (`contDiff_smoothedMin`, `ContDiff.smoothedMin`,
  `ContDiffAt.smoothedMin`, `ContDiffWithinAt.smoothedMin`, `ContDiffOn.smoothedMin`,
  `ContinuousOn.smoothedMin`, and jointly in a nonzero width, `contDiffAt_smoothedMin`),
  monotonicity (`monotone_smoothedMin_left`,
  `monotone_smoothedMin_right`, `smoothedMin_le_smoothedMin`, `Monotone.smoothedMin`),
  `smoothedMin_comm`, `smoothedMin_eq_min`, `smoothedMin_eq_left`, `smoothedMin_eq_right`,
  their versions near a point for arguments continuous there
  (`smoothedMin_eventuallyEq_left_of_continuousAt`,
  `smoothedMin_eventuallyEq_right_of_continuousAt`),
  `smoothedMin_add_add_right`, and `smoothedMax_add_smoothedMin`, its sum with the smoothed
  maximum.
* It lies in `[min a b - δ / 2, min a b]` (`min_sub_le_smoothedMin`, `smoothedMin_le_min`), so
  it is at most `a` and at most `b` (`smoothedMin_le_left`, `smoothedMin_le_right`). So it
  is at least `c` when `a` and `b` are at least `c + δ / 2` (`le_smoothedMin_of_add_le`); a
  smoothed minimum of width `δ` of `s` and of a smoothed minimum of width `ε` of two values at
  least `s + δ + ε / 2` is `s` (`smoothedMin_smoothedMin_eq_left`); it is at least
  `c / 2` for a common lower bound `c ≥ δ` of `a` and `b` (`div_two_le_smoothedMin`); it is
  at least `min b (a - 3 δ / 2)` (`min_sub_three_mul_div_two_le_smoothedMin`), so it is
  positive when `b > 0` and `a > 3 δ / 2` (`smoothedMin_pos`); and for
  `δ ≤ a, b` its reciprocal is at least `1 / a` and `1 / b`
  (`one_div_le_one_div_smoothedMin_left`, `one_div_le_one_div_smoothedMin_right`).
* Its first derivative along two functions is again a weighted average
  (`hasDerivAt_smoothedMin_weighted`, `deriv_smoothedMin_weighted`), so it lies between theirs
  (`min_deriv_le_deriv_smoothedMin`, `deriv_smoothedMin_le_max`; in absolute value,
  `abs_deriv_smoothedMin_le_max`), so it is nonnegative or
  negative where both of theirs are (`deriv_smoothedMin_nonneg`, `deriv_smoothedMin_neg`), and
  its second derivative (`iteratedDeriv_two_smoothedMin_weighted`) is the same average of the
  second derivatives, minus the curvature term that the smoothed maximum gains; so for `δ ≥ 0` it
  is at most the larger of theirs (`iteratedDeriv_two_smoothedMin_le_max`,
  `iteratedDeriv_two_smoothedMin_nonpos`), and as close to any `φ` as the farther of theirs, up
  to a curvature term (`abs_iteratedDeriv_two_smoothedMin_sub_le`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima.
-/

public section

noncomputable section

open Set Filter Topology

namespace SymplecticGeometry

variable {δ : ℝ}

/-- The **smoothed minimum** `-smoothedMax δ (-a) (-b)` of two real numbers. For `δ > 0` it is
`min a b` wherever `δ ≤ |a - b|` (`smoothedMin_eq_min`), and it lies between `min a b - δ / 2`
and `min a b` (`min_sub_le_smoothedMin`, `smoothedMin_le_min`). -/
def smoothedMin (δ a b : ℝ) : ℝ :=
  -smoothedMax δ (-a) (-b)

theorem smoothedMin_def (δ a b : ℝ) : smoothedMin δ a b = -smoothedMax δ (-a) (-b) :=
  (rfl)

/-- The smoothed minimum is a smooth function of its two arguments. -/
theorem contDiff_smoothedMin {n : ℕ∞} (δ : ℝ) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ smoothedMin δ p.1 p.2 := by
  simp only [smoothedMin_def]
  exact ((contDiff_smoothedMax δ).comp (contDiff_fst.neg.prodMk contDiff_snd.neg)).neg

/-- The smoothed minimum of two `Cⁿ` functions is `Cⁿ`. -/
theorem _root_.ContDiff.smoothedMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (δ : ℝ) :
    ContDiff ℝ n fun x ↦ smoothedMin δ (f x) (g x) :=
  (contDiff_smoothedMin δ).comp (hf.prodMk hg)

/-- The smoothed minimum of two functions that are `Cⁿ` at `x` is `Cⁿ` at `x`. -/
theorem _root_.ContDiffAt.smoothedMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (δ : ℝ) : ContDiffAt ℝ n (fun y ↦ smoothedMin δ (f y) (g y)) x :=
  (contDiff_smoothedMin δ).contDiffAt.comp x (hf.prodMk hg)

/-- The smoothed minimum is smooth jointly in its width and its two arguments where the width
does not vanish: if `η`, `f` and `g` are `Cⁿ` at `x` and `η x ≠ 0`, then
`y ↦ smoothedMin (η y) (f y) (g y)` is `Cⁿ` at `x`. -/
theorem contDiffAt_smoothedMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}
    {η f g : E → ℝ} {x : E} (hη : ContDiffAt ℝ n η x) (hη₀ : η x ≠ 0)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ smoothedMin (η y) (f y) (g y)) x := by
  simp only [smoothedMin_def]
  exact (contDiffAt_smoothedMax hη hη₀ hf.neg hg.neg).neg

/-- The smoothed minimum of two functions that are `Cⁿ` within `s` at `x` is `Cⁿ` within `s` at
`x`. -/
theorem _root_.ContDiffWithinAt.smoothedMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {s : Set E} {x : E} (hf : ContDiffWithinAt ℝ n f s x)
    (hg : ContDiffWithinAt ℝ n g s x) (δ : ℝ) :
    ContDiffWithinAt ℝ n (fun y ↦ smoothedMin δ (f y) (g y)) s x :=
  (contDiff_smoothedMin δ).comp_contDiffWithinAt (hf.prodMk hg)

/-- The smoothed minimum of two functions that are `Cⁿ` on `s` is `Cⁿ` on `s`. -/
theorem _root_.ContDiffOn.smoothedMin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (δ : ℝ) : ContDiffOn ℝ n (fun y ↦ smoothedMin δ (f y) (g y)) s :=
  (contDiff_smoothedMin δ).comp_contDiffOn (hf.prodMk hg)

/-- The smoothed minimum of two functions that are continuous on `s` is continuous on `s`. -/
theorem _root_.ContinuousOn.smoothedMin {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (δ : ℝ) :
    ContinuousOn (fun y ↦ smoothedMin δ (f y) (g y)) s :=
  (contDiff_smoothedMin (n := 0) δ).continuous.comp_continuousOn (hf.prodMk hg)

/-- The smoothed minimum is monotone in both arguments together. -/
@[gcongr]
theorem smoothedMin_le_smoothedMin {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    smoothedMin δ a b ≤ smoothedMin δ a' b' := by
  simp only [smoothedMin_def, neg_le_neg_iff]
  gcongr

/-- The smoothed minimum is monotone in its first argument. -/
theorem monotone_smoothedMin_left (δ b : ℝ) : Monotone fun a ↦ smoothedMin δ a b :=
  fun _ _ h ↦ smoothedMin_le_smoothedMin h le_rfl

/-- The smoothed minimum is monotone in its second argument. -/
theorem monotone_smoothedMin_right (δ a : ℝ) : Monotone fun b ↦ smoothedMin δ a b :=
  fun _ _ h ↦ smoothedMin_le_smoothedMin le_rfl h

/-- The smoothed minimum of two monotone functions is monotone. -/
theorem _root_.Monotone.smoothedMin {α : Type*} [Preorder α] {f g : α → ℝ} (hf : Monotone f)
    (hg : Monotone g) (δ : ℝ) : Monotone fun x ↦ smoothedMin δ (f x) (g x) := fun _ _ hxy ↦
  smoothedMin_le_smoothedMin (hf hxy) (hg hxy)

/-- For `δ > 0`, the smoothed minimum is `min a b` wherever `δ ≤ |a - b|`. -/
theorem smoothedMin_eq_min (hδ : 0 < δ) {a b : ℝ} (h : δ ≤ |a - b|) :
    smoothedMin δ a b = min a b := by
  rw [smoothedMin_def, smoothedMax_eq_max hδ (by rwa [neg_sub_neg, abs_sub_comm]), max_neg_neg,
    neg_neg]

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is `a` when `a + δ ≤ b`. -/
theorem smoothedMin_eq_left (hδ : 0 < δ) {a b : ℝ} (h : a + δ ≤ b) : smoothedMin δ a b = a := by
  rw [smoothedMin_def, smoothedMax_eq_left hδ (by linarith), neg_neg]

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is `b` when `b + δ ≤ a`. -/
theorem smoothedMin_eq_right (hδ : 0 < δ) {a b : ℝ} (h : b + δ ≤ a) : smoothedMin δ a b = b := by
  rw [smoothedMin_def, smoothedMax_eq_right hδ (by linarith), neg_neg]

/-- For `δ > 0` and `f` and `g` continuous at `x` with `f x + δ < g x`, the smoothed minimum
of `f` and `g` equals `f` near `x`. -/
theorem smoothedMin_eventuallyEq_left_of_continuousAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x : X} (hδ : 0 < δ) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : f x + δ < g x) : (fun y ↦ smoothedMin δ (f y) (g y)) =ᶠ[𝓝 x] f := by
  filter_upwards [(hf.add continuousAt_const).eventually_lt hg h] with y hy
  exact smoothedMin_eq_left hδ hy.le

/-- For `δ > 0` and `f` and `g` continuous at `x` with `g x + δ < f x`, the smoothed minimum
of `f` and `g` equals `g` near `x`. -/
theorem smoothedMin_eventuallyEq_right_of_continuousAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x : X} (hδ : 0 < δ) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : g x + δ < f x) : (fun y ↦ smoothedMin δ (f y) (g y)) =ᶠ[𝓝 x] g := by
  filter_upwards [(hg.add continuousAt_const).eventually_lt hf h] with y hy
  exact smoothedMin_eq_right hδ hy.le

/-- For `δ > 0`, the smoothed minimum is symmetric in its two arguments. -/
theorem smoothedMin_comm (hδ : 0 < δ) (a b : ℝ) : smoothedMin δ a b = smoothedMin δ b a := by
  rw [smoothedMin_def, smoothedMin_def, smoothedMax_comm hδ]

/-- A common shift of the two arguments shifts the smoothed minimum. -/
theorem smoothedMin_add_add_right (δ a b c : ℝ) :
    smoothedMin δ (a + c) (b + c) = smoothedMin δ a b + c := by
  rw [smoothedMin_def, smoothedMin_def, neg_add, neg_add, smoothedMax_add_add_right]
  ring

/-- For `δ > 0`, the smoothed maximum and the smoothed minimum of `a` and `b` add up to
`a + b`, as `max a b + min a b` does. -/
theorem smoothedMax_add_smoothedMin (hδ : 0 < δ) (a b : ℝ) :
    smoothedMax δ a b + smoothedMin δ a b = a + b := by
  rw [smoothedMin_def, smoothedMax_def, smoothedMax_def, neg_sub_neg, ← neg_sub a b,
    smoothedAbs_neg hδ]
  ring

/-- For `δ > 0`, the smoothed minimum is at most `min a b`. -/
theorem smoothedMin_le_min (hδ : 0 < δ) (a b : ℝ) : smoothedMin δ a b ≤ min a b := by
  have h := max_le_smoothedMax hδ (-a) (-b)
  rw [max_neg_neg] at h
  rw [smoothedMin_def]
  linarith

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is at most `a`. -/
theorem smoothedMin_le_left (hδ : 0 < δ) (a b : ℝ) : smoothedMin δ a b ≤ a :=
  (smoothedMin_le_min hδ a b).trans (min_le_left _ _)

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is at most `b`. -/
theorem smoothedMin_le_right (hδ : 0 < δ) (a b : ℝ) : smoothedMin δ a b ≤ b :=
  (smoothedMin_le_min hδ a b).trans (min_le_right _ _)

/-- For `δ > 0`, the smoothed minimum is at least `min a b - δ / 2`. -/
theorem min_sub_le_smoothedMin (hδ : 0 < δ) (a b : ℝ) : min a b - δ / 2 ≤ smoothedMin δ a b := by
  have h := smoothedMax_le_max_add hδ (-a) (-b)
  rw [max_neg_neg] at h
  rw [smoothedMin_def]
  linarith

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is at least the smaller of `b` and
`a - 3 δ / 2`. -/
theorem min_sub_three_mul_div_two_le_smoothedMin (hδ : 0 < δ) (a b : ℝ) :
    min b (a - 3 * δ / 2) ≤ smoothedMin δ a b := by
  rcases le_or_gt (b + δ) a with h | h
  · rw [smoothedMin_eq_right hδ h]
    exact min_le_left _ _
  · have : a - δ ≤ min a b := le_min (by linarith) (by linarith)
    linarith [min_le_right b (a - 3 * δ / 2), min_sub_le_smoothedMin hδ a b]

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is at least `c` when `a` and `b` are both
at least `c + δ / 2`. -/
theorem le_smoothedMin_of_add_le (hδ : 0 < δ) {a b c : ℝ} (ha : c + δ / 2 ≤ a)
    (hb : c + δ / 2 ≤ b) : c ≤ smoothedMin δ a b := by
  linarith [min_sub_le_smoothedMin hδ a b, le_min ha hb]

/-- For `δ > 0`, the smoothed minimum of `a` and `b` is positive when `b` is positive and `a` is
greater than `3 δ / 2`. -/
theorem smoothedMin_pos (hδ : 0 < δ) {a b : ℝ} (ha : 3 * δ / 2 < a) (hb : 0 < b) :
    0 < smoothedMin δ a b :=
  (lt_min hb (by linarith)).trans_le (min_sub_three_mul_div_two_le_smoothedMin hδ a b)

/-- For `δ > 0` and `ε > 0`, the smoothed minimum of width `δ` of `s` and of the smoothed minimum
of width `ε` of `a` and `b` is `s` when `a` and `b` are both at least `s + δ + ε / 2`. -/
theorem smoothedMin_smoothedMin_eq_left (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) {s a b : ℝ}
    (ha : s + δ + ε / 2 ≤ a) (hb : s + δ + ε / 2 ≤ b) :
    smoothedMin δ s (smoothedMin ε a b) = s :=
  smoothedMin_eq_left hδ (le_smoothedMin_of_add_le hε ha hb)

/-- For `δ > 0` and a common lower bound `c ≥ δ` of `a` and `b`, the smoothed minimum is at least
`c / 2`. -/
theorem div_two_le_smoothedMin (hδ : 0 < δ) {a b c : ℝ} (hc : δ ≤ c) (ha : c ≤ a)
    (hb : c ≤ b) : c / 2 ≤ smoothedMin δ a b := by
  exact le_smoothedMin_of_add_le hδ (by linarith) (by linarith)

/-- For `δ > 0` with `δ ≤ a` and `δ ≤ b`, the reciprocal of the smoothed minimum is at least
`1 / a`. -/
theorem one_div_le_one_div_smoothedMin_left (hδ : 0 < δ) {a b : ℝ} (ha : δ ≤ a)
    (hb : δ ≤ b) : 1 / a ≤ 1 / smoothedMin δ a b :=
  one_div_le_one_div_of_le (by linarith [div_two_le_smoothedMin hδ le_rfl ha hb])
    (smoothedMin_le_left hδ a b)

/-- For `δ > 0` with `δ ≤ a` and `δ ≤ b`, the reciprocal of the smoothed minimum is at least
`1 / b`. -/
theorem one_div_le_one_div_smoothedMin_right (hδ : 0 < δ) {a b : ℝ} (ha : δ ≤ a)
    (hb : δ ≤ b) : 1 / b ≤ 1 / smoothedMin δ a b :=
  one_div_le_one_div_of_le (by linarith [div_two_le_smoothedMin hδ le_rfl ha hb])
    (smoothedMin_le_right hδ a b)

/-- The derivative of the smoothed minimum of two functions, as a weighted average: with
`w = (1 + smoothedSign δ (g x - f x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w * f' + (1 - w) * g'`. -/
theorem hasDerivAt_smoothedMin_weighted {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x ↦ smoothedMin δ (f x) (g x))
      ((1 + smoothedSign δ (g x - f x)) / 2 * f' +
        (1 - (1 + smoothedSign δ (g x - f x)) / 2) * g') x := by
  simp only [smoothedMin_def]
  convert (hasDerivAt_smoothedMax (δ := δ) hf.neg hg.neg).neg using 1
  simp only [Pi.neg_apply, neg_sub_neg]
  ring

/-- The derivative of the smoothed minimum of two functions differentiable at `x`, as a weighted
average: with `w = (1 + smoothedSign δ (g x - f x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w * f'(x) + (1 - w) * g'(x)`. -/
theorem deriv_smoothedMin_weighted {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun x ↦ smoothedMin δ (f x) (g x)) x =
      (1 + smoothedSign δ (g x - f x)) / 2 * deriv f x +
        (1 - (1 + smoothedSign δ (g x - f x)) / 2) * deriv g x :=
  (hasDerivAt_smoothedMin_weighted hf.hasDerivAt hg.hasDerivAt).deriv

/-- The derivative of the smoothed minimum of two functions differentiable at `x` is at least
the smaller of their derivatives. -/
theorem min_deriv_le_deriv_smoothedMin {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    min (deriv f x) (deriv g x) ≤ deriv (fun x ↦ smoothedMin δ (f x) (g x)) x := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (g x - f x)
  rw [deriv_smoothedMin_weighted hf hg, ← smul_eq_mul, ← smul_eq_mul (1 - _)]
  exact Convex.min_le_combo _ _ hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _)

/-- The derivative of the smoothed minimum of two functions differentiable at `x` is at most
the larger of their derivatives. -/
theorem deriv_smoothedMin_le_max {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun x ↦ smoothedMin δ (f x) (g x)) x ≤ max (deriv f x) (deriv g x) := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (g x - f x)
  rw [deriv_smoothedMin_weighted hf hg, ← smul_eq_mul, ← smul_eq_mul (1 - _)]
  exact Convex.combo_le_max _ _ hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _)

/-- The absolute value of the derivative of the smoothed minimum of two functions differentiable
at `x` is at most the larger of the absolute values of their derivatives. -/
theorem abs_deriv_smoothedMin_le_max {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    |deriv (fun x ↦ smoothedMin δ (f x) (g x)) x| ≤ max |deriv f x| |deriv g x| := by
  have h₁ := min_deriv_le_deriv_smoothedMin (δ := δ) hf hg
  have h₂ := deriv_smoothedMin_le_max (δ := δ) hf hg
  refine abs_le.2 ⟨?_, h₂.trans (max_le_max (le_abs_self _) (le_abs_self _))⟩
  have := neg_abs_le (deriv f x)
  have := neg_abs_le (deriv g x)
  have := le_max_left |deriv f x| |deriv g x|
  have := le_max_right |deriv f x| |deriv g x|
  exact le_trans (le_min (by linarith) (by linarith)) h₁

/-- The derivative of the smoothed minimum of two functions differentiable at `x` is nonnegative
where both of their derivatives are. -/
theorem deriv_smoothedMin_nonneg {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hf' : 0 ≤ deriv f x) (hg' : 0 ≤ deriv g x) :
    0 ≤ deriv (fun x ↦ smoothedMin δ (f x) (g x)) x :=
  (le_min hf' hg').trans (min_deriv_le_deriv_smoothedMin hf hg)

/-- The derivative of the smoothed minimum of two functions is negative at `x` where both of
their derivatives are. -/
theorem deriv_smoothedMin_neg {f g : ℝ → ℝ} {x : ℝ} (hf' : deriv f x < 0)
    (hg' : deriv g x < 0) : deriv (fun x ↦ smoothedMin δ (f x) (g x)) x < 0 :=
  (deriv_smoothedMin_le_max (differentiableAt_of_deriv_ne_zero hf'.ne)
    (differentiableAt_of_deriv_ne_zero hg'.ne)).trans_lt (max_lt hf' hg')

/-- The second derivative of the smoothed minimum of two functions `C²` at `x`: with the weight
`w = (1 + smoothedSign δ (g x - f x)) / 2` of `deriv_smoothedMin_weighted`, it is
`w * f''(x) + (1 - w) * g''(x)` minus the term
`(smoothedAbs δ)'' (g x - f x) * (f'(x) - g'(x))² / 2`, which `iteratedDeriv_two_smoothedMax`
adds for the smoothed maximum. -/
theorem iteratedDeriv_two_smoothedMin_weighted {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun x ↦ smoothedMin δ (f x) (g x)) x =
      (1 + smoothedSign δ (g x - f x)) / 2 * iteratedDeriv 2 f x +
        (1 - (1 + smoothedSign δ (g x - f x)) / 2) * iteratedDeriv 2 g x -
        iteratedDeriv 2 (smoothedAbs δ) (g x - f x) * (deriv f x - deriv g x) ^ 2 / 2 := by
  simp only [smoothedMin_def]
  rw [iteratedDeriv_fun_neg, iteratedDeriv_two_smoothedMax hf.neg hg.neg, iteratedDeriv_fun_neg,
    iteratedDeriv_fun_neg]
  simp only [deriv.fun_neg, neg_sub_neg]
  ring

/-- For `δ ≥ 0`, the second derivative at `x` of the smoothed minimum of two functions `f` and
`g` that are `C²` at `x` is at most the larger of those of `f` and `g`. -/
theorem iteratedDeriv_two_smoothedMin_le_max {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ) :
    iteratedDeriv 2 (fun x ↦ smoothedMin δ (f x) (g x)) x ≤
      max (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) := by
  have h := min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax hf.neg hg.neg hδ
  rw [iteratedDeriv_fun_neg, iteratedDeriv_fun_neg, min_neg_neg] at h
  simp only [smoothedMin_def]
  rw [iteratedDeriv_fun_neg]
  linarith

/-- For `δ ≥ 0`, the second derivative at `x` of the smoothed minimum of two functions `f` and
`g` that are `C²` at `x` is nonpositive if those of `f` and `g` are. -/
theorem iteratedDeriv_two_smoothedMin_nonpos {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ) (hf₂ : iteratedDeriv 2 f x ≤ 0)
    (hg₂ : iteratedDeriv 2 g x ≤ 0) :
    iteratedDeriv 2 (fun x ↦ smoothedMin δ (f x) (g x)) x ≤ 0 :=
  (iteratedDeriv_two_smoothedMin_le_max hf hg hδ).trans (max_le hf₂ hg₂)

/-- The second derivative at `x` of the smoothed minimum of two functions `f` and `g` that are
`C²` at `x` is as close to any `φ` as the farther of their second derivatives, up to
`C (f' - g')² / (2 δ)` where `C / δ` bounds the curvature of `smoothedAbs δ` at `g x - f x`
(`exists_forall_iteratedDeriv_two_smoothedAbs_le` gives such a `C` for all `δ > 0`). -/
theorem abs_iteratedDeriv_two_smoothedMin_sub_le {f g : ℝ → ℝ} {C x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ)
    (hC : iteratedDeriv 2 (smoothedAbs δ) (g x - f x) ≤ C / δ) (φ : ℝ) :
    |iteratedDeriv 2 (fun x ↦ smoothedMin δ (f x) (g x)) x - φ| ≤
      max |iteratedDeriv 2 f x - φ| |iteratedDeriv 2 g x - φ| +
        C * (deriv f x - deriv g x) ^ 2 / (2 * δ) := by
  have h := abs_iteratedDeriv_two_smoothedMax_sub_le hf.neg hg.neg hδ
    (by rwa [neg_sub_neg]) (-φ)
  simp only [iteratedDeriv_fun_neg, deriv.fun_neg, neg_sub_neg] at h
  simp only [smoothedMin_def]
  rw [iteratedDeriv_fun_neg]
  rwa [← abs_neg, neg_sub', neg_neg, abs_sub_comm φ, abs_sub_comm φ, ← neg_sub (deriv f x),
    neg_sq] at h

end SymplecticGeometry

end

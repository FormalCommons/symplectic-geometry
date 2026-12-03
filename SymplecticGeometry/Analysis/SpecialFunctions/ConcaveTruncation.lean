/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import SymplecticGeometry.Analysis.Calculus.Deriv.SecondOrderLowerBound
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Deriv
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounds for the concave truncation

Tau Ceti's concave truncation `TauCeti.concaveTruncation a b` is the primitive of
`x ↦ 1 - τ((x - a) / (b - a))` with value `a` at `a`, where `τ = Real.smoothTransition`; for
`a ≤ b` it is the identity up to `a`. This file adds to Tau Ceti's API for it:

* its second derivative, `-τ'((x - a) / (b - a)) / (b - a)`
  (`TauCeti.hasDerivAt_deriv_concaveTruncation`, `TauCeti.deriv_deriv_concaveTruncation`), and
  the lower bound `-2 / (b - a)` on it for `a ≤ b`
  (`TauCeti.neg_two_div_le_deriv_deriv_concaveTruncation`), from `τ' ≤ 2`;
* for `a < b`, the upper bound `b` (`TauCeti.concaveTruncation_le_right`), since the truncation is
  monotone and constant from `b` on;
* for `a ≤ b`, the lower bound `x - (x - a) ^ 2 / (b - a)`
  (`TauCeti.sub_sq_div_le_concaveTruncation`), from that bound on the second derivative by
  `SymplecticGeometry.add_mul_sub_add_mul_sub_sq_div_two_le`.

For `a b s : ℝ`, the ramp `Real.concaveTruncationRamp a b s x = s (x - concaveTruncation a b x)`
measures how far the truncation falls below the identity, scaled by `s`. It is smooth
(`Real.contDiff_concaveTruncationRamp`), vanishes at `a` (`Real.concaveTruncationRamp_left`),
and has slope `s τ((x - a) / (b - a))` (`Real.deriv_concaveTruncationRamp`) and second
derivative `s τ'((x - a) / (b - a)) / (b - a)` (`Real.deriv_deriv_concaveTruncationRamp`). For
`a ≤ b` it is `0` up to `a` (`Real.concaveTruncationRamp_of_le_left`), and so is its slope;
for `a < b` it is affine of slope `s` from `b` on (`Real.concaveTruncationRamp_of_right_le`),
with slope `s` there. For `a ≤ b` its second derivative is `0` off `(a, b)`
(`Real.deriv_deriv_concaveTruncationRamp_of_le_left`,
`Real.deriv_deriv_concaveTruncationRamp_of_right_le`). For `0 ≤ s` its slope lies in `[0, s]`,
and for `a ≤ b` and `0 ≤ s` the slope is monotone and the second derivative lies in
`[0, 2 s / (b - a)]`
(`Real.deriv_deriv_concaveTruncationRamp_le`). For `0 ≤ s`, the bounds above place the ramp
between `0` and `s (x - a) ^ 2 / (b - a)` when `a ≤ b`, above `s (x - b)` when `a < b`, and
below `s (x - a)` from `a` on. For `0 ≤ s` the ramp is monotone
(`Real.monotone_concaveTruncationRamp`).

The bounds on `τ` come from
`SymplecticGeometry/Analysis/SpecialFunctions/SmoothTransition/Deriv.lean`, and the
second-order lower bound `SymplecticGeometry.add_mul_sub_add_mul_sub_sq_div_two_le` from
`SymplecticGeometry/Analysis/Calculus/Deriv/SecondOrderLowerBound.lean`. The statements involve
only Tau Ceti's `concaveTruncation`, the ramp built from it and, for the second derivative,
the derivative of `Real.smoothTransition`, so once those bounds on `τ` and that second-order
lower bound are in Tau Ceti, this file could move to Tau Ceti's
`TauCeti/Analysis/SpecialFunctions/ConcaveTruncation.lean`.
-/

public section

namespace TauCeti

/-- The second derivative of the concave truncation is `-τ' ((s - a) / (b - a)) / (b - a)`. -/
theorem hasDerivAt_deriv_concaveTruncation (a b s : ℝ) :
    HasDerivAt (deriv (concaveTruncation a b))
      (-(deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a))) s := by
  rw [funext (deriv_concaveTruncation a b)]
  have h := ((((hasDerivAt_id' s).sub_const a).div_const (b - a)).smoothTransition).const_sub 1
  convert h using 1
  ring

/-- The second derivative of the concave truncation is `-τ' ((s - a) / (b - a)) / (b - a)`. -/
@[simp]
theorem deriv_deriv_concaveTruncation (a b s : ℝ) :
    deriv (deriv (concaveTruncation a b)) s =
      -(deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a)) :=
  (hasDerivAt_deriv_concaveTruncation a b s).deriv

/-- For `a ≤ b`, the second derivative of the concave truncation is at least `-2 / (b - a)`. -/
theorem neg_two_div_le_deriv_deriv_concaveTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    -(2 / (b - a)) ≤ deriv (deriv (concaveTruncation a b)) s := by
  rw [deriv_deriv_concaveTruncation, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (Real.smoothTransition.deriv_le_two _) (sub_nonneg.2 hab)

/-- For `a < b`, the concave truncation is at most `b`. -/
theorem concaveTruncation_le_right {a b : ℝ} (hab : a < b) (s : ℝ) :
    concaveTruncation a b s ≤ b :=
  ((monotone_concaveTruncation a b (le_max_left s b)).trans_eq
    (concaveTruncation_of_right_le hab (le_max_right s b))).trans
    (concaveTruncation_le_self hab.le b)

/-- For `a ≤ b`, the concave truncation falls short of the identity by at most
`(s - a) ^ 2 / (b - a)`. -/
theorem sub_sq_div_le_concaveTruncation {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    s - (s - a) ^ 2 / (b - a) ≤ concaveTruncation a b s := by
  rcases le_total s a with h | h
  · rw [concaveTruncation_of_le_left hab h]
    exact sub_le_self s (div_nonneg (sq_nonneg _) (sub_nonneg.2 hab))
  have := SymplecticGeometry.add_mul_sub_add_mul_sub_sq_div_two_le (h := concaveTruncation a b)
    (h' := deriv (concaveTruncation a b)) (h'' := deriv (deriv (concaveTruncation a b))) h
    (continuous_concaveTruncation a b).continuousOn
    (fun t _ ↦ (hasDerivAt_deriv_concaveTruncation a b t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (differentiable_concaveTruncation a b t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦
      (hasDerivAt_deriv_concaveTruncation a b t).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ neg_two_div_le_deriv_deriv_concaveTruncation hab t)
  rw [concaveTruncation_left, deriv_concaveTruncation_of_le_left hab le_rfl] at this
  convert this using 1
  ring

end TauCeti

namespace Real

open Set

section concaveTruncationRamp

/-- The ramp `x ↦ s (x - TauCeti.concaveTruncation a b x)` built from Tau Ceti's concave
truncation. Its slope is `s τ((x - a) / (b - a))`, for `τ = Real.smoothTransition`; for `a ≤ b`
it is `0` up to `a`, and for `a < b` it is affine of slope `s` from `b` on. -/
noncomputable def concaveTruncationRamp (a b s x : ℝ) : ℝ :=
  s * (x - TauCeti.concaveTruncation a b x)

open TauCeti

variable {a b s x : ℝ}

/-- The definition of `Real.concaveTruncationRamp`. -/
theorem concaveTruncationRamp_def (a b s x : ℝ) :
    concaveTruncationRamp a b s x = s * (x - concaveTruncation a b x) :=
  (rfl)

/-- The slope of the concave-truncation ramp is `s τ((x - a) / (b - a))`. -/
theorem hasDerivAt_concaveTruncationRamp (a b s x : ℝ) :
    HasDerivAt (concaveTruncationRamp a b s) (s * smoothTransition ((x - a) / (b - a))) x := by
  rw [funext (concaveTruncationRamp_def a b s)]
  convert ((hasDerivAt_id' x).sub (hasDerivAt_concaveTruncation a b x)).const_mul s using 1
  ring

/-- The slope of the concave-truncation ramp is `s τ((x - a) / (b - a))`. -/
@[simp]
theorem deriv_concaveTruncationRamp (a b s x : ℝ) :
    deriv (concaveTruncationRamp a b s) x = s * smoothTransition ((x - a) / (b - a)) :=
  (hasDerivAt_concaveTruncationRamp a b s x).deriv

/-- The concave-truncation ramp is differentiable. -/
@[fun_prop]
theorem differentiable_concaveTruncationRamp (a b s : ℝ) :
    Differentiable ℝ (concaveTruncationRamp a b s) :=
  fun x ↦ (hasDerivAt_concaveTruncationRamp a b s x).differentiableAt

/-- The concave-truncation ramp is continuous. -/
@[fun_prop]
theorem continuous_concaveTruncationRamp (a b s : ℝ) :
    Continuous (concaveTruncationRamp a b s) :=
  (differentiable_concaveTruncationRamp a b s).continuous

/-- The concave-truncation ramp is smooth: it is `C^n` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_concaveTruncationRamp {n : ℕ∞} (a b s : ℝ) :
    ContDiff ℝ n (concaveTruncationRamp a b s) := by
  rw [funext (concaveTruncationRamp_def a b s)]
  exact contDiff_const.mul (contDiff_id.sub (contDiff_concaveTruncation a b))

/-- The second derivative of the concave-truncation ramp is
`s τ'((x - a) / (b - a)) / (b - a)`. -/
theorem hasDerivAt_deriv_concaveTruncationRamp (a b s x : ℝ) :
    HasDerivAt (deriv (concaveTruncationRamp a b s))
      (s * (deriv smoothTransition ((x - a) / (b - a)) / (b - a))) x := by
  rw [funext (deriv_concaveTruncationRamp a b s)]
  convert ((((hasDerivAt_id' x).sub_const a).div_const (b - a)).smoothTransition).const_mul s
    using 1
  ring

/-- The second derivative of the concave-truncation ramp is
`s τ'((x - a) / (b - a)) / (b - a)`. -/
@[simp]
theorem deriv_deriv_concaveTruncationRamp (a b s x : ℝ) :
    deriv (deriv (concaveTruncationRamp a b s)) x =
      s * (deriv smoothTransition ((x - a) / (b - a)) / (b - a)) :=
  (hasDerivAt_deriv_concaveTruncationRamp a b s x).deriv

/-- The concave-truncation ramp vanishes at `a`. -/
@[simp]
theorem concaveTruncationRamp_left (a b s : ℝ) : concaveTruncationRamp a b s a = 0 := by
  rw [concaveTruncationRamp_def, concaveTruncation_left, sub_self, mul_zero]

/-- For `a ≤ b`, the concave-truncation ramp is `0` on `(-∞, a]`. -/
theorem concaveTruncationRamp_of_le_left (hab : a ≤ b) (hx : x ≤ a) :
    concaveTruncationRamp a b s x = 0 := by
  rw [concaveTruncationRamp_def, concaveTruncation_of_le_left hab hx, sub_self, mul_zero]

/-- For `a < b`, the concave-truncation ramp is affine of slope `s` on `[b, ∞)`. -/
theorem concaveTruncationRamp_of_right_le (hab : a < b) (hx : b ≤ x) :
    concaveTruncationRamp a b s x = concaveTruncationRamp a b s b + s * (x - b) := by
  rw [concaveTruncationRamp_def, concaveTruncationRamp_def, concaveTruncation_of_right_le hab hx]
  ring

/-- For `a ≤ b`, the slope of the concave-truncation ramp is `0` on `(-∞, a]`. -/
theorem deriv_concaveTruncationRamp_of_le_left (hab : a ≤ b) (hx : x ≤ a) :
    deriv (concaveTruncationRamp a b s) x = 0 := by
  rw [deriv_concaveTruncationRamp, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hab)), mul_zero]

/-- For `a < b`, the slope of the concave-truncation ramp is `s` on `[b, ∞)`. -/
theorem deriv_concaveTruncationRamp_of_right_le (hab : a < b) (hx : b ≤ x) :
    deriv (concaveTruncationRamp a b s) x = s := by
  rw [deriv_concaveTruncationRamp, smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hx a)), mul_one]

/-- For `a ≤ b`, the second derivative of the concave-truncation ramp is `0` on `(-∞, a]`. -/
theorem deriv_deriv_concaveTruncationRamp_of_le_left (hab : a ≤ b) (hx : x ≤ a) :
    deriv (deriv (concaveTruncationRamp a b s)) x = 0 := by
  rw [deriv_deriv_concaveTruncationRamp, smoothTransition.deriv_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hab)), zero_div, mul_zero]

/-- For `a ≤ b`, the second derivative of the concave-truncation ramp is `0` on `[b, ∞)`. -/
theorem deriv_deriv_concaveTruncationRamp_of_right_le (hab : a ≤ b) (hx : b ≤ x) :
    deriv (deriv (concaveTruncationRamp a b s)) x = 0 := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [deriv_deriv_concaveTruncationRamp, sub_self, div_zero, mul_zero]
  rw [deriv_deriv_concaveTruncationRamp, smoothTransition.deriv_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hx a)), zero_div, mul_zero]

/-- For `0 ≤ s`, the slope of the concave-truncation ramp lies in `[0, s]`. -/
theorem deriv_concaveTruncationRamp_mem_Icc (hs : 0 ≤ s) (a b x : ℝ) :
    deriv (concaveTruncationRamp a b s) x ∈ Icc 0 s := by
  rw [deriv_concaveTruncationRamp]
  exact ⟨mul_nonneg hs (smoothTransition.nonneg _),
    mul_le_of_le_one_right hs (smoothTransition.le_one _)⟩

/-- For `0 ≤ s`, the concave-truncation ramp is monotone. -/
theorem monotone_concaveTruncationRamp (hs : 0 ≤ s) (a b : ℝ) :
    Monotone (concaveTruncationRamp a b s) :=
  monotone_of_deriv_nonneg (differentiable_concaveTruncationRamp a b s)
    fun x ↦ (deriv_concaveTruncationRamp_mem_Icc hs a b x).1

/-- For `a ≤ b` and `0 ≤ s`, the slope of the concave-truncation ramp is monotone. -/
theorem monotone_deriv_concaveTruncationRamp (hab : a ≤ b) (hs : 0 ≤ s) :
    Monotone (deriv (concaveTruncationRamp a b s)) := fun x y hxy ↦ by
  simp only [deriv_concaveTruncationRamp]
  exact mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_nonneg.2 hab))) hs

/-- For `a ≤ b` and `0 ≤ s`, the second derivative of the concave-truncation ramp is
nonnegative. -/
theorem deriv_deriv_concaveTruncationRamp_nonneg (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ deriv (deriv (concaveTruncationRamp a b s)) x :=
  (monotone_deriv_concaveTruncationRamp hab hs).deriv_nonneg

/-- For `a ≤ b` and `0 ≤ s`, the second derivative of the concave-truncation ramp is at most
`2 s / (b - a)`. -/
theorem deriv_deriv_concaveTruncationRamp_le (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    deriv (deriv (concaveTruncationRamp a b s)) x ≤ 2 * s / (b - a) := by
  rw [deriv_deriv_concaveTruncationRamp, mul_comm 2 s, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (smoothTransition.deriv_le_two _) (sub_nonneg.2 hab)) hs

/-- For `a ≤ b` and `0 ≤ s`, the concave-truncation ramp is nonnegative. -/
theorem concaveTruncationRamp_nonneg (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ concaveTruncationRamp a b s x :=
  mul_nonneg hs (sub_nonneg.2 (concaveTruncation_le_self hab x))

/-- For `a ≤ b` and `0 ≤ s`, the concave-truncation ramp is at most `s (x - a) ^ 2 / (b - a)`. -/
theorem concaveTruncationRamp_le_mul_sub_sq_div (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    concaveTruncationRamp a b s x ≤ s * (x - a) ^ 2 / (b - a) := by
  rw [concaveTruncationRamp_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [sub_sq_div_le_concaveTruncation hab x]) hs

/-- For `a < b` and `0 ≤ s`, the concave-truncation ramp is at least `s (x - b)`. -/
theorem mul_sub_le_concaveTruncationRamp (hab : a < b) (hs : 0 ≤ s) (x : ℝ) :
    s * (x - b) ≤ concaveTruncationRamp a b s x := by
  rw [concaveTruncationRamp_def]
  exact mul_le_mul_of_nonneg_left (by linarith [concaveTruncation_le_right hab x]) hs

/-- For `0 ≤ s` and `a ≤ x`, the concave-truncation ramp is at most `s (x - a)`. -/
theorem concaveTruncationRamp_le_mul_sub (hs : 0 ≤ s) (hx : a ≤ x) :
    concaveTruncationRamp a b s x ≤ s * (x - a) := by
  rw [concaveTruncationRamp_def]
  refine mul_le_mul_of_nonneg_left ?_ hs
  linarith [min_eq_right hx ▸ min_le_concaveTruncation a b x]

end concaveTruncationRamp

end Real

end
